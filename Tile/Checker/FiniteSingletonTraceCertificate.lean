/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedBoundaryTableBridge
public import Tile.Checker.FiniteSeedLiveBoundaryMoves
public import Tile.ATAM.FrontierLocalDelta
public import Tile.ATAM.ForcedPrefixSnoc
public import Tile.Checker.FrontierRoute

@[expose] public section


/-!
# Finite singleton-trace certificates

This module reflects a generated, locally checked singleton attachment trace
into a genuine `System.PlacementRun`.  The complete physical inventory is
scanned once to certify a direction/port index.  Every trace step thereafter
checks only the finite occupied support, six indexed receiver fibres, and the
advertised current and next singleton moves.

The executable trace recurrence does not call `incomingTiles`, `newMoves`, or
`CanAttach`.  Those semantic objects occur only in the soundness proof.
-/

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM
open Tile.Checker.FiniteSeed
open Tile.Checker.FiniteSeed.InitialFrontier
open Tile.Checker.ContactFrontier
open Tile.Checker.ContactPolicy

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

abbrev PhysicalTile (d : ℕ) (Label : Type*) :=
  TileType d (GluePort Label)
abbrev PhysicalMove (d : ℕ) (Label : Type*) :=
  Geometry.Position d × PhysicalTile d Label
abbrev PortKey (d : ℕ) (Label : Type*) :=
  Geometry.Direction d × GluePort Label
abbrev PortEntry := PortKey (d := d) (Label := Label) ×
  PhysicalTile (d := d) (Label := Label)

/-! ## One-time physical-port index -/

/-- The graph of all physical tile faces.  Its source has exactly
`tileSet.card * Fintype.card (Geometry.Direction d)` entries before the
`Finset.image` quotient. -/
def expectedPortEntries
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label))) :
    Finset (PortEntry (d := d) (Label := Label)) :=
  (tileSet ×ˢ (Finset.univ : Finset (Geometry.Direction d))).image
    fun entry => ((entry.2, entry.1 entry.2), entry.1)

/-- Generated grouped face data.  `fiber` is inspected only at listed keys
during the one-time inventory check and at one key during each later query. -/
structure PortIndex (d : ℕ) (Label : Type*) [DecidableEq Label] where
  keys : Finset (PortKey (d := d) (Label := Label))
  fiber : PortKey (d := d) (Label := Label) →
    Finset (PhysicalTile (d := d) (Label := Label))

namespace PortIndex

variable (index : PortIndex d Label)

/-- Flatten the generated grouped rows for the one-time reflection check. -/
def proposedEntries : Finset (PortEntry (d := d) (Label := Label)) :=
  index.keys.biUnion fun key =>
    (index.fiber key).image fun tile => (key, tile)

/-- Check the generated port graph against one six-face pass over the physical
inventory. -/
def checkB
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label))) : Bool :=
  decide (index.proposedEntries = expectedPortEntries tileSet)

/-- Constant-key query used by trace rows. -/
def lookup (key : PortKey (d := d) (Label := Label)) :
    Finset (PhysicalTile (d := d) (Label := Label)) :=
  if key ∈ index.keys then index.fiber key else ∅

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

/-- Receiver lookup through the checked index.  Blank and zero-strength
producer ports return the empty fibre without touching the inventory. -/
def indexedIncoming (S : System d Label) (index : PortIndex d Label)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    Finset (PhysicalTile (d := d) (Label := Label)) :=
  match producer out with
  | none => ∅
  | some label =>
      if 0 < S.glue.strength label then
        index.lookup (out.opposite, some label)
      else
        ∅

/-- The one-time port-index check identifies the fast receiver query with the
repository's full-inventory `incomingTiles` semantics. -/
theorem indexedIncoming_eq_incomingTiles
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (producer : PhysicalTile (d := d) (Label := Label))
    (out : Geometry.Direction d) :
    indexedIncoming S index producer out = incomingTiles S producer out := by
  ext candidate
  simp only [mem_incomingTiles]
  cases hport : producer out with
  | none =>
      simp [indexedIncoming, hport, GluePhysics.interactionLaw,
        GluePhysics.bond]
  | some label =>
      by_cases hpositive : 0 < S.glue.strength label
      · simp [indexedIncoming, hport, hpositive,
          PortIndex.mem_lookup_iff index S.tileSet hindex,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]
      · simp [indexedIncoming, hport, hpositive,
          GluePhysics.interactionLaw, GluePhysics.bond_pos_iff]

/-! ## Support-only singleton snapshots -/

/-- Exact correspondence between an executable occupied set and a semantic
state's support. -/
def ExactSupport (S : System d Label) (st : S.State)
    (occupied : Finset (Geometry.Position d)) : Prop :=
  st.1.support = (occupied : Set (Geometry.Position d))

namespace ExactSupport

variable {S : System d Label} {st : S.State}
variable {occupied : Finset (Geometry.Position d)}

theorem vacant_of_not_mem (h : ExactSupport S st occupied)
    {position : Geometry.Position d} (hposition : position ∉ occupied) :
    Configuration.Vacant st.1 position := by
  unfold Configuration.Vacant
  cases hvalue : st.1 position with
  | none => simp
  | some tile =>
      exfalso
      apply hposition
      have hsupport : position ∈ st.1.support := by
        simp [Configuration.support, hvalue]
      rw [h] at hsupport
      exact hsupport

theorem not_vacant_of_mem (h : ExactSupport S st occupied)
    {position : Geometry.Position d} (hposition : position ∈ occupied) :
    ¬ Configuration.Vacant st.1 position := by
  intro hvacant
  have hsupport : position ∈ st.1.support := by
    rw [h]
    exact hposition
  unfold Configuration.Vacant at hvacant
  simp [Configuration.support, hvacant] at hsupport

theorem after_attach (h : ExactSupport S st occupied)
    {position : Geometry.Position d}
    {tile : PhysicalTile (d := d) (Label := Label)}
    (hattach : S.CanAttach st position tile) :
    ExactSupport S (S.attachState st position tile hattach)
      (insert position occupied) := by
  unfold ExactSupport at h ⊢
  rw [S.attachState_val, Configuration.support_place, h]
  ext queried
  simp

end ExactSupport

@[ext]
structure KernelSnapshot (d : ℕ) (Label : Type*) [DecidableEq Label] where
  occupied : Finset (Geometry.Position d)
  moves : Finset (PhysicalMove (d := d) (Label := Label))

/-- One generated transition: consume `current`, expose exactly `next`, with
the latter reached through the outward direction `out`. -/
structure SingletonRow (d : ℕ) (Label : Type*) [DecidableEq Label] where
  current : PhysicalMove (d := d) (Label := Label)
  out : Geometry.Direction d
  next : PhysicalMove (d := d) (Label := Label)

namespace KernelSnapshot

def start (occupied : Finset (Geometry.Position d))
    (move : PhysicalMove (d := d) (Label := Label)) :
    KernelSnapshot d Label where
  occupied := occupied
  moves := {move}

def advance (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) : KernelSnapshot d Label where
  occupied := insert row.current.1 snapshot.occupied
  moves := {row.next}

def replay : KernelSnapshot d Label → List (SingletonRow d Label) →
    KernelSnapshot d Label
  | snapshot, [] => snapshot
  | snapshot, row :: rest => replay (advance snapshot row) rest

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

/-! ## Local reflection -/

/-- Executable enumeration of the `2d` signed coordinate directions. -/
def directions (d : ℕ) : List (Geometry.Direction d) :=
  (List.finRange d).flatMap fun axis =>
    [⟨axis, Geometry.AxisSign.negative⟩,
      ⟨axis, Geometry.AxisSign.positive⟩]

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

/-- Complete local facts expressed only with the occupied set and indexed
receiver fibres. -/
def LocalStepOK (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (row : SingletonRow d Label) : Prop :=
  nbr row.current.1 row.out = row.next.1 ∧
    row.next.1 ∉ occupied ∧
      indexedIncoming S index row.current.2 row.out = {row.next.2} ∧
        ∀ direction, direction ≠ row.out →
          nbr row.current.1 direction ∈ occupied ∨
            indexedIncoming S index row.current.2 direction = ∅

/-- Executable six-direction check. -/
def localStepCheckB (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (row : SingletonRow d Label) : Bool :=
  decide (nbr row.current.1 row.out = row.next.1) &&
    (decide (row.next.1 ∉ occupied) &&
      (decide (indexedIncoming S index row.current.2 row.out = {row.next.2}) &&
        ((directions d).all fun direction =>
          decide (direction = row.out) ||
            (decide (nbr row.current.1 direction ∈ occupied) ||
              decide (indexedIncoming S index row.current.2 direction = ∅)))))

theorem localStepCheckB_sound
    (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (row : SingletonRow d Label)
    (hcheck : localStepCheckB S index occupied row = true) :
    LocalStepOK S index occupied row := by
  simp only [localStepCheckB, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  refine ⟨hcheck.1, hcheck.2.1, hcheck.2.2.1, ?_⟩
  intro direction hne
  have hall := (List.all_eq_true.mp hcheck.2.2.2)
    direction (mem_directions direction)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  rcases hall with heq | hoccupied | hempty
  · exact (hne heq).elim
  · exact Or.inl hoccupied
  · exact Or.inr hempty

/-- A successful local row yields the repository's semantic singleton-delta
certificate, using the global inventory only through the preproved index
soundness theorem. -/
theorem localNewMovesSingleton_of_check
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (st : S.State) (occupied : Finset (Geometry.Position d))
    (hsupport : ExactSupport S st occupied)
    (row : SingletonRow d Label)
    (hcheck : localStepCheckB S index occupied row = true) :
    LocalNewMovesSingleton S st.1
      row.current.1 row.current.2 row.out row.next.1 row.next.2 := by
  have hlocal := localStepCheckB_sound S index occupied row hcheck
  refine
    { nextPosition := hlocal.1
      nextVacant := hsupport.vacant_of_not_mem hlocal.2.1
      nextIncoming := ?_
      other := ?_ }
  · calc
      incomingTiles S row.current.2 row.out =
          indexedIncoming S index row.current.2 row.out :=
        (indexedIncoming_eq_incomingTiles S index hindex
          row.current.2 row.out).symm
      _ = {row.next.2} := hlocal.2.2.1
  · intro direction hne
    rcases hlocal.2.2.2 direction hne with hoccupied | hempty
    · exact Or.inl (hsupport.not_vacant_of_mem hoccupied)
    · by_cases hoccupied : nbr row.current.1 direction ∈ occupied
      · exact Or.inl (hsupport.not_vacant_of_mem hoccupied)
      · refine Or.inr ⟨hsupport.vacant_of_not_mem hoccupied, ?_⟩
        calc
          incomingTiles S row.current.2 direction =
              indexedIncoming S index row.current.2 direction :=
            (indexedIncoming_eq_incomingTiles S index hindex
              row.current.2 direction).symm
          _ = ∅ := hempty

/-! ## Locally checked terminal placement -/

/-- Complete local data saying that placing `current` exposes no new move.
Every neighbouring cell is already occupied or the checked physical inventory
contains no tile that can receive the corresponding outward face. -/
def LocalTerminalStepOK (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (current : PhysicalMove (d := d) (Label := Label)) : Prop :=
  ∀ direction,
    nbr current.1 direction ∈ occupied ∨
      indexedIncoming S index current.2 direction = ∅

/-- Executable six-direction terminal-delta check. -/
def localTerminalStepCheckB (S : System d Label)
    (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (current : PhysicalMove (d := d) (Label := Label)) : Bool :=
  (directions d).all fun direction =>
    decide (nbr current.1 direction ∈ occupied) ||
      decide (indexedIncoming S index current.2 direction = ∅)

theorem localTerminalStepCheckB_sound
    (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (current : PhysicalMove (d := d) (Label := Label))
    (hcheck : localTerminalStepCheckB S index occupied current = true) :
    LocalTerminalStepOK S index occupied current := by
  intro direction
  have hall := (List.all_eq_true.mp hcheck)
    direction (mem_directions direction)
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using hall

/-- A successful terminal-delta check proves that the final placement creates
no move in the repository's semantic `newMoves` relation. -/
theorem localNewMovesEmpty_of_terminalCheck
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (st : S.State) (occupied : Finset (Geometry.Position d))
    (hsupport : ExactSupport S st occupied)
    (current : PhysicalMove (d := d) (Label := Label))
    (hcheck : localTerminalStepCheckB S index occupied current = true) :
    newMoves S st.1 current.1 current.2 = ∅ := by
  have hlocal := localTerminalStepCheckB_sound S index occupied current hcheck
  ext ⟨position, tile⟩
  constructor
  · intro hmove
    rcases (mem_newMoves.mp hmove) with ⟨htile, hvacant, hsupportNew⟩
    rcases (newSupport_iff_outward S.glue.interactionLaw
        current.1 current.2 position tile).mp hsupportNew with
      ⟨direction, hposition, hbond⟩
    rcases hlocal direction with hoccupied | hempty
    · have hfalse : False := (hsupport.not_vacant_of_mem hoccupied) (by
        rwa [hposition])
      exact hfalse.elim
    · have hincoming : tile ∈ incomingTiles S current.2 direction :=
        (mem_incomingTiles).mpr ⟨htile, hbond⟩
      rw [← indexedIncoming_eq_incomingTiles S index hindex,
        hempty] at hincoming
      simp at hincoming
  · intro himpossible
    simp at himpossible

/-! ## Trace recurrence and genuine run -/

namespace Move

def toPlacement (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) : S.Placement where
  position := move.1
  tile := move.2

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

@[simp] theorem toPlacement_tile (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).tile = move.2 := rfl

end Move

/-- Support-only trace checker.  After the one-time index certificate, no
branch of this recursion scans `S.tileSet`. -/
def checkFrom (S : System d Label) (index : PortIndex d Label) :
    KernelSnapshot d Label → List (SingletonRow d Label) → Bool
  | _snapshot, [] => true
  | snapshot, row :: rest =>
      decide (snapshot.moves = {row.current}) &&
        (localStepCheckB S index snapshot.occupied row &&
          checkFrom S index (snapshot.advance row) rest)

/-- Split a long generated trace into independently reducible chunks while
preserving the exact snapshot passed between them. -/
theorem checkFrom_append_eq_true
    (S : System d Label) (index : PortIndex d Label)
    (snapshot : KernelSnapshot d Label)
    (left right : List (SingletonRow d Label)) :
    checkFrom S index snapshot (left ++ right) = true ↔
      checkFrom S index snapshot left = true ∧
        checkFrom S index (KernelSnapshot.replay snapshot left) right = true := by
  induction left generalizing snapshot with
  | nil => simp [checkFrom, KernelSnapshot.replay]
  | cons row rest ih =>
      simp [checkFrom, KernelSnapshot.replay, ih, and_assoc]

/-- Semantic output of a checked trace: a real chronological placement run,
the exact endpoint support, and an exact endpoint attachment frontier. -/
structure CertifiedTrace (S : System d Label) (start : S.State)
    (snapshot : KernelSnapshot d Label)
    (rows : List (SingletonRow d Label)) where
  finish : S.State
  frontier : EnabledFrontier S finish
  run : S.PlacementRun start
    (rows.map fun row => Move.toPlacement S row.current) finish
  support_eq :
    ExactSupport S finish (KernelSnapshot.replay snapshot rows).occupied
  frontier_eq :
    frontier.moves = (KernelSnapshot.replay snapshot rows).moves

/-- Soundness of the local recurrence.  Each recursive step obtains legality
from the carried exact singleton frontier, transports exact support, and uses
`advance_moves_localSingleton` for the next exact singleton frontier. -/
def checkFrom_sound
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (htemperature : S.temperature = 1) :
    ∀ (rows : List (SingletonRow d Label))
      (start : S.State) (initial : EnabledFrontier S start)
      (snapshot : KernelSnapshot d Label),
      ExactSupport S start snapshot.occupied →
      initial.moves = snapshot.moves →
      checkFrom S index snapshot rows = true →
      CertifiedTrace S start snapshot rows := by
  intro rows
  induction rows with
  | nil =>
      intro start initial snapshot hsupport hmoves _hcheck
      exact
        { finish := start
          frontier := initial
          run := System.PlacementRun.nil start
          support_eq := hsupport
          frontier_eq := hmoves }
  | cons row rest ih =>
      intro start initial snapshot hsupport hmoves hcheck
      have hparts :
          snapshot.moves = {row.current} ∧
            localStepCheckB S index snapshot.occupied row = true ∧
              checkFrom S index (snapshot.advance row) rest = true := by
        simpa [checkFrom, Bool.and_eq_true, decide_eq_true_eq] using hcheck
      have hsingle : initial.moves = {row.current} :=
        hmoves.trans hparts.1
      let enabled : S.CanAttach start row.current.1 row.current.2 :=
        (initial.canAttach_iff_of_singleton hsingle
          row.current.1 row.current.2).mpr ⟨rfl, rfl⟩
      have hlocal :
          LocalNewMovesSingleton S start.1 row.current.1 row.current.2
            row.out row.next.1 row.next.2 :=
        localNewMovesSingleton_of_check S index hindex start
          snapshot.occupied hsupport row hparts.2.1
      let nextFrontier := initial.advance htemperature enabled
      have hnextMoves : nextFrontier.moves = {row.next} := by
        simpa [nextFrontier] using
          (EnabledFrontier.advance_moves_localSingleton
            initial htemperature hsingle enabled hlocal)
      have hsupportNext :
          ExactSupport S
            (S.attachState start row.current.1 row.current.2 enabled)
            (snapshot.advance row).occupied := by
        simpa [KernelSnapshot.advance] using
          hsupport.after_attach enabled
      have hmovesNext :
          nextFrontier.moves = (snapshot.advance row).moves := by
        simpa [KernelSnapshot.advance] using hnextMoves
      let tailCertificate :=
        ih (S.attachState start row.current.1 row.current.2 enabled)
          nextFrontier (snapshot.advance row)
          hsupportNext hmovesNext hparts.2.2
      exact
        { finish := tailCertificate.finish
          frontier := tailCertificate.frontier
          run := by
            simpa [Move.toPlacement] using
              (System.PlacementRun.cons enabled tailCertificate.run)
          support_eq := by
            simpa [KernelSnapshot.replay] using tailCertificate.support_eq
          frontier_eq := by
            simpa [KernelSnapshot.replay] using tailCertificate.frontier_eq }

/-- A successful trace check determines every attachment at every consumed
stage.  The resulting `ForcedPrefix` uses the checked row currents as its
literal chronological placement list; its `unique` field is obtained from the
exact singleton frontier carried by the checker. -/
theorem checkFrom_forcedPrefix
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (htemperature : S.temperature = 1) :
    ∀ (rows : List (SingletonRow d Label))
      (start : S.State) (initial : EnabledFrontier S start)
      (snapshot : KernelSnapshot d Label),
      ExactSupport S start snapshot.occupied →
      initial.moves = snapshot.moves →
      checkFrom S index snapshot rows = true →
      ∃ forced : ForcedPrefix S rows.length,
        forced.state 0 = start ∧
          List.ofFn (fun i : Fin rows.length =>
            ({ position := forced.pos i, tile := forced.tile i } :
              S.Placement)) =
            rows.map fun row => Move.toPlacement S row.current := by
  intro rows
  induction rows with
  | nil =>
      intro start initial snapshot _hsupport _hmoves _hcheck
      refine ⟨ForcedPrefix.nil start, ?_, ?_⟩
      · rfl
      · rfl
  | cons row rest ih =>
      intro start initial snapshot hsupport hmoves hcheck
      have hparts :
          snapshot.moves = {row.current} ∧
            localStepCheckB S index snapshot.occupied row = true ∧
              checkFrom S index (snapshot.advance row) rest = true := by
        simpa [checkFrom, Bool.and_eq_true, decide_eq_true_eq] using hcheck
      have hsingle : initial.moves = {row.current} :=
        hmoves.trans hparts.1
      let enabled : S.CanAttach start row.current.1 row.current.2 :=
        (initial.canAttach_iff_of_singleton hsingle
          row.current.1 row.current.2).mpr ⟨rfl, rfl⟩
      have hlocal :
          LocalNewMovesSingleton S start.1 row.current.1 row.current.2
            row.out row.next.1 row.next.2 :=
        localNewMovesSingleton_of_check S index hindex start
          snapshot.occupied hsupport row hparts.2.1
      let nextFrontier := initial.advance htemperature enabled
      have hnextMoves : nextFrontier.moves = {row.next} := by
        simpa [nextFrontier] using
          (EnabledFrontier.advance_moves_localSingleton
            initial htemperature hsingle enabled hlocal)
      have hsupportNext :
          ExactSupport S
            (S.attachState start row.current.1 row.current.2 enabled)
            (snapshot.advance row).occupied := by
        simpa [KernelSnapshot.advance] using
          hsupport.after_attach enabled
      have hmovesNext :
          nextFrontier.moves = (snapshot.advance row).moves := by
        simpa [KernelSnapshot.advance] using hnextMoves
      rcases ih (S.attachState start row.current.1 row.current.2 enabled)
          nextFrontier (snapshot.advance row) hsupportNext hmovesNext
          hparts.2.2 with ⟨tail, htailStart, htailPlacements⟩
      let unique : ∀ p t, S.CanAttach start p t ↔
          (p = row.current.1 ∧ t = row.current.2) :=
        initial.canAttach_iff_of_singleton hsingle
      let forced : ForcedPrefix S (rest.length + 1) :=
        ForcedPrefix.prepend tail start row.current.1 row.current.2
          enabled unique htailStart.symm
      refine ⟨forced, ?_, ?_⟩
      · rfl
      · rw [List.ofFn_succ]
        simpa [forced, ForcedPrefix.prepend, Move.toPlacement] using
          congrArg (List.cons (Move.toPlacement S row.current))
            htailPlacements

def traceCheckB (S : System d Label) (index : PortIndex d Label)
    (occupied : Finset (Geometry.Position d))
    (initialMove : PhysicalMove (d := d) (Label := Label))
    (rows : List (SingletonRow d Label)) : Bool :=
  checkFrom S index (KernelSnapshot.start occupied initialMove) rows

/-- Public reflection theorem from explicit generated seed/support/frontier
data to a genuine placement trace. -/
def traceCheckB_sound
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (htemperature : S.temperature = 1)
    (start : S.State) (initial : EnabledFrontier S start)
    (occupied : Finset (Geometry.Position d))
    (initialMove : PhysicalMove (d := d) (Label := Label))
    (rows : List (SingletonRow d Label))
    (hsupport : ExactSupport S start occupied)
    (hinitial : initial.moves = {initialMove})
    (hcheck : traceCheckB S index occupied initialMove rows = true) :
    CertifiedTrace S start (KernelSnapshot.start occupied initialMove) rows := by
  apply checkFrom_sound S index hindex htemperature rows start initial
    (KernelSnapshot.start occupied initialMove)
  · simpa [KernelSnapshot.start] using hsupport
  · simpa [KernelSnapshot.start] using hinitial
  · simpa [traceCheckB]

/-- Public forcedness theorem for an arbitrary checked singleton trace.  Every
legal attachment at every consumed stage is the row's advertised `current`
move, and the chronological placement list is literally the list of those
currents. -/
theorem traceCheckB_forcedPrefix
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (htemperature : S.temperature = 1)
    (start : S.State) (initial : EnabledFrontier S start)
    (occupied : Finset (Geometry.Position d))
    (initialMove : PhysicalMove (d := d) (Label := Label))
    (rows : List (SingletonRow d Label))
    (hsupport : ExactSupport S start occupied)
    (hinitial : initial.moves = {initialMove})
    (hcheck : traceCheckB S index occupied initialMove rows = true) :
    ∃ forced : ForcedPrefix S rows.length,
      forced.state 0 = start ∧
        List.ofFn (fun i : Fin rows.length =>
          ({ position := forced.pos i, tile := forced.tile i } :
            S.Placement)) =
          rows.map fun row => Move.toPlacement S row.current := by
  apply checkFrom_forcedPrefix S index hindex htemperature rows start initial
    (KernelSnapshot.start occupied initialMove)
  · simpa [KernelSnapshot.start] using hsupport
  · simpa [KernelSnapshot.start] using hinitial
  · simpa [traceCheckB]

/-- Proposition-valued consumer theorem: a successful generated trace check
produces an actual endpoint together with both its chronological
`PlacementRun` and the induced `FiniteProduces` witness. -/
theorem traceCheckB_finiteProduces
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (htemperature : S.temperature = 1)
    (start : S.State) (initial : EnabledFrontier S start)
    (occupied : Finset (Geometry.Position d))
    (initialMove : PhysicalMove (d := d) (Label := Label))
    (rows : List (SingletonRow d Label))
    (hsupport : ExactSupport S start occupied)
    (hinitial : initial.moves = {initialMove})
    (hcheck : traceCheckB S index occupied initialMove rows = true) :
    ∃ finish : S.State,
      S.PlacementRun start
          (rows.map fun row => Move.toPlacement S row.current) finish ∧
        S.FiniteProduces start finish := by
  let certificate := traceCheckB_sound S index hindex htemperature
    start initial occupied initialMove rows hsupport hinitial hcheck
  exact ⟨certificate.finish, certificate.run,
    certificate.run.toFiniteProduces S⟩

/-- Consume the still-advertised endpoint singleton, check locally that this
last placement exposes no successor, and obtain a complete forced execution
ending in a genuine terminal state.  Consequently every finite or omega
production from `start` ends at one of the recorded prefix states. -/
theorem traceCheckB_forcedTerminal
    (S : System d Label) (index : PortIndex d Label)
    (hindex : index.checkB S.tileSet = true)
    (htemperature : S.temperature = 1)
    (start : S.State) (initial : EnabledFrontier S start)
    (occupied : Finset (Geometry.Position d))
    (initialMove : PhysicalMove (d := d) (Label := Label))
    (rows : List (SingletonRow d Label))
    (hsupport : ExactSupport S start occupied)
    (hinitial : initial.moves = {initialMove})
    (hcheck : traceCheckB S index occupied initialMove rows = true)
    (terminalMove : PhysicalMove (d := d) (Label := Label))
    (hendpoint :
      (KernelSnapshot.replay
        (KernelSnapshot.start occupied initialMove) rows).moves =
        {terminalMove})
    (hterminalCheck :
      localTerminalStepCheckB S index
        (KernelSnapshot.replay
          (KernelSnapshot.start occupied initialMove) rows).occupied
        terminalMove = true) :
    ∃ openForced : ForcedPrefix S rows.length,
      ∃ completed : ForcedPrefix S (rows.length + 1),
        openForced.state 0 = start ∧
          List.ofFn (fun i : Fin rows.length =>
            ({ position := openForced.pos i,
               tile := openForced.tile i } : S.Placement)) =
            rows.map (fun row => Move.toPlacement S row.current) ∧
          (∃ endpointUnique : ∀ position tile,
              S.CanAttach
                (openForced.state (Fin.last rows.length)) position tile ↔
                  (position = terminalMove.1 ∧ tile = terminalMove.2),
            completed = openForced.snoc terminalMove.1 terminalMove.2
              endpointUnique) ∧
          completed.state 0 = start ∧
          S.Terminal (completed.state (Fin.last (rows.length + 1))) ∧
          ∀ finish : S.State,
            S.Produces start finish → completed.Mem finish := by
  let certificate := traceCheckB_sound S index hindex htemperature
    start initial occupied initialMove rows hsupport hinitial hcheck
  rcases traceCheckB_forcedPrefix S index hindex htemperature
      start initial occupied initialMove rows hsupport hinitial hcheck with
    ⟨openForced, hopenStart, hopenPlacements⟩
  have hopenRun := openForced.placementRun
  rw [hopenStart, hopenPlacements] at hopenRun
  have hopenFinish :
      openForced.state (Fin.last rows.length) = certificate.finish :=
    System.PlacementRun.final_unique S hopenRun certificate.run
  have hendpointUnique : ∀ position tile,
      S.CanAttach (openForced.state (Fin.last rows.length)) position tile ↔
        (position = terminalMove.1 ∧ tile = terminalMove.2) := by
    intro position tile
    rw [hopenFinish, ← certificate.frontier.exact,
      certificate.frontier_eq, hendpoint,
      Finset.mem_singleton, Prod.ext_iff]
  let terminalEnabled :
      S.CanAttach certificate.finish terminalMove.1 terminalMove.2 :=
    (certificate.frontier.exact terminalMove.1 terminalMove.2).mp (by
      rw [certificate.frontier_eq]
      rw [hendpoint]
      simp)
  let terminalFrontier :=
    certificate.frontier.advance htemperature terminalEnabled
  have hnewMoves :
      newMoves S certificate.finish.1 terminalMove.1 terminalMove.2 = ∅ :=
    localNewMovesEmpty_of_terminalCheck S index hindex certificate.finish
      (KernelSnapshot.replay
        (KernelSnapshot.start occupied initialMove) rows).occupied
      certificate.support_eq terminalMove hterminalCheck
  have hterminalFrontier : terminalFrontier.moves = ∅ := by
    show (certificate.frontier.moves.filter fun move =>
        move.1 ≠ terminalMove.1) ∪
          newMoves S certificate.finish.1 terminalMove.1 terminalMove.2 = ∅
    rw [certificate.frontier_eq, hendpoint]
    simp [hnewMoves]
  have hterminal :
      S.Terminal (S.attachState certificate.finish terminalMove.1
        terminalMove.2 terminalEnabled) := by
    apply (S.terminal_iff_no_canAttach _).mpr
    exact terminalFrontier.not_canAttach_of_moves_eq_empty
      hterminalFrontier
  let completed := openForced.snoc terminalMove.1 terminalMove.2
    hendpointUnique
  have hcompletedStart : completed.state 0 = start := by
    simpa [completed] using hopenStart
  have hcompletedFinish :
      completed.state (Fin.last (rows.length + 1)) =
        S.attachState certificate.finish terminalMove.1 terminalMove.2
          terminalEnabled := by
    apply Subtype.ext
    rw [show completed = openForced.snoc terminalMove.1 terminalMove.2
        hendpointUnique from rfl,
      ForcedPrefix.snoc_state_last_val, S.attachState_val, hopenFinish]
  have hcompletedTerminal :
      S.Terminal (completed.state (Fin.last (rows.length + 1))) := by
    rw [hcompletedFinish]
    exact hterminal
  refine ⟨openForced, completed, hopenStart, hopenPlacements,
    ⟨hendpointUnique, rfl⟩,
    hcompletedStart, hcompletedTerminal, ?_⟩
  intro finish hproduce
  have hproduce' :
      S.Produces (completed.state 0) finish := by
    rwa [hcompletedStart]
  rcases completed.mem_or_beyond_of_produces hproduce' with
    hmem | hbeyond
  · exact hmem
  · exact ⟨Fin.last (rows.length + 1),
      hcompletedTerminal.eq_of_produces S hbeyond⟩

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}
variable {snapshot : KernelSnapshot d Label}
variable {rows : List (SingletonRow d Label)}

/-- The checked trace is a real finite production in the system dynamics. -/
theorem finiteProduces
    (certificate : CertifiedTrace S start snapshot rows) :
    S.FiniteProduces start certificate.finish :=
  certificate.run.toFiniteProduces S

/-- A trace beginning at the system seed reaches a genuine producible state. -/
theorem producible_of_seed
    (certificate : CertifiedTrace S start snapshot rows)
    (hstart : start = S.seedState) :
    S.Producible certificate.finish := by
  unfold System.Producible
  cases hstart
  exact certificate.finiteProduces.toProduces S

/-- The support-only replay's final move set has exact whole-lattice attachment
semantics at the endpoint. -/
theorem finish_canAttach_iff
    (certificate : CertifiedTrace S start snapshot rows)
    (position : Geometry.Position d)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    S.CanAttach certificate.finish position tile ↔
      (position, tile) ∈ (KernelSnapshot.replay snapshot rows).moves := by
  have hexact := certificate.frontier.exact position tile
  rw [certificate.frontier_eq] at hexact
  exact hexact.symm

end CertifiedTrace

/-! ## Checked finite-seed entry point -/

/-- The temperature-one system delivered by a successful finite seed graph
certificate. -/
abbrev SeedSystem
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true) :=
  systemOfCheckedSeed physics tileSet manifest tree hseed

/-- Exact initial frontier constructed directly from checked seed occupants;
no positive-bond atlas is required. -/
def checkedSeedFrontier
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true) :
    EnabledFrontier
      (SeedSystem physics tileSet manifest tree hseed)
      (SeedSystem physics tileSet manifest tree hseed).seedState := by
  let S := SeedSystem physics tileSet manifest tree hseed
  apply ContactFrontier.enabledFrontier S rfl S.seedState
    manifest.supportFinset
  intro position hposition
  change position ∈ manifest.raw.support at hposition
  rw [Manifest.support_raw manifest] at hposition
  exact hposition

/-- The generated support Finset is exactly the semantic checked-seed
support, ready for `traceCheckB_sound`. -/
theorem checkedSeed_exactSupport
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true) :
    ExactSupport
      (SeedSystem physics tileSet manifest tree hseed)
      (SeedSystem physics tileSet manifest tree hseed).seedState
      manifest.supportFinset := by
  unfold ExactSupport
  change manifest.raw.support =
    (manifest.supportFinset : Set (Geometry.Position d))
  exact Manifest.support_raw manifest

/-- A structurally certified complete seed-boundary proposal computes the
exact move set of `checkedSeedFrontier`.  Generated clients use this theorem to
establish the required initial singleton without unfolding the seed system. -/
theorem checkedSeedFrontier_moves_eq_proposal
    (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hseed : seedGraphCheckB physics tileSet manifest tree = true)
    (proposal : BoundaryProposal d Label)
    (htable :
      proposedCompleteBoundary proposal =
        completeBoundary
          (SeedSystem physics tileSet manifest tree hseed)
          (SeedSystem physics tileSet manifest tree hseed).seedState
          manifest.supportFinset) :
    (checkedSeedFrontier physics tileSet manifest tree hseed).moves =
      doorMoves (proposedLiveBoundary proposal) := by
  let S := SeedSystem physics tileSet manifest tree hseed
  change contactMoves S S.seedState manifest.supportFinset =
    doorMoves (proposedLiveBoundary proposal)
  calc
    contactMoves S S.seedState manifest.supportFinset =
        doorMoves (liveBoundary S S.seedState manifest.supportFinset) :=
      (doorMoves_liveBoundary_eq_contactMoves
        S S.seedState manifest.supportFinset).symm
    _ = doorMoves (proposedLiveBoundary proposal) := by
      congr 1
      unfold liveBoundary proposedLiveBoundary
      rw [htable]

#print axioms PortIndex.mem_lookup_iff
#print axioms indexedIncoming_eq_incomingTiles
#print axioms localNewMovesSingleton_of_check
#print axioms localTerminalStepCheckB_sound
#print axioms localNewMovesEmpty_of_terminalCheck
#print axioms checkFrom_sound
#print axioms checkFrom_forcedPrefix
#print axioms traceCheckB_sound
#print axioms traceCheckB_forcedPrefix
#print axioms traceCheckB_finiteProduces
#print axioms traceCheckB_forcedTerminal
#print axioms CertifiedTrace.finiteProduces
#print axioms CertifiedTrace.producible_of_seed
#print axioms CertifiedTrace.finish_canAttach_iff
#print axioms checkedSeed_exactSupport
#print axioms checkedSeedFrontier_moves_eq_proposal

end Tile.Checker.FiniteSingletonTrace
