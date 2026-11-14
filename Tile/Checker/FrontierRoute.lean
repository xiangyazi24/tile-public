/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Frontier
public import Tile.ATAM.FiniteRun

@[expose] public section



/-!
# Reflected finite routes over a carried attachment frontier


A route is a finite list of physical `(position, tile)` moves.  Executably,
each move is checked only for membership in the currently carried finite
frontier, then the raw assembly and frontier data are advanced by the same
finite delta used by `EnabledFrontier.advance`.


The checker contains no semantic `CanAttach` test.  Soundness uses the trusted
initial `EnabledFrontier.exact` theorem to turn successful membership into a
genuine attachment, then follows the existing semantic frontier constructor.
-/


namespace Tile
namespace Checker
namespace FrontierRoute


open ATAM


universe v


variable {d : ℕ} {Label : Type v} [DecidableEq Label]


/-! ## 1. Physical move encoding -/


/-- The checker input is already physical: one lattice position and one
extensional fixed-orientation tile.  There is no logical role or support tag. -/
abbrev PhysicalMove (d : ℕ) (Label : Type v) :=
  Geometry.Position d × TileType d (GluePort Label)


namespace PhysicalMove


/-- Forget the pair syntax into the repository's genuine finite-run placement
object.  Legality is not stored here. -/
def toPlacement (S : System d Label) (move : PhysicalMove d Label) :
    S.Placement where
  position := move.1
  tile := move.2


@[simp]
theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove d Label) :
    (toPlacement S move).position = move.1 := rfl


@[simp]
theorem toPlacement_tile (S : System d Label)
    (move : PhysicalMove d Label) :
    (toPlacement S move).tile = move.2 := rfl


end PhysicalMove


/-! ## 2. Proof-free finite delta -/


/-- Remove every candidate at the newly occupied site.  In particular, if two
or more tiles race at one vacant cell, choosing one erases all same-site
losers. -/
def eraseSite {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (site : ι) (moves : Finset (ι × α)) : Finset (ι × α) :=
  moves.filter fun move => move.1 ≠ site


@[simp]
theorem mem_eraseSite {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {site : ι} {moves : Finset (ι × α)} {move : ι × α} :
    move ∈ eraseSite site moves ↔ move ∈ moves ∧ move.1 ≠ site := by
  simp [eraseSite]


/-- Pure finite frontier update: erase the occupied site, then union in the
finite gain.  Multiple supports of the same physical move are intentionally
collapsed by the `Finset` union; distinct tile candidates at one position are
not collapsed. -/
def finiteDelta {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (site : ι) (old gain : Finset (ι × α)) : Finset (ι × α) :=
  eraseSite site old ∪ gain


@[simp]
theorem mem_finiteDelta {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {site : ι} {old gain : Finset (ι × α)} {move : ι × α} :
    move ∈ finiteDelta site old gain ↔
      (move ∈ old ∧ move.1 ≠ site) ∨ move ∈ gain := by
  simp [finiteDelta]


/-! ## 3. Executable raw snapshot -/


/-- The proof-free state carried by the Boolean checker. -/
@[ext]
structure Snapshot (d : ℕ) (Label : Type v) where
  assembly : RawAssembly d (GluePort Label)
  moves : Finset (PhysicalMove d Label)


namespace Snapshot


/-- Forget the proof field of an exact semantic frontier, retaining only the
raw assembly and the finite move set used by the executable scan. -/
def ofFrontier {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) : Snapshot d Label where
  assembly := st.1
  moves := F.moves


@[simp]
theorem ofFrontier_assembly {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) :
    (ofFrontier F).assembly = st.1 := rfl


@[simp]
theorem ofFrontier_moves {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) :
    (ofFrontier F).moves = F.moves := rfl


/-- One proof-free checker step.  This is exactly the data field of the
existing `EnabledFrontier.advance`: positional erasure plus the existing
finite gain `newMoves` computed from the pre-placement raw assembly. -/
def advance (S : System d Label) (snap : Snapshot d Label)
    (move : PhysicalMove d Label) : Snapshot d Label where
  assembly := snap.assembly.place move.1 move.2
  moves := finiteDelta move.1 snap.moves
    (newMoves S snap.assembly move.1 move.2)


@[simp]
theorem advance_assembly (S : System d Label) (snap : Snapshot d Label)
    (move : PhysicalMove d Label) :
    (advance S snap move).assembly =
      snap.assembly.place move.1 move.2 := rfl


@[simp]
theorem advance_moves (S : System d Label) (snap : Snapshot d Label)
    (move : PhysicalMove d Label) :
    (advance S snap move).moves =
      finiteDelta move.1 snap.moves
        (newMoves S snap.assembly move.1 move.2) := rfl


/-- Total proof-free replay.  This is defined even for a bad route; the Boolean
checker below decides whether every replayed choice was present in the carried
frontier at the moment it was chosen. -/
def replay (S : System d Label) :
    Snapshot d Label → List (PhysicalMove d Label) → Snapshot d Label
  | snap, [] => snap
  | snap, move :: rest => replay S (advance S snap move) rest


end Snapshot


/-! ## 4. Boolean route checker -/


/-- Check a finite route from arbitrary proof-free snapshot data.  The only
test at a step is decidable `Finset` membership. -/
def checkFrom (S : System d Label) :
    Snapshot d Label → List (PhysicalMove d Label) → Bool
  | _snap, [] => true
  | snap, move :: rest =>
      if move ∈ snap.moves then
        checkFrom S (Snapshot.advance S snap move) rest
      else
        false


@[simp]
theorem checkFrom_nil (S : System d Label) (snap : Snapshot d Label) :
    checkFrom S snap [] = true := rfl


/-- Exact executable recurrence.  There is no hidden semantic test. -/
theorem checkFrom_cons_eq_true (S : System d Label)
    (snap : Snapshot d Label) (move : PhysicalMove d Label)
    (rest : List (PhysicalMove d Label)) :
    checkFrom S snap (move :: rest) = true ↔
      move ∈ snap.moves ∧
        checkFrom S (Snapshot.advance S snap move) rest = true := by
  by_cases hmem : move ∈ snap.moves <;>
    simp [checkFrom, hmem]


/-- Public checker: start from the raw data of a supplied exact
`EnabledFrontier`.  The body reads only `initial.moves`; it never invokes the
semantic exactness field. -/
def routeCheckB (S : System d Label) {start : S.State}
    (initial : EnabledFrontier S start)
    (route : List (PhysicalMove d Label)) : Bool :=
  checkFrom S (Snapshot.ofFrontier initial) route


/-! ## 5. Optional zero-based failure index -/


/-- Diagnostic scan.  `some i` is the zero-based index of the first proposed
move absent from the currently carried finite frontier; `none` means success.
It is kept separate from soundness so the core theorem remains Boolean. -/
def firstFailureFrom? (S : System d Label) :
    ℕ → Snapshot d Label → List (PhysicalMove d Label) → Option ℕ
  | _i, _snap, [] => none
  | i, snap, move :: rest =>
      if move ∈ snap.moves then
        firstFailureFrom? S (i + 1) (Snapshot.advance S snap move) rest
      else
        some i


/-- The diagnostic has exactly the same success criterion as the Boolean
checker. -/
theorem firstFailureFrom?_eq_none_iff (S : System d Label)
    (i : ℕ) (snap : Snapshot d Label)
    (route : List (PhysicalMove d Label)) :
    firstFailureFrom? S i snap route = none ↔
      checkFrom S snap route = true := by
  induction route generalizing i snap with
  | nil =>
      simp [firstFailureFrom?, checkFrom]
  | cons move rest ih =>
      by_cases hmem : move ∈ snap.moves
      · simp [firstFailureFrom?, checkFrom, hmem, ih]
      · simp [firstFailureFrom?, checkFrom, hmem]


/-- Public zero-based failure index. -/
def firstFailure? (S : System d Label) {start : S.State}
    (initial : EnabledFrontier S start)
    (route : List (PhysicalMove d Label)) : Option ℕ :=
  firstFailureFrom? S 0 (Snapshot.ofFrontier initial) route


@[simp]
theorem firstFailure?_eq_none_iff (S : System d Label)
    {start : S.State} (initial : EnabledFrontier S start)
    (route : List (PhysicalMove d Label)) :
    firstFailure? S initial route = none ↔
      routeCheckB S initial route = true := by
  exact firstFailureFrom?_eq_none_iff S 0
    (Snapshot.ofFrontier initial) route


/-! ## 6. Semantic reflection bridge -/


/-- A successful finite-membership choice from a genuine exact frontier makes
the proof-free snapshot update literally equal to the data of the existing
semantic `EnabledFrontier.advance`.


This theorem is the only bridge needed between the executable kernel and the
semantic frontier API. -/
theorem Snapshot.advance_ofFrontier
    {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) (hτ : S.temperature = 1)
    (move : PhysicalMove d Label) (hmem : move ∈ F.moves) :
    Snapshot.advance S (Snapshot.ofFrontier F) move =
      let enabled := (F.exact move.1 move.2).mp hmem
      Snapshot.ofFrontier (F.advance hτ enabled) := by
  let enabled : S.CanAttach st move.1 move.2 :=
    (F.exact move.1 move.2).mp hmem
  change Snapshot.advance S (Snapshot.ofFrontier F) move =
    Snapshot.ofFrontier (F.advance hτ enabled)
  apply Snapshot.ext
  · change st.1.place move.1 move.2 =
      (S.attachState st move.1 move.2 enabled).1
    exact (S.attachState_val st move.1 move.2 enabled).symm
  · rfl


/-! ## 7. Genuine soundness result -/


/-- What successful reflection produces: an actual legal chronological run,
an exact semantic frontier at its endpoint, and literal agreement of both raw
checker fields with that endpoint. -/
structure SoundRun (S : System d Label) (start : S.State)
    (initial : EnabledFrontier S start)
    (route : List (PhysicalMove d Label)) where
  finish : S.State
  frontier : EnabledFrontier S finish
  run : S.PlacementRun start
    (route.map (PhysicalMove.toPlacement S)) finish
  replay_eq :
    Snapshot.replay S (Snapshot.ofFrontier initial) route =
      Snapshot.ofFrontier frontier


namespace SoundRun


variable {S : System d Label} {start : S.State}
variable {initial : EnabledFrontier S start}
variable {route : List (PhysicalMove d Label)}


/-- Exact final raw assembly computed by the proof-free replay. -/
theorem final_assembly_eq
    (certificate : SoundRun S start initial route) :
    certificate.finish.1 =
      (Snapshot.replay S (Snapshot.ofFrontier initial) route).assembly := by
  exact (congrArg
    (fun snap : Snapshot d Label => snap.assembly)
    certificate.replay_eq).symm


/-- Exact final finite frontier computed by the proof-free replay. -/
theorem final_frontier_moves_eq
    (certificate : SoundRun S start initial route) :
    certificate.frontier.moves =
      (Snapshot.replay S (Snapshot.ofFrontier initial) route).moves := by
  exact (congrArg
    (fun snap : Snapshot d Label => snap.moves)
    certificate.replay_eq).symm


/-- Consequently the computed final finite frontier is exact over the whole
lattice, not merely over the route. -/
theorem final_exact
    (certificate : SoundRun S start initial route)
    (p : Geometry.Position d) (t : TileType d (GluePort Label)) :
    (p, t) ∈
        (Snapshot.replay S (Snapshot.ofFrontier initial) route).moves ↔
      S.CanAttach certificate.finish p t := by
  rw [← final_frontier_moves_eq certificate]
  exact certificate.frontier.exact p t


/-- Forget the explicit placement list if an ordinary finite-production witness
is what a downstream theorem wants. -/
theorem toFiniteProduces
    (certificate : SoundRun S start initial route) :
    S.FiniteProduces start certificate.finish :=
  System.PlacementRun.toFiniteProduces S certificate.run


end SoundRun


/-- Core induction.  Every semantic attachment witness is reconstructed from
finite frontier membership through `F.exact`; the executable checker itself
never asks `CanAttach`. -/
def checkFrom_sound (S : System d Label) (hτ : S.temperature = 1) :
    ∀ (route : List (PhysicalMove d Label))
      (start : S.State) (initial : EnabledFrontier S start),
      checkFrom S (Snapshot.ofFrontier initial) route = true →
        SoundRun S start initial route := by
  intro route
  induction route with
  | nil =>
      intro start initial _hcheck
      exact {
        finish := start
        frontier := initial
        run := System.PlacementRun.nil start
        replay_eq := rfl }
  | cons move rest ih =>
      intro start initial hcheck
      rcases (checkFrom_cons_eq_true S
        (Snapshot.ofFrontier initial) move rest).mp hcheck with
        ⟨hmem, htail⟩
      let enabled : S.CanAttach start move.1 move.2 :=
        (initial.exact move.1 move.2).mp hmem
      let nextFrontier := initial.advance hτ enabled
      have hsnapshot :
          Snapshot.advance S (Snapshot.ofFrontier initial) move =
            Snapshot.ofFrontier nextFrontier := by
        simpa [enabled, nextFrontier] using
          (Snapshot.advance_ofFrontier
            (S := S) initial hτ move hmem)
      have htail' :
          checkFrom S (Snapshot.ofFrontier nextFrontier) rest = true := by
        rw [← hsnapshot]
        exact htail
      have tailCertificate := ih
        (S.attachState start move.1 move.2 enabled)
        nextFrontier htail'
      refine {
        finish := tailCertificate.finish
        frontier := tailCertificate.frontier
        run := ?_
        replay_eq := ?_ }
      · exact System.PlacementRun.cons enabled tailCertificate.run
      · change Snapshot.replay S
          (Snapshot.advance S (Snapshot.ofFrontier initial) move) rest =
            Snapshot.ofFrontier tailCertificate.frontier
        rw [hsnapshot]
        exact tailCertificate.replay_eq


/-- Public soundness theorem: a successful Boolean scan is an actual finite
placement run and its replayed raw assembly/frontier are exactly the endpoint
state and exact semantic frontier. -/
def routeCheckB_sound (S : System d Label) (hτ : S.temperature = 1)
    {start : S.State} (initial : EnabledFrontier S start)
    (route : List (PhysicalMove d Label))
    (hcheck : routeCheckB S initial route = true) :
    SoundRun S start initial route := by
  apply checkFrom_sound S hτ route start initial
  simpa [routeCheckB] using hcheck


/-! ## 8. Finite data regressions -/


namespace Regression


/-- Two physical tiles may compete at one site while a remote move also
exists. -/
private def raceMoves : Finset (Bool × Bool) :=
  {(false, false), (false, true), (true, false)}


example : (false, false) ∈ raceMoves := by decide
example : (false, true) ∈ raceMoves := by decide


/-- Choosing either same-site competitor occupies the site, so both candidates
at that site disappear; the remote move remains. -/
example :
    finiteDelta false raceMoves ∅ = {(true, false)} := by
  decide


/-- The checker must not require every route move to belong to the initial
frontier.  A later move can be absent before a placement and appear in that
placement's finite gain. -/
private def initialMoves : Finset (Bool × Bool) :=
  {(false, false)}


private def gainedMoves : Finset (Bool × Bool) :=
  {(true, true)}


example : (true, true) ∉ initialMoves := by decide


example :
    (true, true) ∈ finiteDelta false initialMoves gainedMoves := by
  decide


/-- If the same physical move is already present and is independently gained
again, `Finset` union records one move, not a support multiplicity. -/
example :
    finiteDelta false {(true, true)} {(true, true)} = {(true, true)} := by
  decide


end Regression


end FrontierRoute
end Checker
end Tile
