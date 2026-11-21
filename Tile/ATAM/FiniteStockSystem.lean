/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Frontier

/-! # Physical systems from finite role and face tables

Roles name literal six-face tiles; the stock is their finite image. A finite
placement list specifies the anchored seed. Its static assembly and stability
certificate is explicit: finite data alone do not imply a legal seed.

Receiver tables express at-most-one stocked matching role. The conversion to
a physical unique receiver additionally requires a stocked matching witness
and positive glue strength. Per-face checks remain available when a global
table fails. Occupancy-masked live-output checks are likewise finite static
predicates, not reachability or frontier assumptions.
-/

set_option autoImplicit false
namespace Tile.ATAM.FiniteStockSystem
open Tile.Geometry

variable {Role Glue : Type} [DecidableEq Role] [Fintype Role] [DecidableEq Glue]

local instance : DecidableEq (Position 3) :=
  fun a b => Fintype.decidablePiFintype a b
local instance : DecidableEq (TileType 3 (GluePort Glue)) :=
  fun a b => Fintype.decidablePiFintype a b

/-- The physical inventory identifies roles with equal complete face tables. -/
def tileSet (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role) :
    Finset (TileType 3 (GluePort Glue)) := stock.image faces

omit [DecidableEq Role] [Fintype Role] in
/-- Membership is exactly the image of a stocked literal role. -/
theorem mem_tileSet (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (t : TileType 3 (GluePort Glue)) :
    t ∈ tileSet faces stock ↔ ∃ r ∈ stock, faces r = t := Finset.mem_image

/-- A finite, decidable extensional separation test for the six-face rows. -/
def FacesInjective (faces : Role → TileType 3 (GluePort Glue)) : Prop :=
  ∀ r s, (∀ d, faces r d = faces s d) → r = s

instance (faces : Role → TileType 3 (GluePort Glue)) : Decidable (FacesInjective faces) :=
  inferInstanceAs (Decidable (∀ r s, (∀ d, faces r d = faces s d) → r = s))

omit [DecidableEq Role] [Fintype Role] [DecidableEq Glue] in
/-- The finite face-separation check implies injectivity of the physical tile map. -/
theorem tile_injective_of_faces (faces : Role → TileType 3 (GluePort Glue))
    (h : FacesInjective faces) : Function.Injective faces :=
  fun r s hrs => h r s (congrFun hrs)

omit [DecidableEq Role] [Fintype Role] [DecidableEq Glue] in
/-- This decidable check is exactly physical tile injectivity, not a stronger tag test. -/
theorem facesInjective_iff (faces : Role → TileType 3 (GluePort Glue)) :
    FacesInjective faces ↔ Function.Injective faces := by
  constructor
  · exact tile_injective_of_faces faces
  · intro h r s hrs
    exact h (funext hrs)

/-- First-position lookup decodes a literal seed placement list. Distinct
positions are required by `SeedCertificate`, so certified data never overwrite. -/
def seedRaw (faces : Role → TileType 3 (GluePort Glue))
    (seed : List (Position 3 × Role)) : RawAssembly 3 (GluePort Glue) := fun p =>
  (seed.find? fun entry => entry.1 = p).map (fun entry => faces entry.2)

omit [DecidableEq Role] [Fintype Role] [DecidableEq Glue] in
/-- Every occupied seed cell comes from one of its literal placements. -/
theorem seedRaw_eq_some (faces : Role → TileType 3 (GluePort Glue))
    (seed : List (Position 3 × Role)) {p : Position 3}
    {t : TileType 3 (GluePort Glue)} (h : seedRaw faces seed p = some t) :
    ∃ entry ∈ seed, entry.1 = p ∧ faces entry.2 = t := by
  rw [seedRaw, Option.map_eq_some_iff] at h
  obtain ⟨entry, hfind, htile⟩ := h
  have hp := List.find?_some hfind
  exact ⟨entry, List.mem_of_find?_eq_some hfind,
    of_decide_eq_true hp, htile⟩

omit [DecidableEq Role] [Fintype Role] [DecidableEq Glue] in
/-- Position uniqueness ensures every literal placement survives lookup. -/
theorem seedRaw_of_mem (faces : Role → TileType 3 (GluePort Glue))
    (seed : List (Position 3 × Role)) (hnd : (seed.map Prod.fst).Nodup)
    {p : Position 3} {r : Role} (hmem : (p, r) ∈ seed) :
    seedRaw faces seed p = some (faces r) := by
  unfold seedRaw
  induction seed with
  | nil => simp at hmem
  | cons entry rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | hmem
    · subst heq
      simp
    · have hne : entry.1 ≠ p := by
        intro hfst
        apply hnd.1
        rw [hfst]
        exact List.mem_map.mpr ⟨(p, r), hmem, rfl⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 hmem

omit [DecidableEq Role] [Fintype Role] [DecidableEq Glue] in
/-- Finite support is derived from the list, with no supplied finiteness premise. -/
theorem seedRaw_finite (faces : Role → TileType 3 (GluePort Glue))
    (seed : List (Position 3 × Role)) : (seedRaw faces seed).support.Finite := by
  apply (Finset.finite_toSet (seed.map Prod.fst).toFinset).subset
  intro p hp
  have hn := (Configuration.mem_support _ _).mp hp
  cases h : seedRaw faces seed p with
  | none => exact (hn h).elim
  | some t =>
    obtain ⟨entry, hentry, rfl, _⟩ := seedRaw_eq_some faces seed h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, hentry, rfl⟩)

/-- Static seed obligations: literal position uniqueness, stocked roles,
nonempty spatial assembly, and temperature-one cut stability. These do not
assume any subsequent execution, receiver or frontier conclusion. -/
structure SeedCertificate (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) : Prop where
  positions_nodup : (seed.map Prod.fst).Nodup
  stocked : ∀ entry ∈ seed, entry.2 ∈ stock
  isAssembly : IsAssembly (seedRaw faces seed)
  stable : Stable 1 physics.interactionLaw (seedRaw faces seed)

omit [DecidableEq Role] [Fintype Role] in
/-- Seed inventory membership is derived from its listed, checked roles. -/
theorem seedRaw_usesOnly (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (h : SeedCertificate physics faces stock seed) :
    UsesOnly (tileSet faces stock) (seedRaw faces seed) := by
  intro p t ht
  obtain ⟨entry, hentry, _, htile⟩ := seedRaw_eq_some faces seed ht
  exact (mem_tileSet faces stock t).2 ⟨entry.2, h.stocked entry hentry, htile⟩

/-- The actual anchored physical system with the literal seed and temperature one. -/
def system (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (h : SeedCertificate physics faces stock seed) :
    System 3 Glue where
  glue := physics
  tileSet := tileSet faces stock
  seed := seedRaw faces seed
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := seedRaw_finite faces seed
  seed_isAssembly := h.isAssembly
  seed_usesOnly := seedRaw_usesOnly physics faces stock seed h
  seed_stable := h.stable

omit [DecidableEq Role] [Fintype Role] in
/-- The factory is definitionally temperature one. -/
theorem system_temperatureOne (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (h : SeedCertificate physics faces stock seed) :
    (system physics faces stock seed h).TemperatureOne := rfl

omit [DecidableEq Role] [Fintype Role] in
/-- Exact inventory characterization for the constructed physical system. -/
theorem system_tileSet (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (h : SeedCertificate physics faces stock seed)
    (t : TileType 3 (GluePort Glue)) :
    t ∈ (system physics faces stock seed h).tileSet ↔ ∃ r ∈ stock, faces r = t :=
  mem_tileSet faces stock t

/-! ## Decidable receiver tables with a separate existence witness -/

/-- A role matches a nonblank outgoing glue on its opposite face. Zero-strength
glues may match; physical positivity is deliberately checked separately. -/
def Receives (faces : Role → TileType 3 (GluePort Glue))
    (r : Role) (d : Direction 3) (s : Role) : Prop :=
  (faces r d).isSome ∧ faces s d.opposite = faces r d

instance (faces : Role → TileType 3 (GluePort Glue)) (r : Role) (d : Direction 3)
    (s : Role) : Decidable (Receives faces r d s) :=
  inferInstanceAs (Decidable ((faces r d).isSome ∧ faces s d.opposite = faces r d))

/-- At most one stocked role matches one specified source face. The source
need not itself be stocked, allowing checks on independently supplied probes. -/
def UniqueReceiverAt (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (r : Role) (d : Direction 3) : Prop :=
  ∀ s ∈ stock, ∀ t ∈ stock, Receives faces r d s → Receives faces r d t → s = t

instance (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (r : Role) (d : Direction 3) : Decidable (UniqueReceiverAt faces stock r d) :=
  inferInstanceAs (Decidable (∀ s ∈ stock, ∀ t ∈ stock,
    Receives faces r d s → Receives faces r d t → s = t))

/-- Global finite table. This need not hold for a system whose scheduled
forward faces individually have unique receivers. -/
def UniqueReceiverTable (faces : Role → TileType 3 (GluePort Glue))
    (stock : Finset Role) : Prop := ∀ r d, UniqueReceiverAt faces stock r d

instance (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role) :
    Decidable (UniqueReceiverTable faces stock) :=
  inferInstanceAs (Decidable (∀ r d, UniqueReceiverAt faces stock r d))

omit [DecidableEq Role] [Fintype Role] [DecidableEq Glue] in
/-- A global table supplies each local table without adding receiver existence. -/
theorem UniqueReceiverTable.at {faces : Role → TileType 3 (GluePort Glue)}
    {stock : Finset Role} (h : UniqueReceiverTable faces stock) (r : Role)
    (d : Direction 3) : UniqueReceiverAt faces stock r d := h r d

omit [DecidableEq Role] [Fintype Role] in
/-- At-most-one matching role plus a stocked, positive matching witness gives
an actual unique physical receiver over the complete constructed inventory. -/
theorem uniqueIncoming_of_table (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (hseed : SeedCertificate physics faces stock seed)
    (r s : Role) (d : Direction 3) (g : Glue)
    (hunique : UniqueReceiverAt faces stock r d) (hs : s ∈ stock)
    (hsource : faces r d = some g) (hreceiver : faces s d.opposite = some g)
    (hpositive : 0 < physics.strength g) :
    UniqueIncomingTile (system physics faces stock seed hseed) d.opposite
      (faces r d) (faces s) := by
  refine ⟨(mem_tileSet faces stock _).2 ⟨s, hs, rfl⟩, ?_⟩
  intro t ht
  obtain ⟨q, hq, rfl⟩ := (mem_tileSet faces stock t).1 ht
  constructor
  · intro hb
    obtain ⟨a, hqa, hra, _⟩ := (GluePhysics.bond_pos_iff physics _ _).1 hb
    have hreceives : Receives faces r d q := by
      exact ⟨by rw [hra]; rfl, hqa.trans hra.symm⟩
    have hsreceives : Receives faces r d s := by
      exact ⟨by rw [hsource]; rfl, hreceiver.trans hsource.symm⟩
    exact congrArg faces (hunique q hq s hs hreceives hsreceives)
  · intro ht
    rw [ht, hsource, hreceiver]
    change 0 < physics.bond (some g) (some g)
    rwa [GluePhysics.bond_same]

/-! ## Contextual checks compare physical tiles, not syntactic role names -/

/-- A finite physical receiver test: the designated tile has a stocked role
witness, and positive receivers are exactly that face row. Distinct roles
with identical tiles are permitted. This includes existence and positivity. -/
def ReceiverAt (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (r : Role) (d : Direction 3) (receiver : Role) : Prop :=
  (∃ witness ∈ stock, faces witness = faces receiver) ∧
    ∀ s ∈ stock,
      (0 < physics.bond (faces s d.opposite) (faces r d) ↔ faces s = faces receiver)

instance (physics : GluePhysics Glue) (faces : Role → TileType 3 (GluePort Glue))
    (stock : Finset Role) (r : Role) (d : Direction 3) (receiver : Role) :
    Decidable (ReceiverAt physics faces stock r d receiver) :=
  inferInstanceAs (Decidable ((∃ witness ∈ stock, faces witness = faces receiver) ∧
    ∀ s ∈ stock,
      (0 < physics.bond (faces s d.opposite) (faces r d) ↔ faces s = faces receiver)))

omit [DecidableEq Role] [Fintype Role] in
/-- The extensional finite test is equivalent to whole-inventory physical
uniqueness. No injectivity of the role presentation is required. -/
theorem receiverAt_iff_uniqueIncoming (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (hseed : SeedCertificate physics faces stock seed)
    (r receiver : Role) (d : Direction 3) :
    ReceiverAt physics faces stock r d receiver ↔
      UniqueIncomingTile (system physics faces stock seed hseed) d.opposite
        (faces r d) (faces receiver) := by
  constructor
  · intro h
    refine ⟨(mem_tileSet faces stock _).2 h.1, ?_⟩
    intro t ht
    obtain ⟨s, hs, rfl⟩ := (mem_tileSet faces stock t).1 ht
    exact h.2 s hs
  · intro h
    refine ⟨(mem_tileSet faces stock _).1 h.1, ?_⟩
    intro s hs
    exact h.2 (faces s) ((mem_tileSet faces stock _).2 ⟨s, hs, rfl⟩)

/-- A blocked neighbour eliminates the entire direction. If it is vacant,
one physical receiver is required; occupancy never separates two candidate
tiles at the same vacant position. The mask's accuracy is a separate obligation. -/
def ContextualReceiver (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (r : Role) (d : Direction 3) (occupied : Direction 3 → Bool) (receiver : Role) : Prop :=
  occupied d = true ∨ ReceiverAt physics faces stock r d receiver

instance (physics : GluePhysics Glue) (faces : Role → TileType 3 (GluePort Glue))
    (stock : Finset Role) (r : Role) (d : Direction 3) (occupied : Direction 3 → Bool)
    (receiver : Role) : Decidable (ContextualReceiver physics faces stock r d occupied receiver) :=
  inferInstanceAs (Decidable (occupied d = true ∨ ReceiverAt physics faces stock r d receiver))

omit [DecidableEq Role] [Fintype Role] in
/-- Exact contextual interpretation in the physical factory system. -/
theorem contextualReceiver_iff (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (hseed : SeedCertificate physics faces stock seed)
    (r receiver : Role) (d : Direction 3) (occupied : Direction 3 → Bool) :
    ContextualReceiver physics faces stock r d occupied receiver ↔
      occupied d = true ∨ UniqueIncomingTile (system physics faces stock seed hseed)
        d.opposite (faces r d) (faces receiver) := by
  rw [ContextualReceiver, receiverAt_iff_uniqueIncoming physics faces stock seed hseed]

omit [DecidableEq Role] [Fintype Role] in
/-- At an unoccupied neighbour the contextual check supplies an actual receiver. -/
theorem uniqueIncoming_of_contextual (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (hseed : SeedCertificate physics faces stock seed)
    (r receiver : Role) (d : Direction 3) (occupied : Direction 3 → Bool)
    (h : ContextualReceiver physics faces stock r d occupied receiver)
    (hvacant : occupied d = false) :
    UniqueIncomingTile (system physics faces stock seed hseed)
      d.opposite (faces r d) (faces receiver) := by
  rcases (contextualReceiver_iff physics faces stock seed hseed r receiver d occupied).1 h
    with hblocked | hreceiver
  · rw [hvacant] at hblocked
    contradiction
  · exact hreceiver

/-! ## Occupancy-masked live-output tables -/

/-- An unoccupied direction is live when at least one stocked role forms a
positive physical bond there. This is decidable without a finite glue type. -/
def LiveOutput (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (r : Role) (occupied : Direction 3 → Bool) (d : Direction 3) : Prop :=
  occupied d = false ∧ ∃ s ∈ stock, 0 < physics.bond (faces s d.opposite) (faces r d)

instance (physics : GluePhysics Glue) (faces : Role → TileType 3 (GluePort Glue))
    (stock : Finset Role) (r : Role) (occupied : Direction 3 → Bool) (d : Direction 3) :
    Decidable (LiveOutput physics faces stock r occupied d) :=
  inferInstanceAs (Decidable (occupied d = false ∧
    ∃ s ∈ stock, 0 < physics.bond (faces s d.opposite) (faces r d)))

/-- At most one output remains live after occupied neighbours are masked.
The mask is supplied static geometry; this predicate does not prove it reachable. -/
def NoTwoLiveOutputs (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (r : Role) (occupied : Direction 3 → Bool) : Prop :=
  ∀ d e, LiveOutput physics faces stock r occupied d →
    LiveOutput physics faces stock r occupied e → d = e

instance (physics : GluePhysics Glue) (faces : Role → TileType 3 (GluePort Glue))
    (stock : Finset Role) (r : Role) (occupied : Direction 3 → Bool) :
    Decidable (NoTwoLiveOutputs physics faces stock r occupied) :=
  inferInstanceAs (Decidable (∀ d e, LiveOutput physics faces stock r occupied d →
    LiveOutput physics faces stock r occupied e → d = e))

omit [DecidableEq Role] [Fintype Role] in
/-- The finite live-output test is exactly unoccupiedness plus a nonempty
physical incoming fibre in the complete factory inventory. -/
theorem liveOutput_iff (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (hseed : SeedCertificate physics faces stock seed)
    (r : Role) (occupied : Direction 3 → Bool) (d : Direction 3) :
    LiveOutput physics faces stock r occupied d ↔
      occupied d = false ∧
        (incomingTiles (system physics faces stock seed hseed) (faces r) d).Nonempty := by
  constructor
  · rintro ⟨hmask, s, hs, hbond⟩
    exact ⟨hmask, faces s, mem_incomingTiles.mpr
      ⟨(mem_tileSet faces stock _).2 ⟨s, hs, rfl⟩, hbond⟩⟩
  · rintro ⟨hmask, t, ht⟩
    obtain ⟨hstock, hbond⟩ := mem_incomingTiles.mp ht
    obtain ⟨s, hs, rfl⟩ := (mem_tileSet faces stock t).1 hstock
    exact ⟨hmask, s, hs, hbond⟩

omit [DecidableEq Role] [Fintype Role] in
/-- The finite crossing check rules out two distinct unoccupied directions
with physical receivers, provided the supplied mask is used as stated. -/
theorem noTwoLiveOutputs_directions (physics : GluePhysics Glue)
    (faces : Role → TileType 3 (GluePort Glue)) (stock : Finset Role)
    (seed : List (Position 3 × Role)) (hseed : SeedCertificate physics faces stock seed)
    (r : Role) (occupied : Direction 3 → Bool)
    (h : NoTwoLiveOutputs physics faces stock r occupied) (d e : Direction 3)
    (hd : occupied d = false) (he : occupied e = false)
    (hdin : (incomingTiles (system physics faces stock seed hseed) (faces r) d).Nonempty)
    (hein : (incomingTiles (system physics faces stock seed hseed) (faces r) e).Nonempty) :
    d = e := by
  exact h d e ((liveOutput_iff physics faces stock seed hseed r occupied d).2 ⟨hd, hdin⟩)
    ((liveOutput_iff physics faces stock seed hseed r occupied e).2 ⟨he, hein⟩)

#print axioms mem_tileSet
#print axioms tile_injective_of_faces
#print axioms facesInjective_iff
#print axioms seedRaw_eq_some
#print axioms seedRaw_of_mem
#print axioms seedRaw_finite
#print axioms seedRaw_usesOnly
#print axioms system_temperatureOne
#print axioms system_tileSet
#print axioms UniqueReceiverTable.at
#print axioms uniqueIncoming_of_table
#print axioms receiverAt_iff_uniqueIncoming
#print axioms contextualReceiver_iff
#print axioms uniqueIncoming_of_contextual
#print axioms liveOutput_iff
#print axioms noTwoLiveOutputs_directions

end Tile.ATAM.FiniteStockSystem
