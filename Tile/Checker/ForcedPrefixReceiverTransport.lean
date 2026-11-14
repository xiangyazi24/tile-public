/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.ForcedPrefix
public import Tile.ATAM.Frontier
public import Tile.Checker.PhysicalBonds

@[expose] public section


/-!
# Forced-prefix transport by physical receiver tables

A final platform may replace one endpoint tile and admit new tile types. Such
an operation is not a `SystemRelabeling` followed by additive extension. At
temperature one the correct finite interface is receiver correspondence: for
each occupied producer face, the final inventory's entire receiver fibre is
exactly the image of the original fibre under the chosen tile replacement.

Only producer faces that actually occur before an event need this certificate.
In particular, the last placed tile may expose a deliberately changed output;
its output does not become a premise about any earlier cut.

The resulting theorem transports the complete forced prefix, with its actual
raw states, positions, and replaced tile values. It assumes no target frontier
or target execution. The only target state supplied is the mapped initial
state, whose legality must be proved independently.
-/

set_option autoImplicit false

namespace Tile.Checker.ForcedPrefixReceiverTransport

open Tile.ATAM Tile.Geometry

variable {d : Nat} {A B : Type*} [DecidableEq A] [DecidableEq B]
variable {S : System d A} {T : System d B}

/-- A local face certificate reads both actual inventories. The equality
forbids extra receivers and also ensures that every old receiver survives. -/
def FaceCorrespondence
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (owner : TileType d (GluePort A)) (direction : Direction d) : Prop :=
  incomingTiles T (phi owner) direction =
    (incomingTiles S owner direction).image phi

/-- Whole-state receiver correspondence is needed only on faces looking into
vacant cells. Closed support faces require no receiver scan. -/
def CutCorrespondence
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (before : S.State) : Prop :=
  ∀ p owner, before.1 p = some owner → ∀ direction,
    Configuration.Vacant before.1 (nbr p direction) →
      FaceCorrespondence (S := S) (T := T) phi owner direction

/-- Exact frontier reflection for a tile replacement. No injectivity premise
is needed: a target attachment provides an original receiver witness, and the
source's later uniqueness theorem identifies that witness. -/
theorem canAttach_iff
    (hS : S.temperature = 1) (hT : T.temperature = 1)
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (before : S.State) (target : T.State)
    (hraw : ∀ q, target.1 q = (before.1 q).map phi)
    (hcut : CutCorrespondence (T := T) phi before)
    (p : Position d) (candidate : TileType d (GluePort B)) :
    T.CanAttach target p candidate ↔
      ∃ source, S.CanAttach before p source ∧ candidate = phi source := by
  have hvalue (q : Position d) : target.1 q = (before.1 q).map phi :=
    hraw q
  have hvacant : Configuration.Vacant target.1 p ↔
      Configuration.Vacant before.1 p := by
    simp only [Configuration.Vacant, hvalue, Option.map_eq_none_iff]
  constructor
  · intro hattach
    rcases (canAttach_one_neighbor_iff T hT target p candidate).mp hattach with
      ⟨hcandidate, hvac, direction, ownerT, hownerT, _, hbond⟩
    rw [hvalue] at hownerT
    rcases Option.map_eq_some_iff.mp hownerT with ⟨owner, howner, rfl⟩
    have hvacS := hvacant.mp hvac
    have hfibre := hcut _ owner howner direction.opposite (by
      simpa [nbr] using hvacS)
    have hm : candidate ∈ incomingTiles T (phi owner) direction.opposite := by
      apply mem_incomingTiles.mpr
      exact ⟨hcandidate, by simpa [bondStrength] using hbond⟩
    rw [hfibre] at hm
    rcases Finset.mem_image.mp hm with ⟨source, hsource, heq⟩
    rcases mem_incomingTiles.mp hsource with ⟨hsource, hsourceBond⟩
    refine ⟨source, ?_, heq.symm⟩
    apply (canAttach_one_neighbor_iff S hS before p source).mpr
    exact ⟨hsource, hvacS, direction, owner, howner, before.2.1 _ _ howner,
      by simpa [bondStrength] using hsourceBond⟩
  · rintro ⟨source, hattach, rfl⟩
    rcases (canAttach_one_neighbor_iff S hS before p source).mp hattach with
      ⟨hsource, hvac, direction, owner, howner, _, hbond⟩
    have hfibre := hcut _ owner howner direction.opposite (by
      simpa [nbr] using hvac)
    have hm : phi source ∈ incomingTiles T (phi owner) direction.opposite := by
      rw [hfibre]
      apply Finset.mem_image_of_mem
      apply mem_incomingTiles.mpr
      exact ⟨hsource, by simpa [bondStrength] using hbond⟩
    rcases mem_incomingTiles.mp hm with ⟨hsourceT, hbondT⟩
    apply (canAttach_one_neighbor_iff T hT target p (phi source)).mpr
    have hownerT : target.1 (Position.translate direction.step p) =
        some (phi owner) := by simp [hvalue, howner]
    exact ⟨hsourceT, hvacant.mpr hvac, direction, phi owner, hownerT,
      target.2.1 _ _ hownerT, by simpa [bondStrength] using hbondT⟩

/-- The source singleton frontier determines the target singleton frontier;
the full target inventory is quantified by `FaceCorrespondence`. -/
theorem unique_of_cut
    (hS : S.temperature = 1) (hT : T.temperature = 1)
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (before : S.State) (target : T.State)
    (hraw : ∀ q, target.1 q = (before.1 q).map phi)
    (hcut : CutCorrespondence (T := T) phi before)
    (expectedPosition : Position d) (expectedTile : TileType d (GluePort A))
    (hunique : ∀ p tile, S.CanAttach before p tile ↔
      p = expectedPosition ∧ tile = expectedTile)
    (p : Position d) (tile : TileType d (GluePort B)) :
    T.CanAttach target p tile ↔
      p = expectedPosition ∧ tile = phi expectedTile := by
  rw [canAttach_iff hS hT phi before target hraw hcut]
  constructor
  · rintro ⟨source, hsource, heq⟩
    rcases (hunique p source).mp hsource with ⟨rfl, rfl⟩
    exact ⟨rfl, heq⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨expectedTile, (hunique _ _).mpr ⟨rfl, rfl⟩, rfl⟩

/-- All pre-event cuts, but not the final endpoint, carry the receiver table.
This is the exact hypothesis needed when the endpoint opens a new output. -/
def PrefixCorrespondence {N : Nat} (P : ForcedPrefix S N)
    (phi : TileType d (GluePort A) → TileType d (GluePort B)) : Prop :=
  ∀ i : Fin N, CutCorrespondence (T := T) phi (P.state i.castSucc)

/-- A finite owner-face table is sufficient for every cut, regardless of the
word length or the number of placements. Its only geometry premise is that
every exposed producer face belongs to the named finite table. -/
theorem prefixCorrespondence_of_table {N : Nat} (P : ForcedPrefix S N)
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (faces : Finset (TileType d (GluePort A) × Direction d))
    (htable : ∀ face ∈ faces,
      FaceCorrespondence (S := S) (T := T) phi face.1 face.2)
    (hcoverage : ∀ i : Fin N, ∀ p owner,
      (P.state i.castSucc).1 p = some owner → ∀ direction,
      Configuration.Vacant (P.state i.castSucc).1 (nbr p direction) →
        (owner, direction) ∈ faces) :
    PrefixCorrespondence (T := T) P phi := by
  intro i p owner howner direction hvacant
  exact htable _ (hcoverage i p owner howner direction hvacant)

/-- Direct finite reflection of the owner-face table. This checker is meant
for small receiver fibres or numeric/indexed implementations of those fibres;
it is not a recommendation to reduce an entire physical inventory repeatedly. -/
def faceTableCheckB
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (faces : Finset (TileType d (GluePort A) × Direction d)) : Bool :=
  decide (∀ face ∈ faces, incomingTiles T (phi face.1) face.2 =
    (incomingTiles S face.1 face.2).image phi)

theorem faceTableCheckB_eq_true_iff
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (faces : Finset (TileType d (GluePort A) × Direction d)) :
    faceTableCheckB (S := S) (T := T) phi faces = true ↔
      ∀ face ∈ faces, FaceCorrespondence (S := S) (T := T) phi face.1 face.2 := by
  simp only [faceTableCheckB, decide_eq_true_eq, FaceCorrespondence]

/-- An owner can only come from the initial assembly or a prior placement.
The statement keeps the chronology index explicit, so the final output tile
need not belong to the pre-event owner alphabet. -/
theorem state_usesOnly_of_prior_tiles {N : Nat} (P : ForcedPrefix S N)
    (owners : Finset (TileType d (GluePort A)))
    (hinit : UsesOnly owners (P.state 0).1)
    (i : Fin (N + 1))
    (hprior : ∀ j : Fin N, j.val < i.val → P.tile j ∈ owners) :
    UsesOnly owners (P.state i).1 := by
  induction i using Fin.induction with
  | zero => exact hinit
  | succ j ih =>
      have hbefore : UsesOnly owners (P.state j.castSucc).1 :=
        ih (fun k hk => hprior k (Nat.lt_trans hk (Nat.lt_succ_self j.val)))
      intro p tile hvalue
      rw [P.state_succ_raw] at hvalue
      by_cases hp : p = P.pos j
      · subst p
        rw [Configuration.place_same] at hvalue
        have htile : P.tile j = tile := Option.some.inj hvalue
        rw [← htile]
        exact hprior j (Nat.lt_succ_self j.val)
      · rw [Configuration.place_of_ne _ _ hp] at hvalue
        exact hbefore p tile hvalue

/-- A fixed table for a finite owner alphabet closes every pre-event cut of
an arbitrary-length prefix. Only the seed and all nonfinal placement tiles
must belong to that alphabet; no cut-by-cut certificate is requested. -/
theorem prefixCorrespondence_of_ownerTable {N : Nat} (P : ForcedPrefix S N)
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    (owners : Finset (TileType d (GluePort A)))
    (htable : ∀ owner ∈ owners, ∀ direction,
      FaceCorrespondence (S := S) (T := T) phi owner direction)
    (hinit : UsesOnly owners (P.state 0).1)
    (hnonfinal : ∀ j : Fin N, j.val + 1 < N → P.tile j ∈ owners) :
    PrefixCorrespondence (T := T) P phi := by
  intro i p owner howner direction _hvacant
  apply htable owner _ direction
  apply state_usesOnly_of_prior_tiles P owners hinit i.castSucc _ p owner howner
  intro j hji
  apply hnonfinal j
  have hi := i.isLt
  simp only [Fin.val_castSucc] at hji
  omega

/-- Replace every chronological tile while retaining every coordinate and every
cut's exact raw configuration. Target states are built by genuine attachment,
so their legality and stability are derived rather than carried as premises. -/
theorem forcedPrefix_exists
    (hS : S.temperature = 1) (hT : T.temperature = 1)
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    {N : Nat} (P : ForcedPrefix S N)
    (initial : T.State)
    (hraw : ∀ q, initial.1 q = ((P.state 0).1 q).map phi)
    (hprefix : PrefixCorrespondence (T := T) P phi) :
    ∃ Q : ForcedPrefix T N,
      Q.state 0 = initial ∧
      (∀ i q, (Q.state i).1 q = ((P.state i).1 q).map phi) ∧
      (∀ i, Q.pos i = P.pos i) ∧
      (∀ i, Q.tile i = phi (P.tile i)) := by
  induction N generalizing initial with
  | zero =>
      refine ⟨ForcedPrefix.nil initial, rfl, ?_, ?_, ?_⟩
      · intro i q
        have hi : i = 0 := Fin.eq_zero i
        subst i
        exact hraw q
      · intro i; exact i.elim0
      · intro i; exact i.elim0
  | succ N ih =>
      have hfrontier : ∀ p tile, T.CanAttach initial p tile ↔
          p = P.pos 0 ∧ tile = phi (P.tile 0) :=
        unique_of_cut hS hT phi (P.state 0) initial hraw
          (hprefix 0) (P.pos 0) (P.tile 0) (P.unique 0)
      let hattach : T.CanAttach initial (P.pos 0) (phi (P.tile 0)) :=
        (hfrontier _ _).mpr ⟨rfl, rfl⟩
      let next : T.State := T.attachState initial (P.pos 0) (phi (P.tile 0)) hattach
      have hnext : ∀ q, next.1 q = ((P.tail.state 0).1 q).map phi := by
        intro q
        change (T.attachState initial (P.pos 0) (phi (P.tile 0)) hattach).1 q =
          ((P.state (Fin.succ 0)).1 q).map phi
        rw [T.attachState_val, P.state_succ_raw]
        by_cases heq : q = P.pos 0
        · subst q
          simp [Configuration.place]
        · simp [Configuration.place, heq, hraw]
      have htail : PrefixCorrespondence (T := T) P.tail phi := by
        intro i
        simpa only [ForcedPrefix.tail_state, Fin.succ_castSucc] using hprefix i.succ
      obtain ⟨Q, hQstart, hQraw, hQpos, hQtile⟩ := ih P.tail next hnext htail
      let R := ForcedPrefix.prepend Q initial (P.pos 0) (phi (P.tile 0))
        hattach hfrontier hQstart.symm
      refine ⟨R, rfl, ?_, ?_, ?_⟩
      · intro i q
        cases i using Fin.cases with
        | zero => exact hraw q
        | succ i => exact hQraw i q
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact hQpos i
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact hQtile i

/-- End-to-end form: one fixed owner table replaces arbitrarily many
cut-by-cut extension seals. The last placed tile may leave the owner alphabet. -/
theorem forcedPrefix_of_ownerTable_exists
    (hS : S.temperature = 1) (hT : T.temperature = 1)
    (phi : TileType d (GluePort A) → TileType d (GluePort B))
    {N : Nat} (P : ForcedPrefix S N)
    (owners : Finset (TileType d (GluePort A)))
    (htable : ∀ owner ∈ owners, ∀ direction,
      FaceCorrespondence (S := S) (T := T) phi owner direction)
    (hinit : UsesOnly owners (P.state 0).1)
    (hnonfinal : ∀ j : Fin N, j.val + 1 < N → P.tile j ∈ owners)
    (initial : T.State)
    (hraw : ∀ q, initial.1 q = ((P.state 0).1 q).map phi) :
    ∃ Q : ForcedPrefix T N,
      Q.state 0 = initial ∧
      (∀ i q, (Q.state i).1 q = ((P.state i).1 q).map phi) ∧
      (∀ i, Q.pos i = P.pos i) ∧
      (∀ i, Q.tile i = phi (P.tile i)) :=
  forcedPrefix_exists hS hT phi P initial hraw
    (prefixCorrespondence_of_ownerTable P phi owners htable hinit hnonfinal)

#print axioms forcedPrefix_of_ownerTable_exists

#print axioms faceTableCheckB_eq_true_iff
#print axioms state_usesOnly_of_prior_tiles
#print axioms prefixCorrespondence_of_ownerTable
#print axioms forcedPrefix_exists

#print axioms canAttach_iff
#print axioms unique_of_cut
#print axioms prefixCorrespondence_of_table

end Tile.Checker.ForcedPrefixReceiverTransport
