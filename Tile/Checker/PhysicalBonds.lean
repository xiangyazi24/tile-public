/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System

@[expose] public section


/-!
# Executable atlas of every positive physical bond

This file supplies the state-independent half of the whole-inventory
attachment firewall.  The finite universe is built from the actual physical
tile set of a `System`, not from logical role constructors.  Consequently two
roles that denote the same extensional tile are automatically deduplicated.

The checker compares an untrusted proposed atlas with a direct computation of
`bondStrength` on every ordered pair of physical tiles and every direction.
It does not classify positions, states, or `CanAttach`; those remain downstream
semantic obligations.
-/

namespace Tile
namespace Checker

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## Semantic temperature-one boundary -/

/-- At temperature one, a whole-system attachment is exactly inventory
membership, vacancy, and one actual occupied-neighbor positive bond.  Multiple
supporting neighbors may exist; this theorem selects one witness and does not
claim uniqueness. -/
theorem canAttach_one_neighbor_iff (S : System d Label)
    (htemperature : S.temperature = 1) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    S.CanAttach before p tile ↔
      tile ∈ S.tileSet ∧ Configuration.Vacant before.1 p ∧
        ∃ direction neighbor,
          before.1 (Geometry.Position.translate direction.step p) =
              some neighbor ∧
            neighbor ∈ S.tileSet ∧
              0 < bondStrength S.glue.interactionLaw
                tile neighbor direction := by
  constructor
  · rintro ⟨htile, henabled⟩
    rw [htemperature] at henabled
    rcases (enabledAt_one_iff S.glue.interactionLaw before.1 p tile).mp
        henabled with ⟨hfree, direction, hsupport⟩
    unfold SupportingSide contribution at hsupport
    cases hneighbor : before.1
        (Geometry.Position.translate direction.step p) with
    | none => simp [hneighbor] at hsupport
    | some neighbor =>
        refine ⟨htile, hfree, direction, neighbor, hneighbor, ?_, ?_⟩
        · exact before.2.1 _ _ hneighbor
        · simpa [hneighbor] using hsupport
  · rintro ⟨htile, hfree, direction, neighbor, hneighbor, _hneighborMem,
      hbond⟩
    refine ⟨htile, ?_⟩
    rw [htemperature]
    apply (enabledAt_one_iff S.glue.interactionLaw before.1 p tile).2
    refine ⟨hfree, direction, ?_⟩
    unfold SupportingSide contribution
    simpa [hneighbor] using hbond

/-- Candidate tile, occupied neighbor tile, and the direction from the
candidate cell to that neighbor. -/
abbrev PhysicalBondKey (d : ℕ) (Label : Type*) :=
  (TileType d (GluePort Label) × TileType d (GluePort Label)) ×
    Geometry.Direction d

namespace PhysicalBondKey

def candidate (k : PhysicalBondKey d Label) : TileType d (GluePort Label) :=
  k.1.1

def neighbor (k : PhysicalBondKey d Label) : TileType d (GluePort Label) :=
  k.1.2

def direction (k : PhysicalBondKey d Label) : Geometry.Direction d :=
  k.2

end PhysicalBondKey

/-- Every ordered physical tile pair in the actual system carrier, in every
grid direction. -/
def physicalBondUniverse (S : System d Label) :
    Finset (PhysicalBondKey d Label) :=
  (S.tileSet ×ˢ S.tileSet) ×ˢ Finset.univ

@[simp]
theorem mem_physicalBondUniverse_iff (S : System d Label)
    (k : PhysicalBondKey d Label) :
    k ∈ physicalBondUniverse S ↔
      k.candidate ∈ S.tileSet ∧ k.neighbor ∈ S.tileSet := by
  simp [physicalBondUniverse, PhysicalBondKey.candidate,
    PhysicalBondKey.neighbor]

/-- The kernel-computed set of all positive bonds over the physical carrier. -/
def expectedPositiveBonds (S : System d Label) :
    Finset (PhysicalBondKey d Label) :=
  (physicalBondUniverse S).filter fun k =>
    0 < bondStrength S.glue.interactionLaw
      k.candidate k.neighbor k.direction

/-- Finite data proposed by a generator.  No entry is trusted until `check`
reduces to `true`. -/
structure PositiveBondAtlas (S : System d Label) where
  positive : Finset (PhysicalBondKey d Label)

/-- Check both completeness and absence of spurious entries by literal
equality with the kernel-computed table. -/
def checkPositiveBondAtlas (S : System d Label)
    (atlas : PositiveBondAtlas S) : Bool :=
  decide (atlas.positive = expectedPositiveBonds S)

theorem checkPositiveBondAtlas_sound (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true) :
    atlas.positive = expectedPositiveBonds S := by
  exact of_decide_eq_true hcheck

/-- Accepted atlas membership is exactly physical inventory membership plus
an actual positive bond. -/
theorem mem_positive_iff (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    (k : PhysicalBondKey d Label) :
    k ∈ atlas.positive ↔
      (k.candidate ∈ S.tileSet ∧ k.neighbor ∈ S.tileSet) ∧
        0 < bondStrength S.glue.interactionLaw
          k.candidate k.neighbor k.direction := by
  rw [checkPositiveBondAtlas_sound S atlas hcheck]
  simp [expectedPositiveBonds]

/-- The direction-sensitive physical consumer fiber of one occupied neighbor
tile.  Candidates are drawn from `S.tileSet`, so this is a whole-carrier fiber. -/
def incomingFiber (S : System d Label) (atlas : PositiveBondAtlas S)
    (neighbor : TileType d (GluePort Label))
    (direction : Geometry.Direction d) :
    Finset (TileType d (GluePort Label)) :=
  S.tileSet.filter fun candidate =>
    ((candidate, neighbor), direction) ∈ atlas.positive

theorem mem_incomingFiber_iff (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    {neighbor candidate : TileType d (GluePort Label)}
    (hneighbor : neighbor ∈ S.tileSet)
    (direction : Geometry.Direction d) :
    candidate ∈ incomingFiber S atlas neighbor direction ↔
      candidate ∈ S.tileSet ∧
        0 < bondStrength S.glue.interactionLaw
          candidate neighbor direction := by
  simp only [incomingFiber, Finset.mem_filter]
  rw [mem_positive_iff S atlas hcheck]
  simp [PhysicalBondKey.candidate, PhysicalBondKey.neighbor,
    PhysicalBondKey.direction, hneighbor]

/-! ## Face-oriented receiver certificates -/

/-- Exact physical receivers on the neighbor cell across one producer face. -/
def ExactReceivers (S : System d Label)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d)
    (allowed : Finset (TileType d (GluePort Label))) : Prop :=
  ∀ candidate, candidate ∈ S.tileSet →
    (0 < bondStrength S.glue.interactionLaw producer candidate outward ↔
      candidate ∈ allowed)

/-- No physical system tile can bind across this producer face. -/
def NoReceiver (S : System d Label)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d) : Prop :=
  ∀ candidate, candidate ∈ S.tileSet →
    bondStrength S.glue.interactionLaw producer candidate outward = 0

/-- Direct finite reflection check for one exact face receiver fiber. -/
def exactReceiversB (S : System d Label)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d)
    (allowed : Finset (TileType d (GluePort Label))) : Bool :=
  decide
    ((S.tileSet.filter fun candidate =>
      (0 < bondStrength S.glue.interactionLaw producer candidate outward) ↔
        candidate ∈ allowed) = S.tileSet)

theorem exactReceiversB_sound (S : System d Label)
    {producer : TileType d (GluePort Label)}
    {outward : Geometry.Direction d}
    {allowed : Finset (TileType d (GluePort Label))}
    (hcheck : exactReceiversB S producer outward allowed = true) :
    ExactReceivers S producer outward allowed := by
  intro candidate hcandidate
  have heq :
      (S.tileSet.filter fun candidate =>
        (0 < bondStrength S.glue.interactionLaw producer candidate outward) ↔
          candidate ∈ allowed) = S.tileSet :=
    of_decide_eq_true hcheck
  have hmem : candidate ∈ S.tileSet.filter fun candidate =>
      (0 < bondStrength S.glue.interactionLaw producer candidate outward) ↔
        candidate ∈ allowed := by
    rw [heq]
    exact hcandidate
  exact (Finset.mem_filter.mp hmem).2

theorem exactReceiversB_complete (S : System d Label)
    {producer : TileType d (GluePort Label)}
    {outward : Geometry.Direction d}
    {allowed : Finset (TileType d (GluePort Label))}
    (hexact : ExactReceivers S producer outward allowed) :
    exactReceiversB S producer outward allowed = true := by
  apply decide_eq_true
  ext candidate
  constructor
  · exact fun h => (Finset.mem_filter.mp h).1
  · intro hcandidate
    exact Finset.mem_filter.mpr ⟨hcandidate, hexact candidate hcandidate⟩

theorem exactReceiversB_eq_true_iff (S : System d Label)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d)
    (allowed : Finset (TileType d (GluePort Label))) :
    exactReceiversB S producer outward allowed = true ↔
      ExactReceivers S producer outward allowed :=
  ⟨exactReceiversB_sound S, exactReceiversB_complete S⟩

theorem noReceiver_of_exact_empty (S : System d Label)
    {producer : TileType d (GluePort Label)}
    {outward : Geometry.Direction d}
    (hexact : ExactReceivers S producer outward ∅) :
    NoReceiver S producer outward := by
  intro candidate hcandidate
  apply Nat.eq_zero_of_not_pos
  intro hpositive
  have := (hexact candidate hcandidate).mp hpositive
  simp at this

/-- The face-oriented fiber obtained from an accepted global bond atlas. -/
def receiverFiber (S : System d Label) (atlas : PositiveBondAtlas S)
    (producer : TileType d (GluePort Label))
    (outward : Geometry.Direction d) :
    Finset (TileType d (GluePort Label)) :=
  incomingFiber S atlas producer outward.opposite

theorem mem_receiverFiber_iff (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    {producer candidate : TileType d (GluePort Label)}
    (hproducer : producer ∈ S.tileSet)
    (outward : Geometry.Direction d) :
    candidate ∈ receiverFiber S atlas producer outward ↔
      candidate ∈ S.tileSet ∧
        0 < bondStrength S.glue.interactionLaw
          producer candidate outward := by
  rw [receiverFiber,
    mem_incomingFiber_iff S atlas hcheck hproducer outward.opposite]
  rw [bondStrength_reverse S.glue.interactionLaw producer candidate outward]

theorem exactReceivers_of_receiverFiber_eq (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    {producer : TileType d (GluePort Label)}
    (hproducer : producer ∈ S.tileSet)
    (outward : Geometry.Direction d)
    (allowed : Finset (TileType d (GluePort Label)))
    (hfiber : receiverFiber S atlas producer outward = allowed) :
    ExactReceivers S producer outward allowed := by
  intro candidate hcandidate
  rw [← hfiber, mem_receiverFiber_iff S atlas hcheck hproducer outward]
  simp [hcandidate]

/-- Positive bonds between actual system tiles cannot be omitted from an
accepted atlas. -/
theorem mem_positive_of_bond (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    {candidate neighbor : TileType d (GluePort Label)}
    (hcandidate : candidate ∈ S.tileSet)
    (hneighbor : neighbor ∈ S.tileSet)
    {direction : Geometry.Direction d}
    (hbond : 0 < bondStrength S.glue.interactionLaw
      candidate neighbor direction) :
    ((candidate, neighbor), direction) ∈ atlas.positive := by
  exact (mem_positive_iff S atlas hcheck _).2
    ⟨⟨hcandidate, hneighbor⟩, hbond⟩

/-- Conversely every accepted atlas entry is an actual positive physical
bond, never merely a declared seam name. -/
theorem bond_pos_of_mem_positive (S : System d Label)
    (atlas : PositiveBondAtlas S)
    (hcheck : checkPositiveBondAtlas S atlas = true)
    {k : PhysicalBondKey d Label} (hk : k ∈ atlas.positive) :
    0 < bondStrength S.glue.interactionLaw
      k.candidate k.neighbor k.direction :=
  (mem_positive_iff S atlas hcheck k).1 hk |>.2

end Checker
end Tile
