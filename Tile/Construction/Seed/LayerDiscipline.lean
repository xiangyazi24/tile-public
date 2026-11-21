/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.QuarterTurn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order

/-!
# The six-plane discipline of the Section 4 construction

This module is deliberately independent of every historical K6 compiler and
gadget.  It records only the fixed geometric interface used by the replacement
paper-path development:

* competition layer `L0` is exactly `z = 0, 1`;
* information layer `L1` is exactly `z = 2, 3`;
* output layer `L2` is exactly `z = 4, 5`;
* `z = 0, 2, 4` are base/read-output planes and `z = 1, 3, 5` are
  their reach-over mates;
* every used position must satisfy `0 <= z < 6`.

The definitions below do not assert that a later construction respects the
budget.  Each consumer must prove `ConstructionDepth6` for its own occupied
support.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.LayerDiscipline

open Tile.Geometry

/-- The six physical z-planes used by the paper construction. -/
inductive Plane where
  | z0
  | z1
  | z2
  | z3
  | z4
  | z5
  deriving DecidableEq, Repr

/-- Explicit finite enumeration for Lean 4.33's restricted transparency when
the enum deriver builds its carrier through a list-to-multiset coercion. -/
instance : Fintype Plane where
  elems := {.z0, .z1, .z2, .z3, .z4, .z5}
  complete plane := by cases plane <;> simp

/-- The three two-plane semantic layers. -/
inductive Layer where
  | L0
  | L1
  | L2
  deriving DecidableEq, Repr

/-- The three semantic layers, explicitly enumerated for Lean 4.33. -/
instance : Fintype Layer where
  elems := {.L0, .L1, .L2}
  complete layer := by cases layer <;> simp

/-- Integer z-coordinate of a named plane. -/
def planeZ : Plane -> Int
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2
  | .z3 => 3
  | .z4 => 4
  | .z5 => 5

/-- Semantic layer containing a named plane. -/
def planeLayer : Plane -> Layer
  | .z0 | .z1 => .L0
  | .z2 | .z3 => .L1
  | .z4 | .z5 => .L2

/-- The base/read-output plane of each semantic layer. -/
def basePlane : Layer -> Plane
  | .L0 => .z0
  | .L1 => .z2
  | .L2 => .z4

/-- The reach-over plane paired with each semantic layer. -/
def reachOverPlane : Layer -> Plane
  | .L0 => .z1
  | .L1 => .z3
  | .L2 => .z5

theorem plane_card : Fintype.card Plane = 6 := by
  decide

theorem layer_card : Fintype.card Layer = 3 := by
  decide

theorem planeZ_injective : Function.Injective planeZ := by
  intro first second h
  cases first <;> cases second <;> simp [planeZ] at h ⊢

theorem planeZ_depth (plane : Plane) :
    0 <= planeZ plane ∧ planeZ plane < 6 := by
  cases plane <;> norm_num [planeZ]

theorem planeLayer_table :
    planeLayer .z0 = .L0 ∧
      planeLayer .z1 = .L0 ∧
      planeLayer .z2 = .L1 ∧
      planeLayer .z3 = .L1 ∧
      planeLayer .z4 = .L2 ∧
      planeLayer .z5 = .L2 := by
  decide

theorem planeLayer_basePlane (layer : Layer) :
    planeLayer (basePlane layer) = layer := by
  cases layer <;> rfl

theorem planeLayer_reachOverPlane (layer : Layer) :
    planeLayer (reachOverPlane layer) = layer := by
  cases layer <;> rfl

/-- Numeric index of a semantic layer. -/
def layerIndex : Layer -> Int
  | .L0 => 0
  | .L1 => 1
  | .L2 => 2

theorem planeZ_basePlane (layer : Layer) :
    planeZ (basePlane layer) = 2 * layerIndex layer := by
  cases layer <;> rfl

theorem planeZ_reachOverPlane (layer : Layer) :
    planeZ (reachOverPlane layer) = planeZ (basePlane layer) + 1 := by
  cases layer <;> rfl

/-- The hard depth-six budget for one physical cell. -/
def Depth6 (p : Position 3) : Prop :=
  0 <= p 2 ∧ p 2 < 6

/--
Total classifier on the lattice.  Outside `Depth6` it has no paper-semantic
meaning; semantic membership is expressed by `InLayer` below.
-/
def layerOf (p : Position 3) : Layer :=
  if p 2 < 2 then .L0
  else if p 2 < 4 then .L1
  else .L2

/-- Membership in one of the three layers inside the depth-six slab. -/
def InLayer (layer : Layer) (p : Position 3) : Prop :=
  Depth6 p ∧ layerOf p = layer

/-- The three physical base/read-output planes from the paper convention. -/
def InBasePlane (p : Position 3) : Prop :=
  p 2 = 0 ∨ p 2 = 2 ∨ p 2 = 4

/-- The three physical reach-over planes from the paper convention. -/
def InReachOverPlane (p : Position 3) : Prop :=
  p 2 = 1 ∨ p 2 = 3 ∨ p 2 = 5

theorem layerOf_total (p : Position 3) :
    ∃ layer : Layer, layerOf p = layer := by
  exact ⟨layerOf p, rfl⟩

theorem depth6_iff_six_planes (p : Position 3) :
    Depth6 p ↔
      p 2 = 0 ∨ p 2 = 1 ∨ p 2 = 2 ∨ p 2 = 3 ∨ p 2 = 4 ∨ p 2 = 5 := by
  unfold Depth6
  omega

theorem layerOf_L0_iff (p : Position 3) (hdepth : Depth6 p) :
    layerOf p = .L0 ↔ p 2 = 0 ∨ p 2 = 1 := by
  rcases hdepth with ⟨hlo, hhi⟩
  unfold layerOf
  by_cases h0 : p 2 < 2
  · rw [if_pos h0]
    simp <;> omega
  · rw [if_neg h0]
    by_cases h1 : p 2 < 4
    · rw [if_pos h1]
      simp <;> omega
    · rw [if_neg h1]
      simp <;> omega

theorem layerOf_L1_iff (p : Position 3) (hdepth : Depth6 p) :
    layerOf p = .L1 ↔ p 2 = 2 ∨ p 2 = 3 := by
  rcases hdepth with ⟨hlo, hhi⟩
  unfold layerOf
  by_cases h0 : p 2 < 2
  · rw [if_pos h0]
    simp <;> omega
  · rw [if_neg h0]
    by_cases h1 : p 2 < 4
    · rw [if_pos h1]
      simp <;> omega
    · rw [if_neg h1]
      simp <;> omega

theorem layerOf_L2_iff (p : Position 3) (hdepth : Depth6 p) :
    layerOf p = .L2 ↔ p 2 = 4 ∨ p 2 = 5 := by
  rcases hdepth with ⟨hlo, hhi⟩
  unfold layerOf
  by_cases h0 : p 2 < 2
  · rw [if_pos h0]
    simp <;> omega
  · rw [if_neg h0]
    by_cases h1 : p 2 < 4
    · rw [if_pos h1]
      simp <;> omega
    · rw [if_neg h1]
      simp <;> omega

theorem depth_no_gap (p : Position 3) (hdepth : Depth6 p) :
    ∃ layer : Layer, InLayer layer p := by
  exact ⟨layerOf p, hdepth, rfl⟩

theorem depth_no_overlap {p : Position 3} {first second : Layer}
    (hfirst : InLayer first p) (hsecond : InLayer second p) :
    first = second := by
  exact hfirst.2.symm.trans hsecond.2

theorem depth_exactly_one_layer (p : Position 3) (hdepth : Depth6 p) :
    ∃! layer : Layer, InLayer layer p := by
  refine ⟨layerOf p, ⟨hdepth, rfl⟩, ?_⟩
  intro layer hlayer
  exact hlayer.2.symm

theorem depth6_base_or_reachOver (p : Position 3) (hdepth : Depth6 p) :
    InBasePlane p ∨ InReachOverPlane p := by
  rw [depth6_iff_six_planes] at hdepth
  rcases hdepth with h | h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem base_reachOver_disjoint (p : Position 3) :
    ¬(InBasePlane p ∧ InReachOverPlane p) := by
  intro h
  rcases h.1 with hbase | hbase | hbase <;>
    rcases h.2 with hover | hover | hover <;> omega

/-- A concrete cell witnessing that the partition theorem is inhabited. -/
def partitionWitness : Position 3 := ![11, -7, 4]

theorem depth_partition_witness :
    ∃! layer : Layer, InLayer layer partitionWitness := by
  apply depth_exactly_one_layer
  norm_num [Depth6, partitionWitness, Matrix.cons_val_two]

/-- Bottom-plane origin, used as the nonempty slab witness. -/
def origin3 : Position 3 := ![0, 0, 0]

theorem origin3_in_L0 : InLayer .L0 origin3 := by
  norm_num [InLayer, Depth6, layerOf, origin3, Matrix.cons_val_two]

/-- Concrete physical witness on each of the six named planes. -/
def planeWitness (plane : Plane) : Position 3 := ![0, 0, planeZ plane]

@[simp]
theorem planeWitness_z (plane : Plane) : planeWitness plane 2 = planeZ plane := by
  cases plane <;> rfl

theorem planeWitness_depth (plane : Plane) : Depth6 (planeWitness plane) := by
  simpa [Depth6] using planeZ_depth plane

theorem planeWitness_in_layer (plane : Plane) :
    InLayer (planeLayer plane) (planeWitness plane) := by
  cases plane <;>
    norm_num [InLayer, Depth6, layerOf, planeLayer, planeWitness, planeZ,
      Matrix.cons_val_two]

/-- Every occupied cell of `used` lies in the six-plane slab. -/
def ConstructionDepth6 (used : Set (Position 3)) : Prop :=
  ∀ ⦃p : Position 3⦄, p ∈ used -> Depth6 p

/-- The literal six-plane slab. -/
def SixPlaneSlab : Set (Position 3) :=
  {p | Depth6 p}

theorem sixPlaneSlab_depth : ConstructionDepth6 SixPlaneSlab := by
  intro p hp
  exact hp

theorem sixPlaneSlab_nonempty : origin3 ∈ SixPlaneSlab := by
  exact origin3_in_L0.1

theorem constructionDepth6_mono {used larger : Set (Position 3)}
    (hsubset : used ⊆ larger) (hlarger : ConstructionDepth6 larger) :
    ConstructionDepth6 used := by
  intro p hp
  exact hlarger (hsubset hp)

theorem constructionDepth6_union {first second : Set (Position 3)}
    (hfirst : ConstructionDepth6 first) (hsecond : ConstructionDepth6 second) :
    ConstructionDepth6 (first ∪ second) := by
  intro p hp
  rcases hp with hp | hp
  · exact hfirst hp
  · exact hsecond hp

@[simp]
theorem rotatePosition_z (turn : QuarterTurn) (p : Position 3) :
    QuarterTurn.rotatePosition turn p 2 = p 2 := by
  cases turn <;> rfl

theorem depth6_rotate_iff (turn : QuarterTurn) (p : Position 3) :
    Depth6 (QuarterTurn.rotatePosition turn p) ↔ Depth6 p := by
  simp [Depth6]

theorem inLayer_rotate_iff (turn : QuarterTurn) (layer : Layer)
    (p : Position 3) :
    InLayer layer (QuarterTurn.rotatePosition turn p) ↔ InLayer layer p := by
  simp [InLayer, Depth6, layerOf]

/-- Horizontal rotation of a support preserves the construction depth budget. -/
theorem constructionDepth6_rotate (turn : QuarterTurn)
    {used : Set (Position 3)} (hused : ConstructionDepth6 used) :
    ConstructionDepth6 (QuarterTurn.rotatePosition turn '' used) := by
  intro p hp
  rcases hp with ⟨source, hsource, rfl⟩
  exact (depth6_rotate_iff turn source).2 (hused hsource)

#print axioms depth6_iff_six_planes
#print axioms depth_exactly_one_layer
#print axioms depth_partition_witness
#print axioms sixPlaneSlab_depth
#print axioms sixPlaneSlab_nonempty
#print axioms planeWitness_in_layer
#print axioms constructionDepth6_union
#print axioms inLayer_rotate_iff
#print axioms constructionDepth6_rotate

end Tile.Construction.Seed.LayerDiscipline
