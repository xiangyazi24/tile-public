/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.StageGeometry

@[expose] public section


/-! The source excursion is east of x=30. Its two boundary columns contain
only the launch and return edges at y=2; the common reset tail is handled
separately. This invariant feeds actual stage contact exclusions. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StagePrefixBoundary
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Fan.StructuralGuide

abbrev RPt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

private theorem polyline_head (a : RPt) (xs : List RPt) :
    a :: (polyline (a :: xs)).drop 1 = polyline (a :: xs) := by
  cases xs <;> rfl

/-- Removing adjacent duplicate corners preserves the source polyline. -/
private theorem polyline_cleanAfter (a : RPt) (xs : List RPt) :
    polyline (a :: cleanAfter a xs) = polyline (a :: xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    by_cases hab : b = a
    · subst b
      rw [cleanAfter,if_pos rfl,ih]
      simp only [polyline,axisSegment,sub_self,ne_eq,not_true_eq_false,
        Bool.false_eq_true,if_false,Int.natAbs_zero,List.range_zero,List.map_nil,
        List.nil_append]
      exact (polyline_head a rest).symm
    · rw [cleanAfter,if_neg hab]
      simp only [polyline]
      rw [ih]

private theorem polyline_clean (xs : List RPt) :
    polyline (cleanCorners xs) = polyline xs := by
  cases xs with
  | nil => rfl
  | cons a rest => exact polyline_cleanAfter a rest

/-- The low-x part of a serial excursion consists of its two straight
boundary edges, at y=2 and z=0 or z=1. -/
def ExcursionRegion (q : RPt) : Prop :=
  31 ≤ q.1 ∧ (q.1 ≤ 32 → q.2.1 = 2 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1)

private def GoodEdge (a b : RPt) : Prop :=
  ExcursionRegion a ∧ ExcursionRegion b ∧
    ((33 ≤ a.1 ∧ 33 ≤ b.1) ∨ (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2))

private def GoodPath : List RPt → Prop
  | [] => True
  | [a] => ExcursionRegion a
  | a :: b :: rest => GoodEdge a b ∧ GoodPath (b :: rest)

private theorem constant_yz (a b q : RPt) (hy : a.2.1 = b.2.1) (hz : a.2.2 = b.2.2)
    (hq : q ∈ axisSegment a b) : q.2.1 = a.2.1 ∧ q.2.2 = a.2.2 := by
  by_cases hx : b.1-a.1 = 0
  · simp [axisSegment,hx,←hy,←hz] at hq
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),a.2.1,a.2.2)) := by
      simpa [axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl,rfl⟩

private theorem edge_region (a b : RPt) (h : GoodEdge a b) :
    ∀ q ∈ axisSegment a b, ExcursionRegion q := by
  intro q hq
  have hx := axisSegment_x_between a b q hq
  rcases h with ⟨ha,hb,hi | he⟩
  · simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq; omega
  · have hyz := constant_yz a b q he.1 he.2 hq
    simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq
      by_cases hA : a.1 ≤ 32
      · have := ha.2 hA; omega
      · have hB : b.1 ≤ 32 := by omega
        have := hb.2 hB; omega

private theorem polyline_region (xs : List RPt) (h : GoodPath xs) :
    ∀ q ∈ polyline xs, ExcursionRegion q := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      have he : q = a := by simpa [polyline] using hq
      subst q
      exact h
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h.1.1
      · exact edge_region a b h.1 q hs
      · exact ih h.2 q (List.mem_of_mem_drop ht)

/-- The source corners prove this invariant for every offset, including
first/final spellings. No output-phase enumeration is required. -/
theorem excursion_region (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, ExcursionRegion q := by
  unfold excursionPoints
  rw [polyline_clean]
  apply polyline_region
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners,GoodPath,GoodEdge,ExcursionRegion] <;> omega


/-- In columns 31 and 32, serial paths stay on the y=2 launch/return
edges or on the z=5 reset tail. Interior excursion points lie farther east. -/
def BoundaryRegion (q : Position 3) : Prop :=
  31 ≤ q 0 ∧ (q 0 ≤ 32 → 2 ≤ q 1 ∧ q 1 ≤ 8 ∧ 0 ≤ q 2 ∧ q 2 ≤ 5 ∧
    (q 1 = 2 ∨ q 2 = 5))

instance (q : Position 3) : Decidable (BoundaryRegion q) :=
  inferInstanceAs (Decidable (_ ∧ (_ → _ ∧ _ ∧ _ ∧ _ ∧ (_ ∨ _))))

private theorem excursion_boundary (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, BoundaryRegion (pointPosition q) := by
  intro q hq
  have h := excursion_region ph bit first final q hq
  simp only [ExcursionRegion] at h
  change 31 ≤ q.1 ∧ (q.1 ≤ 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8 ∧
    0 ≤ q.2.2 ∧ q.2.2 ≤ 5 ∧ (q.2.1 = 2 ∨ q.2.2 = 5))
  constructor
  · exact h.1
  · intro hx
    have hh := h.2 hx
    omega

private theorem tail_boundary (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1, BoundaryRegion (pointPosition q) := by
  cases fromZ1 <;> decide

/-- The boundary invariant is independent of controller validity: only the
source path constructor is used. -/
theorem serial_boundary (k : DKey) :
    ∀ q ∈ serialPrefixPositions k, BoundaryRegion q := by
  have hp : ∀ r ∈ prefixPoints 31 0 k, BoundaryRegion (pointPosition r) := by
    cases k with
    | dormant => simp [prefixPoints]
    | idle ph => exact tail_boundary false
    | deposit ph bit first final =>
      cases final
      · intro r hr
        simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hr
        rcases hr with he | ht
        · exact excursion_boundary ph bit first false r he
        · exact tail_boundary true r (List.mem_of_mem_drop ht)
      · exact excursion_boundary ph bit first true
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact hp _ (List.getElem_mem i.isLt)

theorem prefix_boundary (k : DKey) : ∀ q ∈ prefixGeom k, BoundaryRegion q := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq
  · rcases List.mem_append.mp hq with hs | hf
    · exact serial_boundary k q hs
    · simp only [List.mem_singleton] at hf
      subst q
      decide
  · simp at hq

theorem gate_boundary (k : DKey) : ∀ q ∈ zGeom k, BoundaryRegion q := by
  intro q hq
  unfold zGeom at hq
  split_ifs at hq
  · exact serial_boundary k q hq
  · simp at hq

#print axioms prefix_boundary
#print axioms gate_boundary

#print axioms excursion_region
end Tile.Construction.Passes.Delay.StagePrefixBoundary
