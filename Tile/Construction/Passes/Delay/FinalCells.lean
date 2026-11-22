/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.PassCells
public import Tile.Construction.Passes.Delay.DepositRepairGeometry
public import Tile.Construction.Passes.Delay.PrefixGeometry

@[expose] public section


/-!
# The deposit cells of the final turned DELAY strip

The repaired deposit path `Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first
final` (offset `v = depositOffset ph`) carries, in the generation frame relative to the last column
origin:

* `read_cell`: the deposited read guard `(44 | 46, v+1, 0)` (the bit store column of the
  excursion, `(bx, Yb, -2) → (bx, Yb, 3)` translated);
* `exit_cell`: the non-final exit guard `(46, v+4, 0)` (the non-final detour's last leg);
* `cap_cell`: the first deposit's cap guard `(45, v-28, 1)` (the first-output key corner);
* `stop_cell`: the final deposit's stop guard `(52, v+4, 4)` (the final wall corner).

Membership is read off the literal corner list (`polyline_cleanCorners` removes the cleanup).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FinalCells

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)
open Tile.Construction.Passes.Delay.DepositRepairGeometry
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset)

/-- A point of the axis segment between two consecutive listed corners is on the polyline. -/
theorem seg_mem (L : List Pt) (k : Nat) (a b : Pt) (ha : L[k]? = some a) (hb : L[k+1]? = some b)
    (q : Pt) (h : q ∈ axisSegment a b) : q ∈ polyline L := by
  obtain ⟨hk0, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hk1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  have e : L = L.take k ++ a :: b :: L.drop (k + 2) := by
    conv_lhs => rw [← List.take_append_drop k L]
    congr 1
    rw [List.drop_eq_getElem_cons hk0, List.drop_eq_getElem_cons hk1, ha', hb']
  rw [e]
  exact Tile.Construction.Passes.Lift.PassCells.polyline_segment_member _ a b _ q h

/-- A `z`-segment contains every height strictly after its start, up to its end. -/
theorem z_mem (x y za zb z : Int) (h : (za < z ∧ z ≤ zb) ∨ (zb ≤ z ∧ z < za)) :
    (x, y, z) ∈ axisSegment (x, y, za) (x, y, zb) := by
  unfold axisSegment
  simp only [sub_self, bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [List.mem_map]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hn : ((zb - za).natAbs : Int) = zb - za := Int.natAbs_of_nonneg (by omega)
    refine ⟨(z - za - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : 0 < zb - za := by omega
    simp only [hp, if_true, Prod.mk.injEq, true_and]
    omega
  · have hn : ((zb - za).natAbs : Int) = za - zb := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      ring
    refine ⟨(za - z - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : ¬ 0 < zb - za := by omega
    simp only [hp, if_false, Prod.mk.injEq, true_and]
    omega

/-- A `y`-segment contains every ordinate strictly after its start, up to its end. -/
theorem y_mem (x ya yb y z : Int) (h : (ya < y ∧ y ≤ yb) ∨ (yb ≤ y ∧ y < ya)) :
    (x, y, z) ∈ axisSegment (x, ya, z) (x, yb, z) := by
  have hne : yb - ya ≠ 0 := by omega
  unfold axisSegment
  simp only [sub_self, bne_self_eq_false, Bool.false_eq_true, if_false, bne_iff_ne, ne_eq, hne,
    not_false_eq_true, if_true]
  rw [List.mem_map]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hn : ((yb - ya).natAbs : Int) = yb - ya := Int.natAbs_of_nonneg (by omega)
    refine ⟨(y - ya - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : 0 < yb - ya := by omega
    simp only [hp, if_true, Prod.mk.injEq, true_and, and_true]
    omega
  · have hn : ((yb - ya).natAbs : Int) = ya - yb := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      ring
    refine ⟨(ya - y - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : ¬ 0 < yb - ya := by omega
    simp only [hp, if_false, Prod.mk.injEq, true_and, and_true]
    omega

theorem points_eq (ph : Nat) (bit first final : Bool) :
    points ph bit first final = polyline (corners (depositOffset ph) bit first final) := by
  unfold points
  exact Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners _

/-- Literal corner lookup. -/
macro "corner_simp" : tactic =>
  `(tactic| (simp [corners, repairedExcursionCorners,
    Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega))

/-- The deposited read guard. -/
theorem read_cell (ph : Nat) (bit first final : Bool) :
    ((44 + (if bit then 0 else 2) : Int), depositOffset ph + 1, (0 : Int)) ∈
      points ph bit first final := by
  rw [points_eq]
  generalize depositOffset ph = v
  cases first
  · exact seg_mem _ 6 (44 + (if bit then 0 else 2), v + 1, -2)
      (44 + (if bit then 0 else 2), v + 1, 3)
      (by cases final <;> cases bit <;> corner_simp) (by cases final <;> cases bit <;> corner_simp)
          _
      (z_mem _ _ (-2) 3 0 (by omega))
  · exact seg_mem _ 14 (44 + (if bit then 0 else 2), v + 1, -2)
      (44 + (if bit then 0 else 2), v + 1, 3)
      (by cases final <;> cases bit <;> corner_simp) (by cases final <;> cases bit <;> corner_simp)
          _
      (z_mem _ _ (-2) 3 0 (by omega))

/-- The non-final exit guard. -/
theorem exit_cell (ph : Nat) (bit first : Bool) :
    ((46 : Int), depositOffset ph + 4, (0 : Int)) ∈ points ph bit first false := by
  rw [points_eq]
  generalize depositOffset ph = v
  cases first
  · exact seg_mem _ 12 (46, v + 4, 1) (46, v + 4, -3)
      (by cases bit <;> corner_simp) (by cases bit <;> corner_simp) _
      (z_mem _ _ 1 (-3) 0 (by omega))
  · exact seg_mem _ 20 (46, v + 4, 1) (46, v + 4, -3)
      (by cases bit <;> corner_simp) (by cases bit <;> corner_simp) _
      (z_mem _ _ 1 (-3) 0 (by omega))

/-- The first deposit's cap guard. -/
theorem cap_cell (ph : Nat) (bit : Bool) :
    ((45 : Int), depositOffset ph - 28, (1 : Int)) ∈ points ph bit true false := by
  rw [points_eq]
  generalize depositOffset ph = v
  exact seg_mem _ 7 (45, v - 29, 1) (45, v - 28, 1)
    (by cases bit <;> corner_simp) (by cases bit <;> corner_simp) _
    (y_mem _ (v - 29) (v - 28) _ _ (by omega))

/-- The final deposit's stop guard. -/
theorem stop_cell (ph : Nat) (bit : Bool) :
    ((52 : Int), depositOffset ph + 4, (4 : Int)) ∈ points ph bit false true := by
  rw [points_eq]
  generalize depositOffset ph = v
  exact seg_mem _ 10 (52, v + 7, 4) (52, v + 4, 4)
    (by cases bit <;> corner_simp) (by cases bit <;> corner_simp) _
    (y_mem _ (v + 7) (v + 4) _ _ (by omega))

#print axioms seg_mem
#print axioms z_mem
#print axioms y_mem
#print axioms points_eq
#print axioms read_cell
#print axioms exit_cell
#print axioms cap_cell
#print axioms stop_cell

end Tile.Construction.Passes.Delay.FinalCells
