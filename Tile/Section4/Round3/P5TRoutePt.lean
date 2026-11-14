/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralNativeReturn
public import Tile.Section4.Round3.Q6StructuralProbeNativeReturn

@[expose] public section


/-!
# Unit steps of source polylines (P5T, step 4, geometry)

The serial tiles of the source constructors put their input and output labels on the faces
`toward here prev` and `toward here next`.  For consecutive points of a source polyline (one
unit step apart) this module proves, symbolically:

* `toward_nbr`: the face `toward a b` leads from the cell of `a` to the cell of `b`;
* `toward_swap`: `toward b a` is the opposite face;
* `toward_ne_swap`: the two differ (no tile has its input and output on one face);
* `nbr_translate`: neighbours commute with translations.

`UnitStep` is decidable, so the unit-step chain of a concrete source polyline is a small
closed check (`List.Chain' UnitStep`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TRoutePt

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)

/-- The cell of a source point. -/
def cp (a : Pt) : Position 3 := pos a.1 a.2.1 a.2.2

/-- Two source points one unit step apart. -/
def UnitStep (a b : Pt) : Prop :=
  b = (a.1 + 1, a.2.1, a.2.2) ∨ b = (a.1 - 1, a.2.1, a.2.2) ∨
  b = (a.1, a.2.1 + 1, a.2.2) ∨ b = (a.1, a.2.1 - 1, a.2.2) ∨
  b = (a.1, a.2.1, a.2.2 + 1) ∨ b = (a.1, a.2.1, a.2.2 - 1)

instance (a b : Pt) : Decidable (UnitStep a b) := by
  unfold UnitStep
  infer_instance

/-- The PROBE and Q6SER `toward` are the same function. -/
theorem probe_toward_eq (a b : Pt) :
    Q6StructuralProbeNativeReturn.toward a b = toward a b := rfl

theorem toward_px (x y z : ℤ) : toward (x, y, z) (x + 1, y, z) = xp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
theorem toward_mx (x y z : ℤ) : toward (x, y, z) (x - 1, y, z) = xm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
theorem toward_py (x y z : ℤ) : toward (x, y, z) (x, y + 1, z) = yp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
theorem toward_my (x y z : ℤ) : toward (x, y, z) (x, y - 1, z) = ym := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
theorem toward_pz (x y z : ℤ) : toward (x, y, z) (x, y, z + 1) = zp := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
theorem toward_mz (x y z : ℤ) : toward (x, y, z) (x, y, z - 1) = zm := by
  unfold toward; dsimp only; split_ifs <;> first | rfl | (exfalso; omega)

theorem nbr_xp (x y z : ℤ) : nbr (pos x y z) xp = pos (x + 1) y z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, xp, pos, AxisSign.coefficient] <;> ring
theorem nbr_xm (x y z : ℤ) : nbr (pos x y z) xm = pos (x - 1) y z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient] <;> ring
theorem nbr_yp (x y z : ℤ) : nbr (pos x y z) yp = pos x (y + 1) z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, yp, pos, AxisSign.coefficient] <;> ring
theorem nbr_ym (x y z : ℤ) : nbr (pos x y z) ym = pos x (y - 1) z := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, ym, pos, AxisSign.coefficient] <;> ring
theorem nbr_zp (x y z : ℤ) : nbr (pos x y z) zp = pos x y (z + 1) := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient] <;> ring
theorem nbr_zm (x y z : ℤ) : nbr (pos x y z) zm = pos x y (z - 1) := by
  funext i; fin_cases i <;> simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient] <;> ring

/-- **The face toward the next point leads to the next cell.** -/
theorem toward_nbr (a b : Pt) (h : UnitStep a b) : nbr (cp a) (toward a b) = cp b := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]; exact nbr_xp x y z
  · rw [toward_mx]; exact nbr_xm x y z
  · rw [toward_py]; exact nbr_yp x y z
  · rw [toward_my]; exact nbr_ym x y z
  · rw [toward_pz]; exact nbr_zp x y z
  · rw [toward_mz]; exact nbr_zm x y z

/-- **Back along a unit step is the opposite face.** -/
theorem toward_swap (a b : Pt) (h : UnitStep a b) : toward b a = (toward a b).opposite := by
  obtain ⟨x, y, z⟩ := a
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [toward_px]
    have := toward_mx (x + 1) y z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mx]
    have := toward_px (x - 1) y z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_py]
    have := toward_my x (y + 1) z
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_my]
    have := toward_py x (y - 1) z
    simp only [sub_add_cancel] at this
    rw [this]; rfl
  · rw [toward_pz]
    have := toward_mz x y (z + 1)
    simp only [add_sub_cancel_right] at this
    rw [this]; rfl
  · rw [toward_mz]
    have := toward_pz x y (z - 1)
    simp only [sub_add_cancel] at this
    rw [this]; rfl

/-- The input and output faces of a unit step differ. -/
theorem toward_ne_swap (a b : Pt) (h : UnitStep a b) : toward a b ≠ toward b a := by
  rw [toward_swap a b h]
  intro he
  have := congrArg Direction.sign he
  cases hs : (toward a b).sign <;> simp [Direction.opposite, hs, AxisSign.opposite] at this

/-- Neighbours commute with translations. -/
theorem nbr_translate (v q : Position 3) (e : Direction 3) :
    nbr (Position.translate v q) e = Position.translate v (nbr q e) := by
  simp only [nbr, Position.translate]
  funext i
  simp only [Pi.add_apply]
  ring

end Tile.Section4.Round3.P5TRoutePt

#print axioms Tile.Section4.Round3.P5TRoutePt.toward_nbr
#print axioms Tile.Section4.Round3.P5TRoutePt.toward_swap
#print axioms Tile.Section4.Round3.P5TRoutePt.toward_ne_swap
