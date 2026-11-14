/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.TranslateChord

/-!
# A frame for a nonzero translation vector

The frame sends the given vector to `(1, 0)`. It is an actual homeomorphism
of the same real plane, so compactness and connectedness transport without
changing the class of sets in Hopf's theorem.
-/

namespace Tile.Geometry.RealPlane.Hopf

open Set

/-- The squared Euclidean length, used only as an algebraic denominator. -/
def frameDenom (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

theorem frameDenom_pos {v : Plane} (hv : v ≠ 0) : 0 < frameDenom v := by
  have hcoord : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (Prod.ext h.1 h.2)
  dsimp only [frameDenom]
  rcases hcoord with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.1]

/-- Coordinate normalization along `v`, with its explicit continuous inverse. -/
noncomputable def directionFrame (v : Plane) (hv : v ≠ 0) : Plane ≃ₜ Plane where
  toFun p := ((v.1 * p.1 + v.2 * p.2) / frameDenom v,
    (v.1 * p.2 - v.2 * p.1) / frameDenom v)
  invFun p := (v.1 * p.1 - v.2 * p.2, v.2 * p.1 + v.1 * p.2)
  left_inv p := by
    have hd : frameDenom v ≠ 0 := ne_of_gt (frameDenom_pos hv)
    dsimp only [frameDenom] at hd
    apply Prod.ext <;> dsimp [frameDenom] <;> field_simp [hd] <;> ring
  right_inv p := by
    have hd : frameDenom v ≠ 0 := ne_of_gt (frameDenom_pos hv)
    dsimp only [frameDenom] at hd
    apply Prod.ext <;> dsimp [frameDenom] <;> field_simp [hd] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem directionFrame_apply (v : Plane) (hv : v ≠ 0) (p : Plane) :
    directionFrame v hv p =
      ((v.1 * p.1 + v.2 * p.2) / frameDenom v,
        (v.1 * p.2 - v.2 * p.1) / frameDenom v) := rfl

theorem directionFrame_add (v : Plane) (hv : v ≠ 0) (p q : Plane) :
    directionFrame v hv (p + q) = directionFrame v hv p + directionFrame v hv q := by
  apply Prod.ext <;> simp only [directionFrame_apply, Prod.fst_add, Prod.snd_add]
    <;> ring

theorem directionFrame_smul (v : Plane) (hv : v ≠ 0) (a : ℝ) (p : Plane) :
    directionFrame v hv (a • p) = a • directionFrame v hv p := by
  apply Prod.ext <;> dsimp [directionFrame] <;> ring

@[simp] theorem directionFrame_self (v : Plane) (hv : v ≠ 0) :
    directionFrame v hv v = (1, 0) := by
  have hd : frameDenom v ≠ 0 := ne_of_gt (frameDenom_pos hv)
  apply Prod.ext
  · change (v.1 * v.1 + v.2 * v.2) / frameDenom v = 1
    simpa only [frameDenom, pow_two] using div_self hd
  · change (v.1 * v.2 - v.2 * v.1) / frameDenom v = 0
    ring

/-- Applying the frame to a translate is literally horizontal translation. -/
theorem directionFrame_image_translate (v : Plane) (hv : v ≠ 0) (a : ℝ)
    (S : Set Plane) :
    directionFrame v hv '' translate (a • v) S =
      translate (a, 0) (directionFrame v hv '' S) := by
  have hmap (p : Plane) : directionFrame v hv (p + a • v) =
      directionFrame v hv p + (a, 0) := by
    rw [directionFrame_add, directionFrame_smul, directionFrame_self]
    simp
  ext p
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨directionFrame v hv r, ⟨r, hr, rfl⟩, (hmap r).symm⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r + a • v, ⟨r, hr, rfl⟩, hmap r⟩

end Tile.Geometry.RealPlane.Hopf
