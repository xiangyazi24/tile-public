/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7D2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part E1: block arithmetic
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

namespace Sec7

theorem ediv_eq_iff_bounds {z c j : ℤ} (hc : 0 < c) : z / c = j ↔ j * c ≤ z ∧ z < (j + 1) * c := by
  constructor
  · intro h
    have h1 := Int.mul_ediv_add_emod z c
    have h2 := Int.emod_nonneg z hc.ne'
    have h3 := Int.emod_lt_of_pos z hc
    subst h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have : z / c < j + 1 := (Int.ediv_lt_iff_lt_mul hc).mpr h2
      omega
    · exact (Int.le_ediv_iff_mul_le hc).mpr h1

/-- The positional arithmetic of the final slab, for both parities of `t`.
`pH0 - w0` is the old column of the answer tile, in the final window. -/
theorem arith_cols {B t N : ℕ} (hB : 1 ≤ B) (ht : 2 ≤ t) (hN : N + 1 = t / 2) {w0 pH0 : ℤ}
    (hw : (t % 2 = 0 ∧ w0 = B) ∨ (t % 2 = 1 ∧ w0 = 0))
    (hlo : ((B * (t - 1) : ℕ) : ℤ) + 1 ≤ pH0 - w0) (hhi : pH0 - w0 < ((t * B : ℕ) : ℤ)) :
    ((N : ℤ) + 1) * (2 * B) ≤ pH0 + 1 ∧ pH0 + 1 < ((N : ℤ) + 1 + 1) * (2 * B) ∧
    (∀ c0 : ℤ, 0 ≤ c0 - w0 → c0 - w0 < ((t * B : ℕ) : ℤ) → 0 ≤ c0 ∧ c0 < ((N : ℤ) + 1 + 1) * (2 * B)) ∧
    (∀ s0 : ℤ, 0 ≤ s0 → s0 < B → 0 ≤ w0 + s0 ∧ w0 + s0 < 2 * B) := by
  have hBt : B * (t - 1) + B = t * B := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hBt' : ((B * (t - 1) : ℕ) : ℤ) + B = ((t * B : ℕ) : ℤ) := by
    rw [← Nat.cast_add, hBt]
  obtain ⟨k, hk⟩ := Nat.even_or_odd' t
  have hNk : (N : ℤ) + 1 = k := by omega
  rw [hNk]
  rcases hk with hk | hk
  · have hw' : w0 = B := by omega
    have hP : ((t * B : ℕ) : ℤ) = 2 * (k * B) := by rw [hk]; push_cast; ring
    refine ⟨by nlinarith, by nlinarith, fun c0 h1 h2 => ?_, fun s0 h1 h2 => ?_⟩
    · constructor <;> nlinarith
    · constructor <;> omega
  · have hw' : w0 = 0 := by omega
    have hP : ((t * B : ℕ) : ℤ) = 2 * (k * B) + B := by rw [hk]; push_cast; ring
    refine ⟨by nlinarith, by nlinarith, fun c0 h1 h2 => ?_, fun s0 h1 h2 => ?_⟩
    · constructor <;> nlinarith
    · constructor <;> omega

end Sec7

end MW17
