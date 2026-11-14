/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Setup

/-!
# Clearance arithmetic for the printed MW17 threshold

the source analysis sections 1 and 5.3 factor the old and shorter clearance margins over
integers. The shorter selection keeps the existing line and InWindow. These
lemmas change no geometric definitions or existing theorem statements.
-/

namespace MW17.TenBound

/-- The existing threshold supplies the old geometric clearance at every
positive scale, including inventories of size zero or one. -/
theorem old_clearance_of_twenty (K m N : ℕ)
    (hm : 1 ≤ m) (hN : 20 * (K + 1) ≤ N) :
    2 * K * (3 * m + 1) + 2 * m + 3 < N * m := by
  have hNm : 20 * (K + 1) * m ≤ N * m := Nat.mul_le_mul_right m hN
  have hKm : K ≤ K * m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hm
  nlinarith

/-- Away from the one-type and unit-scale cases, the printed threshold also
supplies the original window clearance. -/
theorem old_clearance_of_ten (K m N : ℕ)
    (hK : 2 ≤ K) (hm : 2 ≤ m) (hN : 10 * K ≤ N) :
    2 * K * (3 * m + 1) + 2 * m + 3 < N * m := by
  have hKz : (2 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  have hmz : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hNz : (10 : ℤ) * (K : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hNm := mul_le_mul_of_nonneg_right hNz (Int.natCast_nonneg m)
  have hprod : 0 ≤ ((K : ℤ) - 2) * ((m : ℤ) - 2) :=
    mul_nonneg (sub_nonneg.mpr hKz) (sub_nonneg.mpr hmz)
  have hclear :
      (2 : ℤ) * (K : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ) + 3 <
        (N : ℤ) * (m : ℤ) := by
    nlinarith
  exact_mod_cast hclear

/-- Sampling exactly 3*K*m+1 columns needs only the shorter clearance; the
printed bound supplies it for every positive scale once K is at least two. -/
theorem short_window_clearance_of_ten (K m N : ℕ)
    (hK : 2 ≤ K) (hm : 1 ≤ m) (hN : 10 * K ≤ N) :
    K * (6 * m + 1) + 2 * m + 3 < N * m := by
  have hKz : (2 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  have hmz : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hNz : (10 : ℤ) * (K : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hNm := mul_le_mul_of_nonneg_right hNz (Int.natCast_nonneg m)
  have hprod : 0 ≤ ((K : ℤ) - 2) * ((m : ℤ) - 1) :=
    mul_nonneg (sub_nonneg.mpr hKz) (sub_nonneg.mpr hmz)
  have hclear :
      (K : ℤ) * (6 * (m : ℤ) + 1) + 2 * (m : ℤ) + 3 <
        (N : ℤ) * (m : ℤ) := by
    nlinarith
  exact_mod_cast hclear

end MW17.TenBound
