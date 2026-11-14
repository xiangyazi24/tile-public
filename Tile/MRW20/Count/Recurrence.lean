/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# MRW20 counting: the bounded span-class recurrence

MRW20 PLAN v10 §5.11.1 row **B12** (module A4 `MRW20/Count/Recurrence`), frozen text
P6-1 row M3 (`plans/mrw20/rounds/r06-pro-P6-1.md`), signed by P (P10-1:117) and D
(r10-dot:132): the numerical component of node 45f.

For `t ≥ 1`, `C = 4s + 6` and `A : ℕ → ℕ`, if `A 0 + 2 ≤ 4tC` and the recurrence
`A (c+1) ≤ (1 + 4t²) A c + 4t² C + 1` holds for every `c < N`, then
`A c + 2 ≤ (4t)^(2c+1) C` for every `c ≤ N`.

Paper proof (P6-1 §5.1, own check P10-1 §6.3): put `U c = A c + 2`.  Since `8t² ≥ 1`
the recurrence gives `U (c+1) ≤ (1 + 4t²) U c + 4t² C`.  With `B = (4t)^(2c+1) ≥ 1`,
`U c ≤ BC` gives `U (c+1) ≤ (1 + 8t²) BC ≤ 16t² BC = (4t)^(2(c+1)+1) C`.  The
induction uses the recurrence only below `N`, so `N = 0` is included.  Only natural
arithmetic is used; no span, cut or shield is constructed here.
-/

namespace Tile
namespace MRW20

/-- **B12** (bounded recurrence).  The recurrence is assumed only for `c < N`; the
bound is concluded for every `c ≤ N`.  `C` is the paper's `4s + 6`. -/
theorem spanClass_recurrence_bound (t s N : ℕ) (ht : 1 ≤ t) (A : ℕ → ℕ)
    (h0 : A 0 + 2 ≤ 4 * t * (4 * s + 6))
    (hrec : ∀ c < N, A (c + 1) ≤ (1 + 4 * t ^ 2) * A c + 4 * t ^ 2 * (4 * s + 6) + 1) :
    ∀ c ≤ N, A c + 2 ≤ (4 * t) ^ (2 * c + 1) * (4 * s + 6) := by
  intro c
  induction c with
  | zero => intro _; simpa using h0
  | succ c ih =>
    intro hc
    have hU := ih (Nat.le_of_succ_le hc)
    have hr := hrec c (Nat.lt_of_succ_le hc)
    set B := (4 * t) ^ (2 * c + 1) with hB
    set C := 4 * s + 6 with hC
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hpow : (4 * t) ^ (2 * (c + 1) + 1) = 16 * t ^ 2 * B := by
      rw [hB, show 2 * (c + 1) + 1 = (2 * c + 1) + 2 by ring, pow_add]; ring
    rw [hpow]
    -- U (c+1) ≤ (1 + 4t²) U c + 4t² C ≤ (1 + 4t²) BC + 4t² BC ≤ 16 t² BC
    have hstep : A (c + 1) + 2 ≤ (1 + 4 * t ^ 2) * (A c + 2) + 4 * t ^ 2 * C := by
      nlinarith
    have hmul : (1 + 4 * t ^ 2) * (A c + 2) ≤ (1 + 4 * t ^ 2) * (B * C) :=
      Nat.mul_le_mul_left _ hU
    have hCB : 4 * t ^ 2 * C ≤ 4 * t ^ 2 * (B * C) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left C (by omega))
    have hfin : (1 + 4 * t ^ 2) * (B * C) + 4 * t ^ 2 * (B * C) ≤ 16 * t ^ 2 * B * C := by
      have : 1 + 4 * t ^ 2 + 4 * t ^ 2 ≤ 16 * t ^ 2 := by omega
      calc (1 + 4 * t ^ 2) * (B * C) + 4 * t ^ 2 * (B * C)
          = (1 + 4 * t ^ 2 + 4 * t ^ 2) * (B * C) := by ring
        _ ≤ 16 * t ^ 2 * (B * C) := Nat.mul_le_mul_right _ this
        _ = 16 * t ^ 2 * B * C := by ring
    omega

/-- Non-vacuity: `A ≡ 0`, `t = 1`, `s = 0` satisfies every premise for each `N`, and
the conclusion is the concrete bound at `c = N = 3`. -/
example : (0 : ℕ) + 2 ≤ (4 * 1) ^ (2 * 3 + 1) * (4 * 0 + 6) :=
  spanClass_recurrence_bound 1 0 3 le_rfl (fun _ => 0) (by norm_num)
    (fun _ _ => by norm_num) 3 le_rfl

/-- Non-vacuity with equality in both premises: for `t = 1`, `s = 0` (`C = 6`) the
sequence `A 0 = 22`, `A (c+1) = 5 A c + 25` has `A 0 + 2 = 4·1·6` and
`A (c+1) = (1 + 4) A c + 4·6 + 1`. -/
def extremal : ℕ → ℕ
  | 0 => 22
  | c + 1 => 5 * extremal c + 25

example : extremal 4 + 2 ≤ (4 * 1) ^ (2 * 4 + 1) * (4 * 0 + 6) :=
  spanClass_recurrence_bound 1 0 4 le_rfl extremal (by decide)
    (fun c _ => by simp [extremal]) 4 le_rfl

end MRW20
end Tile
