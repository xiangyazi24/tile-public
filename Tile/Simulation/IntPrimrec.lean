/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Ring

/-!
# Primitive recursive integer arithmetic

Mathlib's `Primcodable ℤ` instance comes from `Denumerable ℤ`, i.e. from
`Equiv.intEquivNat` (`Int.ofNat n ↦ 2n`, `Int.negSucc n ↦ 2n + 1`), but Mathlib
states no primitive recursion facts about integer arithmetic.  Seed coordinates
of a runtime program are integer lists, so a compiler that computes them needs
these facts.

Everything reduces to two maps across the encoding:

* `Int.toNat` and `fun z => (-z).toNat` read the code of `z`
  (`toNat_primrec`, `negToNat_primrec`);
* `fun (a, b) => (a : ℤ) - b` writes a code (`ofPair_primrec`);

and `z = z.toNat - (-z).toNat` (`Int.toNat_sub_toNat_neg`).  Negation, addition,
subtraction, multiplication, the cast from `ℕ` and the sign test follow.
-/

namespace Tile
namespace Simulation
namespace IntPrimrec

theorem intEquivNat_ofNat (n : ℕ) : Equiv.intEquivNat (Int.ofNat n) = 2 * n := by
  show Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n
  simp

theorem intEquivNat_negSucc (n : ℕ) : Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1 := by
  show Equiv.natSumNatEquivNat (Sum.inr n) = 2 * n + 1
  simp

/-- The code of an integer, as used by the `Primcodable ℤ` instance. -/
theorem encode_eq (z : ℤ) :
    @Encodable.encode ℤ (Primcodable.toEncodable) z = Equiv.intEquivNat z := rfl

/-- `Int.toNat` read off the code. -/
theorem toNat_primrec : Primrec Int.toNat := by
  have hG : Primrec (fun m : ℕ => bif m % 2 == 0 then m / 2 else 0) :=
    Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)
  refine (hG.comp Primrec.encode).of_eq fun z => ?_
  rw [encode_eq]
  cases z with
  | ofNat n =>
      rw [intEquivNat_ofNat]
      have h1 : 2 * n % 2 = 0 := by omega
      have h2 : 2 * n / 2 = n := by omega
      simp [h1, h2]
  | negSucc n =>
      rw [intEquivNat_negSucc]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      simp [h1]

/-- `fun z => (-z).toNat` read off the code. -/
theorem negToNat_primrec : Primrec (fun z : ℤ => (-z).toNat) := by
  have hG : Primrec (fun m : ℕ => bif m % 2 == 0 then 0 else m / 2 + 1) :=
    Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  refine (hG.comp Primrec.encode).of_eq fun z => ?_
  rw [encode_eq]
  cases z with
  | ofNat n =>
      rw [intEquivNat_ofNat]
      have h1 : 2 * n % 2 = 0 := by omega
      simp only [h1, beq_self_eq_true, cond_true]
      rw [Int.ofNat_eq_natCast]
      exact (Int.toNat_eq_zero.mpr (by omega)).symm
  | negSucc n =>
      rw [intEquivNat_negSucc]
      have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      rw [Int.neg_negSucc]
      simp [h1, h2]

/-- The difference of two naturals, written as a code. -/
theorem ofPair_primrec : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  have hF : Primrec₂ (fun a b : ℕ => if b ≤ a then 2 * (a - b) else 2 * (b - a - 1) + 1) := by
    have h1 : Primrec (fun p : ℕ × ℕ => 2 * (p.1 - p.2)) :=
      Primrec.nat_mul.comp (Primrec.const 2) Primrec.nat_sub
    have h2 : Primrec (fun p : ℕ × ℕ => 2 * (p.2 - p.1 - 1) + 1) :=
      Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
    exact Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst) h1 h2
  refine ((Primrec.ofNat ℤ).comp hF).of_eq fun p => ?_
  obtain ⟨a, b⟩ := p
  apply Encodable.encode_injective
  rw [Denumerable.encode_ofNat, encode_eq]
  dsimp only
  by_cases hab : b ≤ a
  · have hz : (a : ℤ) - b = Int.ofNat (a - b) := by
      rw [Int.ofNat_eq_natCast]; push_cast [hab]; ring
    rw [hz, intEquivNat_ofNat]
    simp [hab]
  · have hz : (a : ℤ) - b = Int.negSucc (b - a - 1) := by
      rw [Int.negSucc_eq]; push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]; ring
    rw [hz, intEquivNat_negSucc]
    simp [hab]

theorem natCast_primrec : Primrec (fun n : ℕ => (n : ℤ)) :=
  (ofPair_primrec.comp Primrec.id (Primrec.const 0)).of_eq fun n => by simp

private theorem int_split (z : ℤ) : z = (z.toNat : ℤ) - ((-z).toNat : ℤ) :=
  (Int.toNat_sub_toNat_neg z).symm

theorem neg_primrec : Primrec (fun z : ℤ => -z) :=
  (ofPair_primrec.comp negToNat_primrec toNat_primrec).of_eq fun z => by
    conv_rhs => rw [int_split z]
    ring

theorem add_primrec : Primrec₂ (fun z w : ℤ => z + w) := by
  refine (ofPair_primrec.comp
    (Primrec.nat_add.comp (toNat_primrec.comp Primrec.fst) (toNat_primrec.comp Primrec.snd))
    (Primrec.nat_add.comp (negToNat_primrec.comp Primrec.fst)
      (negToNat_primrec.comp Primrec.snd))).of_eq fun p => ?_
  obtain ⟨z, w⟩ := p
  dsimp only
  push_cast
  conv_rhs => rw [int_split z, int_split w]
  ring

theorem sub_primrec : Primrec₂ (fun z w : ℤ => z - w) :=
  (add_primrec.comp Primrec.fst (neg_primrec.comp Primrec.snd)).of_eq fun p => by
    simp [sub_eq_add_neg]

theorem mul_primrec : Primrec₂ (fun z w : ℤ => z * w) := by
  have ha := toNat_primrec.comp (Primrec.fst : Primrec (Prod.fst : ℤ × ℤ → ℤ))
  have hb := negToNat_primrec.comp (Primrec.fst : Primrec (Prod.fst : ℤ × ℤ → ℤ))
  have hc := toNat_primrec.comp (Primrec.snd : Primrec (Prod.snd : ℤ × ℤ → ℤ))
  have hd := negToNat_primrec.comp (Primrec.snd : Primrec (Prod.snd : ℤ × ℤ → ℤ))
  refine (ofPair_primrec.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc))).of_eq
    fun p => ?_
  obtain ⟨z, w⟩ := p
  dsimp only
  push_cast
  conv_rhs => rw [int_split z, int_split w]
  ring

/-- The sign test `0 ≤ z`. -/
theorem nonneg_primrec : Primrec (fun z : ℤ => decide (0 ≤ z)) :=
  (Primrec.beq.comp negToNat_primrec (Primrec.const 0)).of_eq fun z => by
    by_cases hz : 0 ≤ z
    · have : (-z).toNat = 0 := by omega
      simp [this, hz]
    · have : (-z).toNat ≠ 0 := by omega
      simp [this, hz]

#print axioms toNat_primrec
#print axioms negToNat_primrec
#print axioms ofPair_primrec
#print axioms natCast_primrec
#print axioms neg_primrec
#print axioms add_primrec
#print axioms sub_primrec
#print axioms mul_primrec
#print axioms nonneg_primrec

end IntPrimrec
end Simulation
end Tile
