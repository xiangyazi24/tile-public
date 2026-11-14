/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.DSplice
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Last-contact splices are paths (D-reduction §5.1, LAST-CONTACT lemma, combinatorial core)

Notes `notes/D-reduction.md` §5.1.  Sections 6 Cases 2/3 turn an exit of a path `R` across
an arc `E_{0..b₀}` of a stored path into a splice `Y = E_{0..b} · R_{x+1..}` at the *last*
contact.  This file proves the two combinatorial facts used there:

* `last_contact_exists`: if `R` meets `E_{0..b₀}` at all, there is a contact `ps R x = ps E b`,
  `b ≤ b₀`, such that no later tile of `R` meets `E_{0..b₀}`;
* `splice_isPath`: at such a contact with equal typed tiles, the splice is again a path
  (consecutive tiles interact, positions are injective).
-/

namespace MW17.DLastContact

open Tile Tile.ATAM MW17 MW17.DSplice

variable {Label : Type*}

theorem ps_splice_le (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : j ≤ b) : ps (splice E R b x) j = ps E j := by
  unfold ps
  rw [tl_splice_le E R b x j hb hj]

theorem ps_splice_gt (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : b < j) : ps (splice E R b x) j = ps R (x + (j - b)) := by
  unfold ps
  rw [tl_splice_gt E R b x j hb hj]

/-- A last contact of `R` with the arc `E_{0..b₀}` exists as soon as some contact exists. -/
theorem last_contact_exists (E R : List (PTile Label)) (b₀ y₀ a₀ : ℕ)
    (hy₀ : y₀ < R.length) (ha₀ : a₀ ≤ b₀) (hc : ps R y₀ = ps E a₀) :
    ∃ x b, y₀ ≤ x ∧ x < R.length ∧ b ≤ b₀ ∧ ps R x = ps E b ∧
      ∀ y a, x < y → y < R.length → a ≤ b₀ → ps R y ≠ ps E a := by
  classical
  let Q : ℕ → Prop := fun y => y < R.length ∧ ∃ a, a ≤ b₀ ∧ ps R y = ps E a
  have hQ0 : Q y₀ := ⟨hy₀, a₀, ha₀, hc⟩
  have hle : y₀ ≤ R.length := le_of_lt hy₀
  have hspec : Q (Nat.findGreatest Q R.length) := Nat.findGreatest_spec hle hQ0
  have hge : y₀ ≤ Nat.findGreatest Q R.length := Nat.le_findGreatest hle hQ0
  obtain ⟨hxl, b, hb, hxb⟩ := hspec
  refine ⟨Nat.findGreatest Q R.length, b, hge, hxl, hb, hxb, ?_⟩
  intro y a hxy hy ha hya
  have hyle : y ≤ R.length := le_of_lt hy
  exact Nat.findGreatest_is_greatest hxy hyle ⟨hy, a, ha, hya⟩

/-- A splice at a last typed contact is a path. -/
theorem splice_isPath [DecidableEq Label] (S : System 2 Label) (E R : List (PTile Label)) (b x : ℕ)
    (hE : IsPath S E) (hR : IsPath S R) (hb : b < E.length) (hx : x < R.length)
    (htl : tl E b = tl R x)
    (hlast : ∀ y a, x < y → y < R.length → a ≤ b → ps R y ≠ ps E a) :
    IsPath S (splice E R b x) := by
  have hlen := length_splice E R b x hb
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    rcases Nat.lt_trichotomy i b with h | h | h
    · rw [tl_splice_le E R b x i hb (le_of_lt h), tl_splice_le E R b x (i + 1) hb (by omega)]
      exact hE.1 i (by omega)
    · subst h
      rw [tl_splice_le E R i x i hb le_rfl, tl_splice_gt E R i x (i + 1) hb (by omega), htl,
        show x + (i + 1 - i) = x + 1 by omega]
      exact hR.1 x (by omega)
    · rw [tl_splice_gt E R b x i hb h, tl_splice_gt E R b x (i + 1) hb (by omega),
        show x + (i + 1 - b) = x + (i - b) + 1 by omega]
      exact hR.1 (x + (i - b)) (by omega)
  · intro i j hi hj hij
    rw [hlen] at hi hj
    rcases le_or_gt i b with h1 | h1 <;> rcases le_or_gt j b with h2 | h2
    · rw [ps_splice_le E R b x i hb h1, ps_splice_le E R b x j hb h2] at hij
      exact hE.2 i j (by omega) (by omega) hij
    · rw [ps_splice_le E R b x i hb h1, ps_splice_gt E R b x j hb h2] at hij
      exact absurd hij.symm (hlast (x + (j - b)) i (by omega) (by omega) h1)
    · rw [ps_splice_gt E R b x i hb h1, ps_splice_le E R b x j hb h2] at hij
      exact absurd hij (hlast (x + (i - b)) j (by omega) (by omega) h2)
    · rw [ps_splice_gt E R b x i hb h1, ps_splice_gt E R b x j hb h2] at hij
      have := hR.2 _ _ (by omega) (by omega) hij
      omega

end MW17.DLastContact
