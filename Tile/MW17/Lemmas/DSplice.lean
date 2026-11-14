/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Splices keep a prefix glue visible (D-reduction, Lemma 2 core)

Notes `notes/D-reduction.md`, Lemma 2.  For finite paths `E`, `R` and indices `b`, `x` with
`pos(E_b) = pos(R_x)`, the splice `Y = E_{0..b} · R_{x+1..}` has, edge by edge, the edges of
`E_{0..b}` followed by the edges of `R_{x..}`.  Hence if a glue `glue(E_i E_{i+1})`, `i < b`,
is visible relative to `E` but not relative to `Y`, some edge of `R` with index `≥ x` has
its midpoint on the southward ray of that glue (`hide_in_suffix`).  If moreover `R` agrees
with `E` in positions through `i + 1`, keeps that glue visible, and `i < x`, the splice keeps
it visible (`splice_visible`).
-/

namespace MW17.DSplice

open MW17

variable {Label : Type*}

/-- The splice `E_{0..b} · R_{x+1..}`. -/
def splice (E R : List (PTile Label)) (b x : ℕ) : List (PTile Label) :=
  E.take (b + 1) ++ R.drop (x + 1)

theorem length_splice (E R : List (PTile Label)) (b x : ℕ) (hb : b < E.length) :
    (splice E R b x).length = b + 1 + (R.length - (x + 1)) := by
  simp [splice, List.length_take]
  omega

theorem tl_splice_le (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : j ≤ b) : tl (splice E R b x) j = tl E j := by
  unfold tl splice
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

theorem tl_splice_gt (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : b < j) : tl (splice E R b x) j = tl R (x + (j - b)) := by
  unfold tl splice
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [List.length_take]; omega),
    List.getElem?_drop]
  congr 2
  simp [List.length_take]
  omega

theorem ps_splice_ge (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hj : b ≤ j) :
    ps (splice E R b x) j = ps R (x + (j - b)) := by
  rcases Nat.eq_or_lt_of_le hj with h | h
  · subst h
    simp only [ps, Nat.sub_self, Nat.add_zero] at hpos ⊢
    rw [tl_splice_le E R b x b hb le_rfl]
    exact hpos
  · unfold ps
    rw [tl_splice_gt E R b x j hb h]

theorem mid2_splice_lt (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hj : j < b) : mid2 (splice E R b x) j = mid2 E j := by
  unfold mid2 ps
  rw [tl_splice_le E R b x j hb hj.le, tl_splice_le E R b x (j + 1) hb hj]

theorem mid2_splice_ge (E R : List (PTile Label)) (b x j : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hj : b ≤ j) :
    mid2 (splice E R b x) j = mid2 R (x + (j - b)) := by
  unfold mid2
  rw [ps_splice_ge E R b x j hb hpos hj, ps_splice_ge E R b x (j + 1) hb hpos (by omega)]
  congr 2
  omega

/-- If `glue(E_i E_{i+1})` (`i < b`) is visible relative to `E` but not relative to the
splice, an edge of `R` of index `≥ x` lies on its southward ray. -/
theorem hide_in_suffix (E R : List (PTile Label)) (b x i : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hi : i < b) (hE : Visible E i)
    (hY : ¬ Visible (splice E R b x) i) :
    ∃ j, x ≤ j ∧ HasGlue R j ∧ mid2 R j 0 = mid2 E i 0 ∧ mid2 R j 1 ≤ mid2 E i 1 := by
  obtain ⟨_, hhor, hray⟩ := hE
  have hlen := length_splice E R b x hb
  have hmi : mid2 (splice E R b x) i = mid2 E i := mid2_splice_lt E R b x i hb hi
  have hps0 : ps (splice E R b x) i = ps E i := by
    unfold ps; rw [tl_splice_le E R b x i hb hi.le]
  have hps1 : ps (splice E R b x) (i + 1) = ps E (i + 1) := by
    unfold ps; rw [tl_splice_le E R b x (i + 1) hb hi]
  by_contra hno
  apply hY
  refine ⟨?_, ?_, ?_⟩
  · unfold HasGlue; omega
  · rw [hps0, hps1]; exact hhor
  · intro j hj hji hmid
    rw [hmi] at hmid
    by_cases hjb : j < b
    · rw [mid2_splice_lt E R b x j hb hjb] at hmid
      exact hray j (by unfold HasGlue; omega) hji hmid
    · replace hjb := not_lt.mp hjb
      rw [mid2_splice_ge E R b x j hb hpos hjb] at hmid
      apply hno
      refine ⟨x + (j - b), by omega, ?_, hmid.1, hmid.2⟩
      unfold HasGlue at hj ⊢
      omega

/-- Lemma 2 core: if `R` agrees with `E` in positions through `i + 1`, keeps
`glue(R_i R_{i+1})` visible, and `i < x`, then the splice keeps `glue(E_i E_{i+1})` visible. -/
theorem splice_visible (E R : List (PTile Label)) (b x i : ℕ) (hb : b < E.length)
    (hpos : ps E b = ps R x) (hi : i < b) (hix : i < x)
    (hpre0 : ps R i = ps E i) (hpre1 : ps R (i + 1) = ps E (i + 1))
    (hE : Visible E i) (hR : Visible R i) :
    Visible (splice E R b x) i := by
  by_contra hY
  obtain ⟨j, hxj, hj, h0, h1⟩ := hide_in_suffix E R b x i hb hpos hi hE hY
  have hmid : mid2 R i = mid2 E i := by unfold mid2; rw [hpre0, hpre1]
  exact hR.2.2 j hj (by omega) ⟨by rw [hmid]; exact h0, by rw [hmid]; exact h1⟩

end MW17.DSplice
