/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.PolyPath

/-!
# Algebra of missing translate chords

These are the algebraic reductions in Hopf's translate theorem. Translation uses
the ordinary image under addition; neither interiors nor a discretized carrier
occur. The topological addition theorem is supplied separately by the planar
separation argument.
-/

namespace Tile.Geometry.RealPlane.Hopf

open Set

/-- The translate of a set by a vector, with no closure or interior operation. -/
def translate (v : Plane) (S : Set Plane) : Set Plane := (fun p => p + v) '' S

@[simp] theorem mem_translate {S : Set Plane} {v p : Plane} :
    p ∈ translate v S ↔ ∃ q ∈ S, q + v = p := Iff.rfl

@[simp] theorem translate_zero (S : Set Plane) : translate 0 S = S := by
  ext p
  simp [translate]

/-- Composition of translations has its literal vector sum. -/
theorem translate_add (v w : Plane) (S : Set Plane) :
    translate v (translate w S) = translate (w + v) S := by
  ext p
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, (add_assoc r w v).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q + w, ⟨q, hq, rfl⟩, add_assoc q w v⟩

/-- Translating both sets preserves and reflects disjointness. -/
theorem disjoint_translate_iff (v : Plane) (S T : Set Plane) :
    Disjoint (translate v S) (translate v T) ↔ Disjoint S T := by
  simp only [Set.disjoint_left]
  constructor
  · intro h p hp hq
    exact h ⟨p, hp, rfl⟩ ⟨p, hq, rfl⟩
  · intro h p hp hq
    rcases hp with ⟨s, hs, hsp⟩
    rcases hq with ⟨t, ht, htp⟩
    have hst : s = t := add_right_cancel (hsp.trans htp.symm)
    exact h hs (hst.symm ▸ ht)

/-- A missing vector chord is also missing with the reversed orientation. -/
theorem disjoint_translate_neg_iff (S : Set Plane) (v : Plane) :
    Disjoint S (translate (-v) S) ↔ Disjoint S (translate v S) := by
  have h := disjoint_translate_iff v S (translate (-v) S)
  rw [translate_add, neg_add_cancel, translate_zero] at h
  exact h.symm.trans disjoint_comm

/-- A nonempty set cannot miss its zero translate. -/
theorem not_disjoint_translate_zero {S : Set Plane} (hS : S.Nonempty) :
    ¬Disjoint S (translate 0 S) := by
  rw [translate_zero]
  rcases hS with ⟨p, hp⟩
  intro h
  exact Set.disjoint_left.mp h hp hp

/-- Nonempty disjoint translates force the translating vector to be nonzero. -/
theorem vector_ne_zero {S : Set Plane} {v : Plane} (hS : S.Nonempty)
    (h : Disjoint S (translate v S)) : v ≠ 0 := by
  rintro rfl
  exact not_disjoint_translate_zero hS h

/-- A positive length is missing when the set misses its translate in that direction. -/
def MissingLength (S : Set Plane) (v : Plane) (a : ℝ) : Prop :=
  0 < a ∧ Disjoint S (translate (a • v) S)

/-- Once addition of positive missing lengths is proved topologically, induction
gives every positive integral length. This lemma makes no topological claim. -/
theorem missingLength_nat {S : Set Plane} {v : Plane}
    (hadd : ∀ {a b : ℝ}, MissingLength S v a → MissingLength S v b →
      MissingLength S v (a + b))
    (h : MissingLength S v 1) :
    ∀ n : ℕ, n ≠ 0 → MissingLength S v (n : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      intro _
      by_cases hn : n = 0
      · subst n
        simpa using h
      · simpa only [Nat.cast_add, Nat.cast_one] using hadd (ih hn) h

/-- Positive integral lengths and reversal account for every nonzero integer.
The resulting vector is the usual integer scalar multiple on the real plane. -/
theorem disjoint_int_of_missingLength_nat {S : Set Plane} {v : Plane}
    (h : ∀ n : ℕ, n ≠ 0 → MissingLength S v (n : ℝ)) :
    ∀ c : ℤ, c ≠ 0 → Disjoint S (translate (c • v) S) := by
  intro c hc
  cases c with
  | ofNat n =>
      have hn : n ≠ 0 := fun hn => hc (by simp [hn])
      rw [← Int.cast_smul_eq_zsmul ℝ]
      have hcoeff : ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) :=
        AddGroupWithOne.intCast_ofNat n
      rw [hcoeff]
      exact (h n hn).2
  | negSucc n =>
      have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
      have hp := (h (n + 1) hn).2
      have hm := (disjoint_translate_neg_iff S (((n + 1 : ℕ) : ℝ) • v)).mpr hp
      rw [← Int.cast_smul_eq_zsmul ℝ]
      have hcoeff : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by
        norm_num [Int.negSucc_eq]
        <;> ring
      rw [hcoeff, neg_smul]
      exact hm

end Tile.Geometry.RealPlane.Hopf
