/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Cov510
import Tile.MW17.Lemmas.ClaimU
import Tile.MW17.Lemmas.Profile
import Tile.MW17.Lemmas.Thm61Core
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v

variable {Label : Type v} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_append_lt' (X Y : List (PTile Label)) {i : ℕ} (hi : i < X.length) :
    tl (X ++ Y) i = tl X i := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

omit [DecidableEq Label] in
theorem tl_take_lt' (X : List (PTile Label)) {n i : ℕ} (hi : i < n) :
    tl (X.take n) i = tl X i := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

/-- Distinct glue indices of a path have distinct doubled midpoints. -/
theorem glue_unique {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {i j : ℕ}
    (hi : HasGlue P i) (hj : HasGlue P j)
    (h0 : mid2 P i 0 = mid2 P j 0) (h1 : mid2 P i 1 = mid2 P j 1) : i = j := by
  have ni := (Curve.nbr_iff _ _).1 (Curve.nbr_of_isPath hP (i := i) hi)
  have nj := (Curve.nbr_iff _ _).1 (Curve.nbr_of_isPath hP (i := j) hj)
  have h0' : ps P i 0 + ps P (i + 1) 0 = ps P j 0 + ps P (j + 1) 0 := h0
  have h1' : ps P i 1 + ps P (i + 1) 1 = ps P j 1 + ps P (j + 1) 1 := h1
  have hl : P.length ≥ 0 := Nat.zero_le _
  have hinj := hP.2
  have hi1 : i < P.length := by unfold HasGlue at hi; omega
  have hj1 : j < P.length := by unfold HasGlue at hj; omega
  have hi2 : i + 1 < P.length := hi
  have hj2 : j + 1 < P.length := hj
  by_contra hne
  have key : (ps P i = ps P j ∨ ps P i = ps P (j + 1)) := by
    rcases ni with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases nj with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
    all_goals first
      | (left; funext c; fin_cases c <;> simp <;> omega)
      | (right; funext c; fin_cases c <;> simp <;> omega)
  rcases key with k | k
  · exact hne (hinj i j hi1 hj1 k)
  · have e1 : i = j + 1 := hinj i (j + 1) hi1 hj2 k
    have k0 := congrFun k 0
    have k1 := congrFun k 1
    have k2 : ps P (i + 1) = ps P j := by
      rcases ni with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases nj with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      all_goals first
        | (funext c; fin_cases c <;> simp <;> omega)
    have := hinj (i + 1) j hi2 hj1 k2
    omega


/-- **Auxiliary localization lemma (not a transcription of Lemma 5.10(ii); cold Pro the source
analysis).** Suffix form of the lower-visible-glue clause of Lemma 5.10(ii): if the concatenation
`P_{0..k} D_{0..a} R` has a lower visible glue on `ℓ` than `P` (frozen `LowerVisibleGlueOnEll`),
then the witness glue is not in the common prefix `P_{0..k} D_{0..a-1}` shared with `E = P_{0..k}
D_{0..|D|-2}`: it is the junction glue `D_a R_0` or a glue of `R` (index `≥ k + a + 1`). -/
theorem lowerVisible_suffix
    {S : System 2 Label} {m : ℕ+} {P D Rp : List (PTile Label)} {k a : ℕ}
    (hE : EnclosingBranch S m P k D)
    (hsame : SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P)
    (ha : a + 2 ≤ D.length)
    (hlow : LowerVisibleGlueOnEll S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) :
    ∃ r, k + a + 1 ≤ r ∧
      VisibleGlueOn (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (ell2 S m) r ∧
      ∀ v, VisibleGlueOn P (ell2 S m) v →
        mid2 (P.take (k + 1) ++ D.take (a + 1) ++ Rp) r 1 < mid2 P v 1 := by
  obtain ⟨hH, ⟨v0, hv0, hv0k⟩, hkP, hDne, hDpath, hDtile, hDnb, hGrow, hD0, hint, hvis, hend⟩ := hE
  obtain ⟨r, hr, hrlt⟩ := hlow
  by_cases hge : k + a + 1 ≤ r
  · exact ⟨r, hge, hr, hrlt⟩
  exfalso
  have hk : k < P.length := by omega
  have hD2 : 2 ≤ D.length := by omega
  have hD0' : (tl D 0).1 = ps P (k + 1) := hD0
  have hEQ : ∀ q, q ≤ k + a + 1 →
      tl (P.take (k + 1) ++ D.take (a + 1) ++ Rp) q = tl (P.take (k + 1) ++ D.dropLast) q := by
    intro q hq
    rw [List.append_assoc]
    by_cases hqk : q ≤ k
    · rw [ClaimU.tl_take_append_le P _ hk hqk, ClaimU.tl_take_append_le P _ hk hqk]
    · rw [ClaimU.tl_take_append_gt P _ hk (by omega), ClaimU.tl_take_append_gt P _ hk (by omega),
        tl_append_lt' _ _ (by simp only [List.length_take]; omega), tl_take_lt' _ (by omega),
        List.dropLast_eq_take, tl_take_lt' _ (by omega)]
  have hEP : ∀ q, q ≤ k + 1 →
      ps (P.take (k + 1) ++ D.dropLast) q = ps P q := by
    intro q hq
    by_cases hqk : q ≤ k
    · exact ClaimU.ps_take_append_le P _ hk hqk
    · have : q = k + 1 := by omega
      subst this
      exact ClaimU.ps_rec_succ hk hD2 hD0'
  have hQE : ∀ q, q ≤ k + a → mid2 (P.take (k + 1) ++ D.take (a + 1) ++ Rp) q
      = mid2 (P.take (k + 1) ++ D.dropLast) q := by
    intro q hq
    unfold mid2 ps
    rw [hEQ q (by omega), hEQ (q + 1) (by omega)]
  have hElen : (P.take (k + 1) ++ D.dropLast).length = k + D.length := by
    simp only [List.length_append, List.length_take, List.length_dropLast]; omega
  obtain ⟨v, hvP, hvE⟩ := hsame
  have hrle : r ≤ k + a := by omega
  by_cases hrk : r ≤ k
  · have hQP : mid2 (P.take (k + 1) ++ D.take (a + 1) ++ Rp) r = mid2 P r := by
      rw [hQE r hrle]
      unfold mid2
      rw [show ps (P.take (k + 1) ++ D.dropLast) r = ps P r from hEP r (by omega),
        show ps (P.take (k + 1) ++ D.dropLast) (r + 1) = ps P (r + 1) from hEP (r + 1) (by omega)]
    have hg : HasGlue P r := by unfold HasGlue; omega
    have hx : mid2 P r 0 = ell2 S m := by rw [← hQP]; exact hr.2.1
    have h1 := hrlt v hvP
    rw [hQP] at h1
    by_cases hrv : r = v
    · subst hrv; exact lt_irrefl _ h1
    · exact hvP.2.2 r hg hrv hx h1
  · have hvv : v = v0 := by
      refine glue_unique hH.1.1 hvP.1 hv0.1 ?_ (Profile.mid2_eq_of_visibleGlueOn hvP hv0)
      rw [hvP.2.1, hv0.2.1]
    subst hvv
    have hEv : mid2 (P.take (k + 1) ++ D.dropLast) v = mid2 P v := by
      unfold mid2
      rw [hEP v (by omega), hEP (v + 1) (by omega)]
    have hg : HasGlue (P.take (k + 1) ++ D.dropLast) r := by unfold HasGlue; omega
    have hx : mid2 (P.take (k + 1) ++ D.dropLast) r 0 = ell2 S m := by
      rw [← hQE r hrle]; exact hr.2.1
    have h1 := hrlt v hvP
    rw [hQE r hrle, ← hEv] at h1
    exact hvE.2.2 r hg (by omega) hx h1


/-- Suffix-global form of "`Q` has a lower visible glue on `ℓ` than `P`": the witness glue of
the *whole path* `Q`, visible relative to `Q`, has index `≥ base` (for `Q = P_{0..k} D_{0..a} R` and
`base = k + a + 1`: the junction glue `D_a R_0` or a glue of `R`).  This is the REPAIR used for
Lemma 5.10(ii) / Theorem 5.11, not the printed phrase "`R` has a lower visible glue": that one is
`RHasLowerVisibleGlueOnEll` (visibility relative to `R`, junction excluded), which is false from the
local data, see `Lemma510Local.local_counterexample`. -/
def LowerVisibleGlueFrom (S : System 2 Label) (m : ℕ+) (base : ℕ) (Q P : List (PTile Label)) :
    Prop :=
  ∃ r, base ≤ r ∧ VisibleGlueOn Q (ell2 S m) r ∧
    ∀ v, VisibleGlueOn P (ell2 S m) v → mid2 Q r 1 < mid2 P v 1

/-- **Repaired form of MW17 Lemma 5.10(ii) (suffix-global; errata entry for Lemma 5.10(ii), id
assigned by the controller; cold Pro the source analysis).**  As `lemma_5_10_plain`, but the lower
visible glue on `ℓ` of the concatenation `P_{0..k} D_{0..a} R` is localized to the appended part
(index `≥ k + a + 1`: the junction glue `D_a R_0` or a glue of `R`), visibility being relative to
the whole concatenation.  This is NOT the printed clause "`R` has a lower visible glue on `ℓ` than
`P`" (strict-local: a glue internal to `R`, visible relative to `R`), which is `lemma_5_10_printed`
(provable only vacuously) and is false from the local data (`Lemma510Local.local_counterexample`).
It is what the proof mechanism of Lemma 5.10 gives and what the blocking argument of Theorem 5.11
uses. -/
theorem lemma_5_10_suffix
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          LowerVisibleGlueFrom S m (k + a + 1)
            (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) := by
  rcases lemma_5_10_plain S htemp N hN m hEP P hP s hvis i j hij with h | h
  · exact Or.inl h
  · obtain ⟨k, hk, D, h1, h2, h3, h4⟩ := h
    refine Or.inr ⟨k, hk, D, h1, h2, h3, ?_⟩
    intro Rp a ha hH hT
    rcases h4 Rp a ha hH hT with h | h
    · exact Or.inl h
    · exact Or.inr (lowerVisible_suffix h1 h3 ha h)

/-- **Repaired form of MW17 Theorem 5.11** (carries the suffix-global repaired Lemma 5.10(ii), see
`lemma_5_10_suffix`; errata entry for Lemma 5.10(ii)).  Compare `thm_5_11`. -/
theorem thm_5_11_suffix
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P) :
    (∃ α : S.State, S.Producible α ∧ ∃ p ∈ α.1.support, p ∉ simulationZone m N) ∨
    ∃ (s : Side) (i j : ℕ), VisibleOnEllIn S m P s ∧ Lemma58Pair S m P s i j ∧
      ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
        EnclosingBranch S m P k D ∧
        GrowsFrom S S.seedState (P.take (k + 1) ++ D.dropLast) ∧
        NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
        SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
        (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
          HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
          TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
            (P.take (k + 1) ++ D) →
          ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
            LowerVisibleGlueFrom S m (k + a + 1)
              (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P) ∧
        PathsConflict P (P.take (k + 1) ++ D.dropLast) ∧
        ∀ β : S.State, S.Producible β →
          (∀ a ∈ P.take (k + 1) ++ D.dropLast, β.1 a.1 = some a.2) →
          ¬ (∀ a ∈ P, β.1 a.1 = some a.2) := by
  rcases thm_5_11 S htemp N hN m hEP P hP with h | h
  · exact Or.inl h
  · obtain ⟨s, i, j, hv, hp, k, hk, D, hE, hG, hN', hS, hT, hC, hB⟩ := h
    refine Or.inr ⟨s, i, j, hv, hp, k, hk, D, hE, hG, hN', hS, ?_, hC, hB⟩
    intro Rp a ha hH hTu
    rcases hT Rp a ha hH hTu with h | h
    · exact Or.inl h
    · exact Or.inr (lowerVisible_suffix hE hS ha h)

/-- The printed clause of Lemma 5.10(ii), second alternative: "`R` has a lower visible glue on `ℓ`
than `P`", read literally with the conventions of Section 2.3 and Definition 5.1 (cold Pro the
source analysis): the glues of the path `R` are `glue(R_s R_{s+1})` (the junction `glue(D_a R_0)` is
not one of them) and visibility is relative to `R`. -/
def RHasLowerVisibleGlueOnEll (S : System 2 Label) (m : ℕ+) (Rp P : List (PTile Label)) : Prop :=
  ∃ r, VisibleGlueOn Rp (ell2 S m) r ∧
    ∀ v, VisibleGlueOn P (ell2 S m) v → mid2 Rp r 1 < mid2 P v 1

/-- **MW17 Lemma 5.10, printed clause (ii) (strict-local).**  Conclusion 2(ii) is
`¬ Visible (P_{0..k} D_{0..a} R) k ∨ "R has a lower visible glue on ℓ than P"` with the latter read
as `RHasLowerVisibleGlueOnEll S m R P`.

NOT CONTENT.  This statement is provable here only vacuously: the hypotheses of Lemma 5.10 (`S`
temperature one, `N ≥ 20(|U|+1)`, `ShapeFacts`) are contradictory by
`MW17.Final.shapeFacts_false_of_wide_threshold` (Lemma 5.10 is a step of the proof by contradiction
of Theorem 6.1), so it follows by `False.elim` and carries no geometric information. The clause is
false from the local data alone: `Lemma510Local.local_counterexample` (a one-tile-type, `m = 1`
configuration, cold Pro the source analysis section Q3) satisfies the local data of conclusion 2
with the strict-local clause failing.  The repaired statements proved with content are
`lemma_5_10_suffix` and `thm_5_11_suffix`. -/
theorem lemma_5_10_printed
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m)
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s)
    (i j : ℕ) (hij : Lemma58Pair S m P s i j) :
    (∃ Q : List (PTile Label), GrowsFrom S S.seedState Q ∧
        ∃ a ∈ Q, a.1 ∉ simulationZone m N) ∨
    ∃ k, (k = i ∨ k = j) ∧ ∃ D : List (PTile Label),
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      (∀ (Rp : List (PTile Label)) (a : ℕ), a + 2 ≤ D.length →
        HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) →
        TurnsFrom S s (P.take (k + 1) ++ D.take (a + 1) ++ Rp)
          (P.take (k + 1) ++ D) →
        ¬ Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∨
          RHasLowerVisibleGlueOnEll S m Rp P) :=
  (MW17.Final.shapeFacts_false_of_wide_threshold S htemp N hN m hEP).elim

end MW17
