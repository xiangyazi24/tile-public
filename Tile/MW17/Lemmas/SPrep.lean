/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.StopGeo
import Tile.MW17.Lemmas.ClaimU
import Tile.MW17.Lemmas.Record
import Tile.MW17.Lemmas.SP
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16: facts about records used by Lemmas S, T, N (ANSWER-d8 §6, §18.2 S9-S12)

* glues of a path are determined by their midpoints (`glue_eq`); the lowest glue on a line is
  unique and strictly below every other glue on the line (`lowest_unique`, `lowest_lt`);
* `eps x2 P = R.s` for a record (`rec_eps`);
* the record prefix `E = P[0..k] D°` is low (`grows_low`), the lowest `l`-glue of `P` is that of
  `E` (`rec_p1`);
* `rec_line`: for `1 ≤ s ≤ t_P`, `P` has a lowest glue `p ≤ k` on `λ^ε_s`, it is also `E`'s lowest
  glue there, it points `ε`-ward, it lies after the lowest `l`-glue when `s ≥ 2`, and
  `y_s(P)` is its height (Claim U and KEY^ε);
* `rec_clear_line`: no seed edge crosses `λ^ε_s`, `s ≤ t_P` (R4w).
-/

namespace MW17.SPrep

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar
open MW17 MW17.Planar MW17.Curve MW17.ClaimU

variable {Label : Type*} [DecidableEq Label]

/-! ## Glues of a path -/

theorem glue_eq {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {i j : ℕ}
    (hi : i + 1 < P.length) (hj : j + 1 < P.length)
    (h0 : mid2 P i 0 = mid2 P j 0) (h1 : mid2 P i 1 = mid2 P j 1) : i = j := by
  have e : midP (ps P i) (ps P (i + 1)) = midP (ps P j) (ps P (j + 1)) := by
    rw [midP_eq_iff_mid2, midP_eq_iff_mid2, h0, h1]
  rcases midP_inj (nbr_of_isPath hP hi) (nbr_of_isPath hP hj) e with ⟨a, -⟩ | ⟨a, b⟩
  · exact hP.2 i j (by omega) (by omega) a
  · have e1 := hP.2 i (j + 1) (by omega) (by omega) a
    have e2 := hP.2 (i + 1) j (by omega) (by omega) b
    omega

omit [DecidableEq Label] in
theorem lowest_le {P : List (PTile Label)} {X : ℤ} {p j : ℕ} (hp : VisibleGlueOn P X p)
    (hj : j + 1 < P.length) (hjX : mid2 P j 0 = X) : mid2 P p 1 ≤ mid2 P j 1 := by
  by_cases h : j = p
  · subst h; exact le_rfl
  · exact not_lt.1 (hp.2.2 j hj h hjX)

theorem lowest_lt {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {X : ℤ}
    {p j : ℕ} (hp : VisibleGlueOn P X p) (hj : j + 1 < P.length) (hjX : mid2 P j 0 = X)
    (hne : j ≠ p) : mid2 P p 1 < mid2 P j 1 := by
  rcases lt_or_eq_of_le (lowest_le hp hj hjX) with h | h
  · exact h
  · exact absurd (glue_eq hP hj hp.1 (by rw [hp.2.1, hjX]) h.symm) hne

theorem lowest_unique {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {X : ℤ}
    {p q : ℕ} (hp : VisibleGlueOn P X p) (hq : VisibleGlueOn P X q) : p = q := by
  by_contra hne
  have h1 := lowest_lt hP hp hq.1 hq.2.1 (Ne.symm hne)
  have h2 := lowest_lt hP hq hp.1 hp.2.1 hne
  omega

/-- A glue of a path on an odd vertical line is horizontal. -/
theorem horiz_of_odd {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {j : ℕ}
    (hj : j + 1 < P.length) (hodd : mid2 P j 0 % 2 = 1) :
    ps P (j + 1) 1 = ps P j 1 ∧ (ps P (j + 1) 0 = ps P j 0 + 1 ∨ ps P (j + 1) 0 = ps P j 0 - 1) := by
  have hn := (nbr_iff _ _).1 (nbr_of_isPath hP hj)
  have hm : mid2 P j 0 = ps P j 0 + ps P (j + 1) 0 := rfl
  omega

omit [DecidableEq Label] in
theorem outputDir_coords {P : List (PTile Label)} {i : ℕ} {s : Side} (h : OutputDir P i s.dir) :
    ps P (i + 1) 0 = ps P i 0 + Profile.sign s ∧ ps P (i + 1) 1 = ps P i 1 := by
  obtain ⟨-, h⟩ := h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases s <;>
    simp only [Side.dir, Profile.sign, Position.translate_apply, east_step_zero, east_step_one,
      west_step_zero, west_step_one] at h0 h1 ⊢ <;> omega

omit [DecidableEq Label] in
theorem outputDir_of_coords {P : List (PTile Label)} {i : ℕ} {s : Side} (hi : i + 1 < P.length)
    (h0 : ps P (i + 1) 0 = ps P i 0 + Profile.sign s) (h1 : ps P (i + 1) 1 = ps P i 1) :
    OutputDir P i s.dir := by
  refine ⟨hi, pos_ext ?_ ?_⟩ <;>
  cases s <;>
    simp only [Side.dir, Profile.sign, Position.translate_apply, east_step_zero, east_step_one,
      west_step_zero, west_step_one] at h0 h1 ⊢ <;> omega

theorem eps_eq_of {S : System 2 Label} {P : List (PTile Label)} (hP : IsPath S P) {x2 : ℤ}
    {v : ℕ} {s : Side} (hv : VisibleGlueOn P x2 v) (hd : OutputDir P v s.dir) :
    Profile.eps x2 P = s := by
  unfold Profile.eps
  cases s with
  | minus => rw [if_pos ⟨v, hv, hd⟩]
  | plus =>
    rw [if_neg]
    rintro ⟨i, hi, hw⟩
    have := lowest_unique hP hv hi
    subst this
    have a := (outputDir_coords (s := .plus) hd).1
    have b := (outputDir_coords (s := .minus) hw).1
    simp only [Profile.sign] at a b
    omega

theorem ell2_odd (S : System 2 Label) (m : ℕ+) : ell2 S m % 2 = 1 := by
  unfold ell2
  generalize ((S.tileSet.card : ℤ) * (3 * (m : ℤ) + 1) + 2 * (m : ℤ)) = a
  omega

/-! ## Low paths -/

theorem grows_low {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m) {F : List (PTile Label)}
    (hF : GrowsFrom S S.seedState F) (hlow : NowhereHSuccessful m F) :
    ∀ i, i < F.length → ps F i 1 < hHeight m := by
  obtain ⟨hpath, -, -, ⟨q, t, hq, hint⟩, -⟩ := hF
  intro i
  induction i with
  | zero =>
    intro hi
    have hq' : S.seed q ≠ none := by
      intro h
      have h' : S.seedState.1 q = none := h
      rw [h'] at hq
      cases hq
    have h1 := hbelow q hq'
    have hn := (nbr_iff _ _).1 (nbr_of_interacts hint)
    have h2 := hlow _ (SP.tl_mem hi)
    have h3 : ps F 0 = (tl F 0).1 := rfl
    simp only at hn
    rw [← h3] at hn h2
    omega
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := hlow _ (SP.tl_mem hi)
    have hn := (nbr_iff _ _).1 (nbr_of_isPath hpath hi)
    have h3 : ps F (i + 1) = (tl F (i + 1)).1 := rfl
    rw [← h3] at h2
    omega

theorem hsucc_top {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m) {P : List (PTile Label)}
    (hP : HSuccessful S m P) :
    ∀ i, i + 1 < P.length → ps P i 1 < ps P (P.length - 1) 1 := by
  have hlast : ps P (P.length - 1) 1 = hHeight m := by
    have hne : P ≠ [] := hP.1.2.1
    have hl : 0 < P.length := List.length_pos_of_ne_nil hne
    exact (hP.2 (P.length - 1) (by omega)).2 (by omega)
  have hlow : ∀ i, i + 1 < P.length → ps P i 1 < hHeight m := by
    obtain ⟨⟨hpath, -, -, ⟨q, t, hq, hint⟩, -⟩, hh⟩ := hP
    intro i
    induction i with
    | zero =>
      intro hi
      have hq' : S.seed q ≠ none := by
        intro h
        have h' : S.seedState.1 q = none := h
        rw [h'] at hq
        cases hq
      have h1 := hbelow q hq'
      have hn := (nbr_iff _ _).1 (nbr_of_interacts hint)
      have h2 : ps P 0 1 ≠ hHeight m := fun e => by
        have := (hh 0 (by omega)).1 e
        omega
      have h3 : ps P 0 = (tl P 0).1 := rfl
      simp only at hn
      rw [← h3] at hn
      omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 : ps P (i + 1) 1 ≠ hHeight m := fun e => by
        have := (hh (i + 1) (by omega)).1 e
        omega
      have hn := (nbr_iff _ _).1 (nbr_of_isPath hpath (i := i) (by omega))
      omega
  intro i hi
  rw [hlast]
  exact hlow i hi

/-! ## Records -/

section Rec

variable {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)

include R in
theorem rec_hsucc : HSuccessful S m P := R.encl.1

theorem rec_kP : R.k + 1 < P.length := R.encl.2.2.1

theorem rec_DNe : R.D ≠ [] := R.encl.2.2.2.1

theorem rec_grows : GrowsFrom S S.seedState (P.take (R.k + 1) ++ R.D.dropLast) :=
  R.encl.2.2.2.2.2.2.2.1

theorem rec_path : IsPath S (P.take (R.k + 1) ++ R.D.dropLast) := (rec_grows R).1

theorem rec_D0 : ps R.D 0 = ps P (R.k + 1) := R.encl.2.2.2.2.2.2.2.2.1

theorem rec_visE : Visible (P.take (R.k + 1) ++ R.D.dropLast) R.k :=
  R.encl.2.2.2.2.2.2.2.2.2.2.1

theorem rec_visP : Visible P R.k := R.cut.1.1

theorem rec_len : (P.take (R.k + 1) ++ R.D.dropLast).length = R.k + 1 + (R.D.length - 1) := by
  have := rec_kP R
  simp only [List.length_append, List.length_take, List.length_dropLast]
  omega

theorem rec_tl_le {i : ℕ} (hi : i ≤ R.k) : tl (P.take (R.k + 1) ++ R.D.dropLast) i = tl P i :=
  tl_take_append_le P _ (by have := rec_kP R; omega) hi

theorem rec_ps_le {i : ℕ} (hi : i ≤ R.k) : ps (P.take (R.k + 1) ++ R.D.dropLast) i = ps P i :=
  ps_take_append_le P _ (by have := rec_kP R; omega) hi

theorem rec_ps_succ (hD2 : 2 ≤ R.D.length) :
    ps (P.take (R.k + 1) ++ R.D.dropLast) (R.k + 1) = ps P (R.k + 1) :=
  ps_rec_succ (by have := rec_kP R; omega) hD2 (rec_D0 R)

theorem rec_eps : Profile.eps (ell2 S m) P = R.s := by
  obtain ⟨v, hv, hd⟩ := R.vis
  exact eps_eq_of (rec_hsucc R).1.1 hv hd

theorem rec_p1 : ∃ p1, VisibleGlueOn P (ell2 S m) p1 ∧ OutputDir P p1 R.s.dir ∧
    VisibleGlueOn (P.take (R.k + 1) ++ R.D.dropLast) (ell2 S m) p1 := by
  obtain ⟨v, hv, hd⟩ := R.vis
  obtain ⟨v', hv', hE⟩ := R.same
  have := lowest_unique (rec_hsucc R).1.1 hv hv'
  subst this
  exact ⟨v, hv, hd, hE⟩

theorem rec_k_odd : mid2 P R.k 0 % 2 = 1 := by
  have hv := rec_visP R
  have hn := (nbr_iff _ _).1 (nbr_of_isPath (rec_hsucc R).1.1 (i := R.k) hv.1)
  have h1 := hv.2.1
  have hm : mid2 P R.k 0 = ps P R.k 0 + ps P (R.k + 1) 0 := rfl
  omega

/-- The side of the line of glue `k`: `0 < sign ε · (mid2 P k 0 - x2)`. -/
theorem rec_beyond : 0 < Profile.sign R.s * (mid2 P R.k 0 - ell2 S m) := by
  obtain ⟨s, k, D, vis, encl, low, same, turn, cut, full, clear⟩ := R
  have hc := cut.2
  cases s <;> simp only [Profile.sign] at hc ⊢ <;> omega

theorem lam_odd {x2 : ℤ} (hx2 : x2 % 2 = 1) (e : Side) (s : ℕ) :
    Profile.lam2 x2 e s % 2 = 1 := by
  cases e <;> simp only [Profile.lam2, Profile.sign] <;> omega

/-- Where the lines `λ^ε_s`, `1 ≤ s ≤ t`, lie. -/
theorem lam_range {x2 X : ℤ} {e : Side} (hx2 : x2 % 2 = 1) (hX : X % 2 = 1)
    (hb : 0 < Profile.sign e * (X - x2)) {s : ℕ} (hs1 : 1 ≤ s)
    (hst : s ≤ Profile.depthAt x2 e X) :
    0 ≤ Profile.sign e * (Profile.lam2 x2 e s - x2) ∧
      0 ≤ Profile.sign e * (X - Profile.lam2 x2 e s) ∧
      (Profile.lam2 x2 e s = x2 ↔ s = 1) ∧
      (Profile.lam2 x2 e s = X ↔ s = Profile.depthAt x2 e X) := by
  cases e <;> simp only [Profile.lam2, Profile.sign, Profile.depthAt] at hb hst ⊢ <;>
    exact ⟨by omega, by omega, ⟨fun h => by omega, fun h => by omega⟩,
      ⟨fun h => by omega, fun h => by omega⟩⟩

theorem rec_clear_line {s : ℕ} (hs1 : 1 ≤ s)
    (hst : s ≤ Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0)) :
    SeedClearOf S (Profile.lam2 (ell2 S m) R.s s) := by
  have h := lam_range (ell2_odd S m) (rec_k_odd R) (rec_beyond R) hs1 hst
  obtain ⟨s', k, D, vis, encl, low, same, turn, cut, full, clear⟩ := R
  apply clear
  cases s' <;> simp only [Profile.sign] at h ⊢ <;> omega

/-- **Lowest glues on the lines `λ^ε_s`** (Claim U with KEY^ε). -/
theorem rec_line (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m) (hD2 : 2 ≤ R.D.length)
    {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0)) :
    ∃ p, p ≤ R.k ∧ VisibleGlueOn P (Profile.lam2 (ell2 S m) R.s s) p ∧
      VisibleGlueOn (P.take (R.k + 1) ++ R.D.dropLast) (Profile.lam2 (ell2 S m) R.s s) p ∧
      OutputDir P p R.s.dir ∧
      (∀ p1, VisibleGlueOn P (ell2 S m) p1 → 2 ≤ s → p1 < p) ∧
      Profile.y (ell2 S m) P s = ((mid2 P p 1 : ℤ) : WithTop ℤ) := by
  have hP : IsPath S P := (rec_hsucc R).1.1
  have htop := hsucc_top hbelow (rec_hsucc R)
  have hk := rec_kP R
  have hx2 := ell2_odd S m
  obtain ⟨p1, hl, hd1, hlE⟩ := rec_p1 R
  have hc1 := outputDir_coords hd1
  have hb := rec_beyond R
  have hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P R.k 0 - ell2 S m) := by
    rw [hc1.1, add_sub_cancel_left]; exact hb
  obtain ⟨hp1k, hdirk⟩ := key_order hP htop hx2 hl (rec_visP R) hbeyond
  have hrange := lam_range hx2 (rec_k_odd R) hb hs1 hst
  have hy : ∀ p, VisibleGlueOn P (Profile.lam2 (ell2 S m) R.s s) p →
      Profile.y (ell2 S m) P s = ((mid2 P p 1 : ℤ) : WithTop ℤ) := fun p hp => by
    unfold Profile.y; rw [rec_eps R]; exact Profile.yOn_eq hp
  have hp1u : ∀ q, VisibleGlueOn P (ell2 S m) q → q = p1 := fun q hq => lowest_unique hP hq hl
  by_cases hs : s = 1
  · subst hs
    rw [Profile.lam2_one] at hy ⊢
    exact ⟨p1, by omega, hl, hlE, hd1, fun _ _ h => absurd h (by omega), hy p1 hl⟩
  have hXne : Profile.lam2 (ell2 S m) R.s s ≠ ell2 S m := fun e => hs (hrange.2.2.1.1 e)
  by_cases hst' : s = Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0)
  · have hX : Profile.lam2 (ell2 S m) R.s s = mid2 P R.k 0 := hrange.2.2.2.2 hst'
    have hvP := visibleGlueOn_of_visible (rec_visP R)
    have hvE := visibleGlueOn_of_visible (rec_visE R)
    have hmk : mid2 (P.take (R.k + 1) ++ R.D.dropLast) R.k 0 = mid2 P R.k 0 := by
      unfold mid2; rw [rec_ps_le R le_rfl, rec_ps_succ R hD2]
    rw [hmk] at hvE
    rw [hX] at hy ⊢
    exact ⟨R.k, le_rfl, hvP, hvE, R.cut.1.2, fun q hq _ => by rw [hp1u q hq]; exact hp1k,
      hy _ hvP⟩
  -- strictly between
  obtain ⟨X, hXdef⟩ : ∃ X, X = Profile.lam2 (ell2 S m) R.s s := ⟨_, rfl⟩
  rw [← hXdef] at hy hXne hrange ⊢
  have hXo : X % 2 = 1 := by rw [hXdef]; exact lam_odd hx2 _ _
  have hXk : X ≠ mid2 P R.k 0 := fun e => hst' (hrange.2.2.2.1 e)
  have hsg : ∀ e : Side, Profile.sign e = 1 ∨ Profile.sign e = -1 := by
    intro e; cases e <;> simp [Profile.sign]
  have hX1 : min (ell2 S m) (mid2 P R.k 0) < X := by
    have h1 := hrange.1; have h2 := hrange.2.1
    rcases hsg R.s with h | h <;> rw [h] at h1 h2 hb <;> omega
  have hX2 : X < max (ell2 S m) (mid2 P R.k 0) := by
    have h1 := hrange.1; have h2 := hrange.2.1
    rcases hsg R.s with h | h <;> rw [h] at h1 h2 hb <;> omega
  have hpos : 0 < Profile.sign R.s * (X - ell2 S m) := by
    have h1 := hrange.1
    rcases hsg R.s with h | h <;> rw [h] at h1 ⊢ <;> omega
  obtain ⟨g, hg, hpg, hgk⟩ := key_between hP htop hx2 hl (rec_visP R) hbeyond hXo hX1 hX2
  have hgE := claimU (rec_path R) hD2 hk (rec_D0 R) hp1k hx2 hlE (rec_visE R) hdirk hbeyond
    hXo hX1 hX2 hg hgk
  have htop' : ∀ i, i < P.length - 1 → ps P i 1 < ps P (P.length - 1) 1 :=
    fun i hi => htop i (by omega)
  have hl0 : ps P p1 0 + ps P (p1 + 1) 0 = ell2 S m := hl.2.1
  have hg0 : ps P g 0 + ps P (g + 1) 0 = X := hg.2.1
  obtain ⟨-, hdg⟩ := RepKey.after_visible (fun i => ps P i 0) (fun i => ps P i 1) _
    (adj_of_isPath hP) (inj_of_isPath hP (by omega)) htop' p1 g (vis_of_glueOn hP hx2 hl)
    (vis_of_glueOn hP hXo hg)
    (by
      show 0 < (ps P (p1 + 1) 0 - ps P p1 0) *
        ((ps P g 0 + ps P (g + 1) 0) - (ps P p1 0 + ps P (p1 + 1) 0))
      rw [hl0, hg0, hc1.1, add_sub_cancel_left]
      exact hpos)
  have hgh := horiz_of_odd hP (j := g) hg.1 (by rw [hg.2.1]; exact hXo)
  have hc10 := hc1.1
  refine ⟨g, by omega, hg, hgE, outputDir_of_coords (i := g) hg.1 (by omega) hgh.1,
    fun q hq _ => by rw [hp1u q hq]; exact hpg, hy g hg⟩

end Rec

end MW17.SPrep
