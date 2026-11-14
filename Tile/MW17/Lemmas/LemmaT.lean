/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.DLastContact
import Tile.MW17.Lemmas.Escape
import Tile.MW17.Lemmas.TEscape
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Lemma T (transfer)

Lemma T (transfer) is an internal lemma of the Section 6 argument for MW17 Theorem 6.1 (it is not printed in
MW17): let `R` be a record of the h-successful path `P` and `X` an h-successful path that agrees with `P` up to
`R.k`, steps to the first tile of `R.D`, has `R.k` visible and meets `ℓ` at the same height; then `X` conflicts
with the typed word `Epre R`.  `lemma_T` proves this from `TEscape.lemmaT_escape_contact`, the record-level
wrapper of the planar APIs `StopGeo.stop_geo` and `Escape.escape`.  The file is complete: no `sorry`, no
`admit`, no `native_decide`, no new axiom.
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- The reference prefix through `D_a`. -/
def TBranch {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (a : ℕ) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.take (a + 1)

omit [DecidableEq Label] in
private theorem tl_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) {i : ℕ} (hi : i < F.length) :
    tl F i = tl E i := by
  obtain ⟨T, rfl⟩ := hFE
  exact (SKey.tl_prefix (F := F) (T := T) hi).symm

omit [DecidableEq Label] in
private theorem ps_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) {i : ℕ} (hi : i < F.length) :
    ps F i = ps E i := by
  unfold ps
  rw [tl_of_prefix hFE hi]

omit [DecidableEq Label] in
private theorem ps_take_eq {P : List (PTile Label)} {n i : ℕ}
    (hi : i < n) (hn : n ≤ P.length) :
    ps (P.take n) i = ps P i := by
  have hit : i < (P.take n).length := by
    simp only [List.length_take, Nat.min_eq_left hn]
    exact hi
  have h : tl (P.take n) i = tl P i :=
    calc
      tl (P.take n) i = tl (P.take n ++ P.drop n) i :=
        (SKey.tl_prefix (F := P.take n) (T := P.drop n) hit).symm
      _ = tl P i := by rw [List.take_append_drop]
  exact congrArg Prod.fst h

omit [DecidableEq Label] in
private theorem take_succ_tl {P : List (PTile Label)} {i : ℕ}
    (hi : i < P.length) :
    P.take (i + 1) = P.take i ++ [tl P i] := by
  calc
    P.take (i + 1) = P.take i ++ [P[i]] :=
      (List.take_concat_get' P i hi).symm
    _ = P.take i ++ [tl P i] := by
      have h : tl P i = P[i] := List.getD_eq_getElem P default hi
      rw [h]

private theorem take_dropLast_eq_take {β : Type*} (l : List β) {n : ℕ}
    (h : n < l.length) :
    l.dropLast.take n = l.take n := by
  induction l generalizing n with
  | nil => simp at h
  | cons x xs ih =>
      cases n with
      | zero => simp
      | succ n =>
          cases xs with
          | nil => simp at h
          | cons y ys =>
              simp only [List.dropLast_cons_cons, List.take_succ_cons,
                List.cons.injEq, true_and]
              exact ih (by simpa using h)

private theorem TRef_length {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    (TRef R).length = R.k + 1 + R.D.length := by
  have hk := SPrep.rec_kP R
  unfold TRef
  simp only [List.length_append, List.length_take]
  omega

private theorem TBranch_length {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a + 2 ≤ R.D.length) :
    (TBranch R a).length = R.k + 1 + a + 1 := by
  have hk := SPrep.rec_kP R
  unfold TBranch
  simp only [List.length_append, List.length_take]
  omega

private theorem Epre_take_branch {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a + 2 ≤ R.D.length) :
    (Epre R).take (R.k + 1 + a + 1) = TBranch R a := by
  have hk := SPrep.rec_kP R
  have hPtake : (P.take (R.k + 1)).length = R.k + 1 := by
    simp only [List.length_take]; omega
  unfold Epre TBranch
  rw [List.take_append]
  rw [List.take_of_length_le (by omega), hPtake,
    show R.k + 1 + a + 1 - (R.k + 1) = a + 1 by omega]
  rw [take_dropLast_eq_take R.D (by omega)]

private theorem TRef_take_branch {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a + 2 ≤ R.D.length) :
    (TRef R).take (R.k + 1 + a + 1) = TBranch R a := by
  have hk := SPrep.rec_kP R
  have hPtake : (P.take (R.k + 1)).length = R.k + 1 := by
    simp only [List.length_take]; omega
  unfold TRef TBranch
  rw [List.take_append]
  rw [List.take_of_length_le (by omega), hPtake,
    show R.k + 1 + a + 1 - (R.k + 1) = a + 1 by omega]

private theorem TRef_ps_D {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a < R.D.length) :
    ps (TRef R) (R.k + 1 + a) = ps R.D a := by
  unfold TRef ps
  rw [ClaimU.tl_take_append_gt P R.D
    (k := R.k) (j := R.k + 1 + a) (by have := SPrep.rec_kP R; omega) (by omega)]
  rw [show R.k + 1 + a - (R.k + 1) = a by omega]

/-- Convert the turn-order equality used by the geometric lemmas into the
`TurnsFrom` predicate required by `Record.turn`. -/
private theorem turnsFrom_of_cmp {S : System 2 Label} {s : Side}
    {Q Ref : List (PTile Label)} {i : ℕ}
    (hi0 : 0 < i) (hiQ : i + 1 < Q.length)
    (hiRef : i + 1 < Ref.length)
    (hprefix : Q.take (i + 1) = Ref.take (i + 1))
    (hcorner : IsPath S (Ref.take (i + 1) ++ [tl Q (i + 1)]))
    (hprop : 0 < tauIndex (ps Ref (i - 1) - ps Ref i)
      (ps Ref (i + 1) - ps Ref i))
    (htail : 0 < tauIndex (ps Ref (i - 1) - ps Ref i)
      (ps Q (i + 1) - ps Ref i))
    (hne : tauIndex (ps Ref (i - 1) - ps Ref i)
        (ps Ref (i + 1) - ps Ref i) ≠
      tauIndex (ps Ref (i - 1) - ps Ref i)
        (ps Q (i + 1) - ps Ref i))
    (hcmp : (tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Ref (i + 1) - ps Ref i) <
        tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Q (i + 1) - ps Ref i) ↔ Profile.sign s = 1)) :
    TurnsFrom S s Q Ref := by
  refine ⟨i, hiQ, hprefix, ?_⟩
  cases s with
  | plus =>
      refine ⟨hi0, hiRef, hcorner, hprop, ?_⟩
      exact hcmp.2 rfl
  | minus =>
      have hnlt : ¬ tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Ref (i + 1) - ps Ref i) <
        tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Q (i + 1) - ps Ref i) := by
        intro hlt
        have hs := hcmp.1 hlt
        norm_num [Profile.sign] at hs
      have hlt : tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Q (i + 1) - ps Ref i) <
        tauIndex (ps Ref (i - 1) - ps Ref i)
          (ps Ref (i + 1) - ps Ref i) := by
        omega
      exact ⟨hi0, hiRef, hcorner, htail, hlt⟩

/-- Once the geometric wrapper supplies an escaping contact, the rest is
`SP` + visibility preservation + `Record.turn`. -/
private theorem contact_contra {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1)
    (hcomp : ¬ ConflictsWith X (TypedWord.asm (Epre R)))
    {e a : ℕ} (ha : a + 2 ≤ R.D.length)
    (he0 : R.k + 1 ≤ e) (he1 : e + 1 < X.length)
    (hcontact : ps X e = ps (Epre R) (R.k + 1 + a))
    (hafter : ∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
      ps X y' ≠ ps (Epre R) i)
    (hturn :
      (tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps (TRef R) (R.k + 1 + a + 1) -
            ps (TRef R) (R.k + 1 + a)) <
        tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
        Profile.sign R.s = 1)) : False := by
  classical

  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = R.k + 1 + a := ⟨_, rfl⟩
  rw [← hi] at hcontact hturn

  have hD2 : 2 ≤ R.D.length := by omega
  have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
  have hPpath : IsPath S P := (SPrep.rec_hsucc R).1.1
  have hEpath : IsPath S (Epre R) := by
    simpa only [Epre] using SPrep.rec_path R
  have hXpath : IsPath S X := hX.1.1
  have hDpath : IsPath S R.D := R.encl.2.2.2.2.1
  have hnonback := R.encl.2.2.2.2.2.2.1
  have hclose := R.encl.2.2.2.2.2.2.2.2.2.2.2

  have hiE : i < (Epre R).length := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE, hi]
    omega
  have hie : e < X.length := by omega
  have hiRef : i + 1 < (TRef R).length := by
    rw [TRef_length R, hi]
    omega

  obtain ⟨p, hpP, hpdir, hpE0⟩ := SPrep.rec_p1 R
  have hpE : VisibleGlueOn (Epre R) (ell2 S m) p := by
    simpa only [Epre] using hpE0
  obtain ⟨p0, hp0, hp0k⟩ := R.encl.2.1
  have hpp0 : p = p0 := SPrep.lowest_unique hPpath hpP hp0
  have hpk : p + 1 ≤ R.k := by omega
  have hple : p ≤ R.k := by omega

  have hyX : yOn X (ell2 S m) =
      ((mid2 P p 1 : ℤ) : WithTop ℤ) := by
    have h := hl
    rw [Profile.y_one (ell2 S m) X,
      Profile.y_one (ell2 S m) P, Profile.yOn_eq hpP] at h
    exact h

  have hAsm : TypedWord.asm (Epre R) (ps (Epre R) i) =
      some (tl (Epre R) i).2 :=
    TypedWord.asm_of_mem
      (GrowsProduced.nodup_positions hEpath) (SP.tl_mem hiE)
  have htyped : tl X e = tl (Epre R) i :=
    SKey.tile_eq_of_pos hcomp hie hAsm hcontact

  have hdisj : ∀ y' j, e < y' → y' < X.length → j ≤ i →
      ps X y' ≠ ps (Epre R) j := by
    intro y' j hey hyXlen hji
    exact hafter y' j hey hyXlen (by omega)

  obtain ⟨Q, hQ⟩ : ∃ Q : List (PTile Label),
      Q = DSplice.splice (Epre R) X i e := ⟨_, rfl⟩

  have hQPU0 : HSuccessful S m
      ((Epre R).take (i + 1) ++ X.drop (e + 1)) :=
    SP.sp_mem_PU (SPrep.rec_grows R) R.low hX hiE hie htyped hdisj
  have hQPU : HSuccessful S m Q := by
    rw [hQ]
    simpa only [DSplice.splice] using hQPU0

  have hQform : Q = TBranch R a ++ X.drop (e + 1) := by
    rw [hQ, DSplice.splice]
    rw [show i + 1 = R.k + 1 + a + 1 by omega,
      Epre_take_branch R ha]

  have hQlen : Q.length = i + 1 + (X.length - (e + 1)) := by
    rw [hQ]
    exact DSplice.length_splice (Epre R) X i e hiE
  have hQi1 : i + 1 < Q.length := by
    rw [hQlen]
    omega

  have htakeER : (Epre R).take (i + 1) =
      (TRef R).take (i + 1) := by
    rw [show i + 1 = R.k + 1 + a + 1 by omega,
      Epre_take_branch R ha, TRef_take_branch R ha]
  have htakeQ : Q.take (i + 1) = (Epre R).take (i + 1) := by
    rw [hQ, DSplice.splice]
    have hlen : ((Epre R).take (i + 1)).length = i + 1 := by
      simp only [List.length_take]; omega
    simp [List.take_append, hlen]
  have htakeQRef : Q.take (i + 1) = (TRef R).take (i + 1) :=
    htakeQ.trans htakeER

  have hQtakePath : IsPath S (Q.take (i + 2)) := by
    apply SKey.isPath_prefix
    have htmp : IsPath S (Q.take (i + 2) ++ Q.drop (i + 2)) := by
      rw [List.take_append_drop]
      exact hQPU.1.1
    exact htmp
  have hcorner : IsPath S
      ((TRef R).take (i + 1) ++ [tl Q (i + 1)]) := by
    rw [← htakeQRef]
    rw [← take_succ_tl (P := Q) (i := i + 1) hQi1]
    exact hQtakePath

  have hQnext : ps Q (i + 1) = ps X (e + 1) := by
    rw [hQ]
    have h := DSplice.ps_splice_ge (Epre R) X i e (i + 1)
      hiE hcontact.symm (by omega)
    simpa [show e + (i + 1 - i) = e + 1 by omega] using h

  have hERef : ∀ j, j ≤ i → ps (Epre R) j = ps (TRef R) j := by
    intro j hj
    calc
      ps (Epre R) j = ps ((Epre R).take (i + 1)) j :=
        (ps_take_eq (P := Epre R) (by omega) (by omega)).symm
      _ = ps ((TRef R).take (i + 1)) j := by rw [htakeER]
      _ = ps (TRef R) j :=
        ps_take_eq (P := TRef R) (by omega) (by omega)

  have hprevNbr : Curve.Nbr (ps (TRef R) (i - 1))
      (ps (TRef R) i) := by
    have h := Curve.nbr_of_isPath hEpath (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    rw [hERef (i - 1) (by omega), hERef i le_rfl] at h
    exact h
  have hcurD : ps (TRef R) i = ps R.D a := by
    rw [hi]
    exact TRef_ps_D R (by omega)
  have hnextD : ps (TRef R) (i + 1) = ps R.D (a + 1) := by
    rw [hi]
    simpa [Nat.add_assoc] using
      (TRef_ps_D R (a := a + 1) (by omega))
  have hpropNbr : Curve.Nbr (ps (TRef R) i)
      (ps (TRef R) (i + 1)) := by
    rw [hcurD, hnextD]
    exact Curve.nbr_of_isPath hDpath (i := a) (by omega)
  have htailNbr : Curve.Nbr (ps (TRef R) i) (ps X (e + 1)) := by
    have h := Curve.nbr_of_isPath hXpath (i := e) he1
    rw [hcontact, hERef i le_rfl] at h
    exact h

  have hPrevNeProp : ps (TRef R) (i - 1) ≠
      ps (TRef R) (i + 1) := by
    have hnb : ps (TRef R) ((i - 1) + 2) ≠
        ps (TRef R) (i - 1) := by
      simpa only [TRef] using hnonback (i - 1) (by
        show i - 1 + 2 < (TRef R).length
        rw [TRef_length R]
        omega)
    intro h
    apply hnb
    simpa [show i - 1 + 2 = i + 1 by omega] using h.symm

  have hPrevNeTail : ps (TRef R) (i - 1) ≠ ps X (e + 1) := by
    have hoff := hafter (e + 1) (i - 1) (by omega) (by omega) (by omega)
    intro h
    apply hoff
    exact h.symm.trans (hERef (i - 1) (by omega)).symm

  have hPropNeTail : ps (TRef R) (i + 1) ≠ ps X (e + 1) := by
    by_cases hnextE : i + 1 < (Epre R).length
    · have ha' : (a + 1) + 2 ≤ R.D.length := by
        rw [hlenE, hi] at hnextE
        omega
      have htakeER2 : (Epre R).take (i + 2) =
          (TRef R).take (i + 2) := by
        rw [show i + 2 = R.k + 1 + (a + 1) + 1 by omega,
          Epre_take_branch R ha', TRef_take_branch R ha']
      have hmap : ps (Epre R) (i + 1) = ps (TRef R) (i + 1) := by
        calc
          ps (Epre R) (i + 1) =
              ps ((Epre R).take (i + 2)) (i + 1) :=
            (ps_take_eq (P := Epre R) (by omega) (by omega)).symm
          _ = ps ((TRef R).take (i + 2)) (i + 1) := by rw [htakeER2]
          _ = ps (TRef R) (i + 1) :=
            ps_take_eq (P := TRef R) (by omega) (by omega)
      have hoff := hafter (e + 1) (i + 1) (by omega) (by omega) hnextE
      intro h
      apply hoff
      exact h.symm.trans hmap.symm
    · have hiLast : i + 1 = (Epre R).length := by omega
      have haLast : a + 2 = R.D.length := by
        rw [hlenE, hi] at hiLast
        omega
      have hlastD : ps (TRef R) (i + 1) =
          ps R.D (R.D.length - 1) := by
        rw [hnextD]
        congr 1
        omega
      intro hEq
      rcases hclose with htype1 | htype2
      · rcases htype1 with hseed | hprefix
        · have hvac := hX.1.2.2.1 (tl X (e + 1))
            (SP.tl_mem (by omega))
          have hvac' : S.seed (ps R.D (R.D.length - 1)) = none := by
            rw [← hlastD, hEq]
            exact hvac
          exact hseed hvac'
        · obtain ⟨z, hzmem, hzpos⟩ := hprefix
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hzmem
          have hjP : j < P.length := by
            have hk := SPrep.rec_kP R
            simp only [List.length_take] at hj
            omega
          have hjk : j ≤ R.k := by
            simp only [List.length_take] at hj
            omega
          have htakeTile : (P.take (R.k + 1))[j] = tl P j := by
            unfold tl
            rw [List.getD_eq_getElem P default hjP]
            simp
          have hXj : ps X j = (P.take (R.k + 1))[j].1 := by
            change (tl X j).1 = _
            rw [hpre j hjk, ← htakeTile]
          have heqpos : ps X (e + 1) = ps X j := by
            calc
              ps X (e + 1) = ps (TRef R) (i + 1) := hEq.symm
              _ = ps R.D (R.D.length - 1) := hlastD
              _ = (P.take (R.k + 1))[j].1 := hzpos.symm
              _ = ps X j := hXj.symm
          have := hXpath.2 (e + 1) j (by omega) (by omega) heqpos
          omega
      · have haeq : a = R.D.length - 2 := by omega
        have hcurX : ps X e = ps R.D (R.D.length - 2) := by
          calc
            ps X e = ps (Epre R) i := hcontact
            _ = ps (TRef R) i := hERef i le_rfl
            _ = ps R.D a := hcurD
            _ = ps R.D (R.D.length - 2) := by rw [haeq]
        have hnextX : ps X (e + 1) = ps R.D (R.D.length - 1) := by
          calc
            ps X (e + 1) = ps (TRef R) (i + 1) := hEq.symm
            _ = ps R.D (R.D.length - 1) := hlastD
        have hmidEq : mid2 X e = mid2 R.D (R.D.length - 2) := by
          unfold mid2
          rw [hcurX, hnextX]
          congr 2
          omega
        have hline : mid2 X e 0 = ell2 S m := by
          rw [hmidEq]
          exact htype2.2.1
        have hb := SKey.yOn_le_glue he1 hline
        rw [hyX] at hb
        have hbZ : mid2 P p 1 ≤ mid2 X e 1 :=
          WithTop.coe_le_coe.1 hb
        rw [congrFun hmidEq 1] at hbZ
        have hstrict := htype2.2.2 p hpP.1 hpP.2.1
        omega

  have hPropTau : 0 < tauIndex
      (ps (TRef R) (i - 1) - ps (TRef R) i)
      (ps (TRef R) (i + 1) - ps (TRef R) i) :=
    SKey.tau_pos hprevNbr.symm hpropNbr hPrevNeProp
  have hTailTau : 0 < tauIndex
      (ps (TRef R) (i - 1) - ps (TRef R) i)
      (ps Q (i + 1) - ps (TRef R) i) := by
    rw [hQnext]
    exact SKey.tau_pos hprevNbr.symm htailNbr hPrevNeTail
  have hTauNe : tauIndex
        (ps (TRef R) (i - 1) - ps (TRef R) i)
        (ps (TRef R) (i + 1) - ps (TRef R) i) ≠
      tauIndex
        (ps (TRef R) (i - 1) - ps (TRef R) i)
        (ps Q (i + 1) - ps (TRef R) i) := by
    rw [hQnext]
    exact SKey.tau_ne hprevNbr.symm hpropNbr htailNbr
      hPrevNeProp hPrevNeTail hPropNeTail
  have hturnQ :
      (tauIndex
          (ps (TRef R) (i - 1) - ps (TRef R) i)
          (ps (TRef R) (i + 1) - ps (TRef R) i) <
        tauIndex
          (ps (TRef R) (i - 1) - ps (TRef R) i)
          (ps Q (i + 1) - ps (TRef R) i) ↔
        Profile.sign R.s = 1) := by
    rw [hQnext]
    exact hturn

  have hTurnsQ : TurnsFrom S R.s Q (TRef R) :=
    turnsFrom_of_cmp (s := R.s) (Q := Q) (Ref := TRef R)
      (i := i) (by omega) hQi1 hiRef htakeQRef hcorner
      hPropTau hTailTau hTauNe hturnQ

  have hXEk : ps X R.k = ps (Epre R) R.k := by
    calc
      ps X R.k = ps P R.k := congrArg Prod.fst (hpre R.k le_rfl)
      _ = ps (Epre R) R.k := (SPrep.rec_ps_le R le_rfl).symm
  have hXEk1 : ps X (R.k + 1) = ps (Epre R) (R.k + 1) := by
    calc
      ps X (R.k + 1) = ps R.D 0 := hsucc
      _ = ps P (R.k + 1) := SPrep.rec_D0 R
      _ = ps (Epre R) (R.k + 1) :=
        (SPrep.rec_ps_succ R hD2).symm
  have hQvis : Visible Q R.k := by
    rw [hQ]
    exact DSplice.splice_visible (Epre R) X i e R.k hiE
      hcontact.symm (by omega) (by omega) hXEk hXEk1
      (SPrep.rec_visE R) hvis

  have hEpMid : mid2 (Epre R) p = mid2 P p := by
    have h1 : ps (Epre R) p = ps P p := SPrep.rec_ps_le R hple
    have h2 : ps (Epre R) (p + 1) = ps P (p + 1) := SPrep.rec_ps_le R hpk
    unfold mid2
    rw [h1, h2]

  have hnotLowerQ : ¬ LowerVisibleGlueOnEll S m Q P := by
    rintro ⟨g, hgQ, hall⟩
    have hstrict := hall p hpP
    by_cases hgi : g < i
    · have hmidQ : mid2 Q g = mid2 (Epre R) g := by
        rw [hQ]
        exact DSplice.mid2_splice_lt (Epre R) X i e g hiE hgi
      have hgE : g + 1 < (Epre R).length := by omega
      have hgline : mid2 (Epre R) g 0 = ell2 S m := by
        calc
          mid2 (Epre R) g 0 = mid2 Q g 0 := congrFun hmidQ.symm 0
          _ = ell2 S m := hgQ.2.1
      have hle := SPrep.lowest_le hpE hgE hgline
      have hbase : mid2 (Epre R) p 1 = mid2 P p 1 :=
        congrFun hEpMid 1
      have hstrict' : mid2 (Epre R) g 1 < mid2 P p 1 := by
        rw [← congrFun hmidQ 1]
        exact hstrict
      omega
    · have hig : i ≤ g := Nat.le_of_not_gt hgi
      have hmidQ : mid2 Q g = mid2 X (e + (g - i)) := by
        rw [hQ]
        exact DSplice.mid2_splice_ge (Epre R) X i e g hiE
          hcontact.symm hig
      have hgX : e + (g - i) + 1 < X.length := by
        have hglen : g + 1 < Q.length := hgQ.1
        rw [hQlen] at hglen
        omega
      have hgline : mid2 X (e + (g - i)) 0 = ell2 S m := by
        calc
          mid2 X (e + (g - i)) 0 = mid2 Q g 0 :=
            congrFun hmidQ.symm 0
          _ = ell2 S m := hgQ.2.1
      have hle := SKey.yOn_le_glue hgX hgline
      rw [hyX] at hle
      have hleZ : mid2 P p 1 ≤ mid2 X (e + (g - i)) 1 :=
        WithTop.coe_le_coe.1 hle
      have hstrict' : mid2 X (e + (g - i)) 1 < mid2 P p 1 := by
        rw [← congrFun hmidQ 1]
        exact hstrict
      omega

  have hPUform : HSuccessful S m
      (TBranch R a ++ X.drop (e + 1)) := by
    rw [← hQform]
    exact hQPU
  have hTurnsForm : TurnsFrom S R.s
      (TBranch R a ++ X.drop (e + 1)) (TRef R) := by
    rw [← hQform]
    exact hTurnsQ
  have hVisForm : Visible (TBranch R a ++ X.drop (e + 1)) R.k := by
    rw [← hQform]
    exact hQvis
  have hNotLowerForm : ¬ LowerVisibleGlueOnEll S m
      (TBranch R a ++ X.drop (e + 1)) P := by
    rw [← hQform]
    exact hnotLowerQ

  have hR3 := R.turn (X.drop (e + 1)) a ha
    (by simpa only [TBranch] using hPUform)
    (by simpa only [TBranch, TRef] using hTurnsForm)
  rcases hR3 with hnvis | hlower
  · exact hnvis (by simpa only [TBranch] using hVisForm)
  · exact hNotLowerForm (by simpa only [TBranch] using hlower)

/-- **Lemma T (transfer)**, exactly the requested statement. -/
theorem lemma_T {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1) :
    ConflictsWith X (TypedWord.asm (Epre R)) := by
  classical
  by_contra hcomp
  obtain ⟨e, a, ha, he0, he1, hcontact, hafter, hturn⟩ :=
    lemmaT_escape_contact hbelow R hX hpre hsucc hvis hl
  exact contact_contra R hX hpre hsucc hvis hl hcomp
    ha he0 he1 hcontact hafter hturn

end MW17.LemmaTN
