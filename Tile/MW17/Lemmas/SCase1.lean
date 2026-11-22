/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.CurveKit
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile MW17.Curve

variable {Label : Type*} [DecidableEq Label]

private theorem tl_eq_of_take_eq
    {P Q : List (PTile Label)} {n i : ℕ}
    (h : P.take n = Q.take n) (hi : i < n) :
    tl P i = tl Q i := by
  have h' := congrArg (fun T : List (PTile Label) => T.getD i default) h
  simpa [tl, List.getD, List.getElem?_take_of_lt hi] using h'

private theorem take_Epre_prefix
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    {R : Record S m P} {r : ℕ}
    (hkr : R.k < r) (hr : r < (Epre R).length) :
    (Epre R).take (r + 1) =
      P.take (R.k + 1) ++ R.D.take (r - R.k) := by
  have hkP := SPrep.rec_kP R
  have hlenP : (P.take (R.k + 1)).length = R.k + 1 := by
    simp [List.length_take, Nat.min_eq_left (by omega : R.k + 1 ≤ P.length)]
  have hrD : r - R.k ≤ R.D.length - 1 := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hr
    omega
  have hidx :
      r + 1 = (P.take (R.k + 1)).length + (r - R.k) := by
    rw [hlenP]
    omega
  have hdrop :
      R.D.dropLast.take (r - R.k) = R.D.take (r - R.k) := by
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left hrD]
  unfold Epre
  rw [hidx, List.take_length_add_append, hdrop]

private theorem take_ref_prefix
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    {R : Record S m P} {r : ℕ} (hkr : R.k < r) :
    (P.take (R.k + 1) ++ R.D).take (r + 1) =
      P.take (R.k + 1) ++ R.D.take (r - R.k) := by
  have hkP := SPrep.rec_kP R
  have hlenP : (P.take (R.k + 1)).length = R.k + 1 := by
    simp [List.length_take, Nat.min_eq_left (by omega : R.k + 1 ≤ P.length)]
  have hidx :
      r + 1 = (P.take (R.k + 1)).length + (r - R.k) := by
    rw [hlenP]
    omega
  rw [hidx, List.take_length_add_append]

private theorem take_splice_prefix
    {E Y : List (PTile Label)} {r j : ℕ} (hr : r < E.length) :
    (DSplice.splice E Y r j).take (r + 1) = E.take (r + 1) := by
  unfold DSplice.splice
  have hlen : (E.take (r + 1)).length = r + 1 := by
    simp [List.length_take, Nat.min_eq_left (by omega : r + 1 ≤ E.length)]
  rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]

private theorem isPath_take
    {S : System 2 Label} {P : List (PTile Label)}
    (hP : IsPath S P) (n : ℕ) : IsPath S (P.take n) := by
  obtain ⟨T, hT⟩ := P.take_prefix n
  have hP' : IsPath S (P.take n ++ T) := by rw [hT]; exact hP
  exact SKey.isPath_prefix hP'

private theorem turn_ineq_of_sign {s : Side} {a b : ℕ}
    (hiff : a < b ↔ Profile.sign s = 1) (hne : a ≠ b) :
    (s = .plus → a < b) ∧ (s = .minus → b < a) := by
  cases s with
  | plus =>
      exact ⟨fun _ => hiff.mpr rfl, fun h => (by cases h)⟩
  | minus =>
      have hn : ¬ a < b := by
        intro hab
        have hs := hiff.mp hab
        simp [Profile.sign] at hs
      exact ⟨fun h => (by cases h), fun _ => (by omega)⟩

/-- Paper Lemma S, line-entry Case (1): the last contact lies on the record prefix `E`.
The resulting splice is an `ε`-turn candidate for `R.turn`, while both conclusions of
`R.turn` are excluded by the two original visibility hypotheses. -/
theorem line_case1 {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P}
    {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y)
    (hd : Case1Data R α Y) : False := by
  rcases hd with
    ⟨p, u, r, j, hpk, hpr, hru, huc, hj1, hpos, havoid, htau⟩

  have hEpath : IsPath S (Epre R) := SPrep.rec_path R
  have hYpath : IsPath S Y := hc.live.1.1.1
  have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
  have hD2 : 2 ≤ R.D.length := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hkE
    omega
  have hrc : r < (replayed α (Epre R)).length := by omega
  have hrepl : (replayed α (Epre R)).length ≤ (Epre R).length := by
    obtain ⟨T, hT⟩ := replayed_prefix α (Epre R)
    have h := congrArg List.length hT
    simp only [List.length_append] at h
    omega
  have hstop := hc.stop
  have hrE : r < (Epre R).length := by omega
  have hr1E : r + 1 < (Epre R).length := by omega
  have huE : u < (Epre R).length := by omega

  -- The contact cannot occur in the native prefix `P[0..k]`.
  have hkr : R.k < r := by
    by_contra hnot
    have hrk : r ≤ R.k := by omega
    have hYrE : ps Y r = ps (Epre R) r := by
      exact congrArg Prod.fst ((hc.pre r hrk).trans (SPrep.rec_tl_le R hrk).symm)
    have hjr : j = r :=
      hYpath.2 j r (by omega) (by have : R.k + 1 < Y.length := hc.vis.1; omega)
        (hpos.trans hYrE.symm)
    subst j
    have hnext : ps Y (r + 1) = ps (Epre R) (r + 1) := by
      by_cases hrlt : r < R.k
      · have hr1k : r + 1 ≤ R.k := by omega
        exact congrArg Prod.fst ((hc.pre (r + 1) hr1k).trans (SPrep.rec_tl_le R hr1k).symm)
      · have hrEq : r = R.k := by omega
        subst r
        calc
          ps Y (R.k + 1) = ps R.D 0 := hc.succ
          _ = ps P (R.k + 1) := SPrep.rec_D0 R
          _ = ps (Epre R) (R.k + 1) := (SPrep.rec_ps_succ R hD2).symm
    exact
      (havoid (r + 1) (by omega) hj1 (r + 1) (by omega) (by omega)) hnext

  -- The agreeing contact is an equality of typed tiles because it occurs before the replay stop.
  have heq : tl Y j = tl (Epre R) r :=
    SKey.tile_eq_replay hEpath hc.comp hrc (by omega) hpos

  have hkj : R.k < j := by
    by_contra hnot
    have hjk : j ≤ R.k := by omega
    have hYjEj : tl Y j = tl (Epre R) j :=
      calc
        tl Y j = tl P j := hc.pre j hjk
        _ = tl (Epre R) j := (SPrep.rec_tl_le R hjk).symm
    have hEtile : tl (Epre R) j = tl (Epre R) r := hYjEj.symm.trans heq
    have hEpos : ps (Epre R) j = ps (Epre R) r :=
      congrArg (fun z : PTile Label => z.1) hEtile
    have hjr := hEpath.2 j r (by omega) hrE hEpos
    omega

  -- Every tile of the suffix after `Y_j` avoids `E[0..r]`.
  have hdisj :
      ∀ y a, j < y → y < Y.length → a ≤ r →
        ps Y y ≠ ps (Epre R) a := by
    intro y a hyj hyY har
    by_cases hpa : p ≤ a
    · exact havoid y hyj hyY a hpa (by omega)
    · intro hya
      have hak : a ≤ R.k := by omega
      have hYaEa : ps Y a = ps (Epre R) a := by
        exact congrArg Prod.fst ((hc.pre a hak).trans (SPrep.rec_tl_le R hak).symm)
      have hidx :=
        hYpath.2 y a hyY (by have : R.k + 1 < Y.length := hc.vis.1; omega)
          (hya.trans hYaEa.symm)
      omega

  have hPUsplice :
      HSuccessful S m (DSplice.splice (Epre R) Y r j) := by
    simpa only [DSplice.splice, Epre] using
      (SP.sp_mem_PU (SPrep.rec_grows R) R.low hc.live.1 hrE (by omega) heq hdisj)

  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = r - R.k - 1 := ⟨_, rfl⟩
  have ha1 : a + 1 = r - R.k := by omega
  have haD : a + 2 ≤ R.D.length := by
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hr1E
    rw [ha]
    omega
  have htakeE :
      (Epre R).take (r + 1) =
        P.take (R.k + 1) ++ R.D.take (a + 1) := by
    rw [ha1]
    exact take_Epre_prefix (R := R) hkr hrE
  have hshape :
      P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1) =
        DSplice.splice (Epre R) Y r j := by
    unfold DSplice.splice
    rw [← htakeE]

  have hPU :
      HSuccessful S m
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) := by
    rw [hshape]
    exact hPUsplice

  -- The splice agrees with the full reference through `r` and takes the certified side edge.
  have hlenSp := DSplice.length_splice (Epre R) Y r j hrE
  have hQlen :
      r + 1 <
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).length := by
    rw [hshape, hlenSp]
    omega
  have hnext :
      tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) (r + 1) =
        tl Y (j + 1) := by
    rw [hshape]
    simpa using
      (DSplice.tl_splice_gt (Epre R) Y r j (r + 1) hrE (by omega))
  have hQtake :
      (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).take (r + 1) =
        (Epre R).take (r + 1) := by
    rw [hshape]
    exact take_splice_prefix hrE
  have hReftake :
      (P.take (R.k + 1) ++ R.D).take (r + 1) =
        (Epre R).take (r + 1) := by
    rw [take_ref_prefix (R := R) hkr,
      take_Epre_prefix (R := R) hkr hrE]
  have hpref :
      (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).take (r + 1) =
        (P.take (R.k + 1) ++ R.D).take (r + 1) :=
    hQtake.trans hReftake.symm

  have hlenRef :
      (P.take (R.k + 1) ++ R.D).length = R.k + 1 + R.D.length := by
    simp [List.length_take,
      Nat.min_eq_left (by have := SPrep.rec_kP R; omega : R.k + 1 ≤ P.length)]
  have hrRef : r + 1 < (P.take (R.k + 1) ++ R.D).length := by
    rw [hlenRef]
    have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    rw [hlenE] at hr1E
    omega

  have hturnPath :
      IsPath S
        ((P.take (R.k + 1) ++ R.D).take (r + 1) ++
          [tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) (r + 1)]) := by
    have hcat :
        (P.take (R.k + 1) ++ R.D).take (r + 1) ++
            [tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) (r + 1)] =
          (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).take (r + 2) := by
      rw [← hpref]
      generalize (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) = Q at hQlen ⊢
      rw [show r + 2 = (r + 1) + 1 from rfl, List.take_succ (l := Q) (i := r + 1),
          List.getElem?_eq_getElem hQlen]
      simp only [Option.toList_some, tl, List.getD_eq_getElem _ _ hQlen]
    rw [hcat]
    exact isPath_take hPU.1.1 (r + 2)

  have hRefE2 :
      (P.take (R.k + 1) ++ R.D).take (r + 2) =
        (Epre R).take (r + 2) := by
    rw [take_ref_prefix (R := R) (r := r + 1) (by omega),
      take_Epre_prefix (R := R) (r := r + 1) (by omega) hr1E]
  have hRefPos :
      ∀ q, q < r + 2 →
        ps (P.take (R.k + 1) ++ R.D) q = ps (Epre R) q := by
    intro q hq
    exact congrArg (fun z : PTile Label => z.1)
      (tl_eq_of_take_eq hRefE2 hq)
  have hxpos :
      (tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
          (r + 1)).1 = ps Y (j + 1) :=
    congrArg (fun z : PTile Label => z.1) hnext

  have haNbr : Nbr (ps (Epre R) r) (ps (Epre R) (r - 1)) :=
    by
      have h := nbr_of_isPath hEpath (i := r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at h
      exact h.symm
  have hbNbr : Nbr (ps (Epre R) r) (ps (Epre R) (r + 1)) :=
    nbr_of_isPath hEpath (i := r) hr1E
  have hb'Nbr : Nbr (ps (Epre R) r) (ps Y (j + 1)) := by
    have h := nbr_of_isPath hYpath (i := j) hj1
    rw [hpos] at h
    exact h
  have hab : ps (Epre R) (r - 1) ≠ ps (Epre R) (r + 1) := by
    intro h
    have hidx := hEpath.2 (r - 1) (r + 1) (by omega) (by omega) h
    omega
  have hab' : ps (Epre R) (r - 1) ≠ ps Y (j + 1) :=
    (havoid (j + 1) (by omega) hj1 (r - 1) (by omega) (by omega)).symm
  have hbb' : ps (Epre R) (r + 1) ≠ ps Y (j + 1) :=
    (havoid (j + 1) (by omega) hj1 (r + 1) (by omega) (by omega)).symm

  have htauRefE :
      0 < tauIndex
        (ps (Epre R) (r - 1) - ps (Epre R) r)
        (ps (Epre R) (r + 1) - ps (Epre R) r) :=
    SKey.tau_pos haNbr hbNbr hab
  have htauActE :
      0 < tauIndex
        (ps (Epre R) (r - 1) - ps (Epre R) r)
        (ps Y (j + 1) - ps (Epre R) r) :=
    SKey.tau_pos haNbr hb'Nbr hab'
  have htauNe :
      tauIndex
          (ps (Epre R) (r - 1) - ps (Epre R) r)
          (ps (Epre R) (r + 1) - ps (Epre R) r) ≠
        tauIndex
          (ps (Epre R) (r - 1) - ps (Epre R) r)
          (ps Y (j + 1) - ps (Epre R) r) :=
    SKey.tau_ne haNbr hbNbr hb'Nbr hab hab' hbb'
  have hcmpE := turn_ineq_of_sign htau htauNe

  have htauRef :
      0 < tauIndex
        (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
          ps (P.take (R.k + 1) ++ R.D) r)
        (ps (P.take (R.k + 1) ++ R.D) (r + 1) -
          ps (P.take (R.k + 1) ++ R.D) r) := by
    rw [hRefPos (r - 1) (by omega), hRefPos r (by omega),
      hRefPos (r + 1) (by omega)]
    exact htauRefE
  have htauAct :
      0 < tauIndex
        (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
          ps (P.take (R.k + 1) ++ R.D) r)
        ((tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
            (r + 1)).1 - ps (P.take (R.k + 1) ++ R.D) r) := by
    rw [hRefPos (r - 1) (by omega), hRefPos r (by omega), hxpos]
    exact htauActE
  have hcmp :
      match R.s with
      | .plus =>
          tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              (ps (P.take (R.k + 1) ++ R.D) (r + 1) -
                ps (P.take (R.k + 1) ++ R.D) r) <
            tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              ((tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
                  (r + 1)).1 - ps (P.take (R.k + 1) ++ R.D) r)
      | .minus =>
          tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              ((tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
                  (r + 1)).1 - ps (P.take (R.k + 1) ++ R.D) r) <
            tauIndex
              (ps (P.take (R.k + 1) ++ R.D) (r - 1) -
                ps (P.take (R.k + 1) ++ R.D) r)
              (ps (P.take (R.k + 1) ++ R.D) (r + 1) -
                ps (P.take (R.k + 1) ++ R.D) r) := by
    rw [hRefPos (r - 1) (by omega), hRefPos r (by omega),
      hRefPos (r + 1) (by omega), hxpos]
    cases hs : R.s
    · exact hcmpE.1 hs
    · exact hcmpE.2 hs

  have hlocal :
      match R.s with
      | .plus =>
          RightTurnAt S (P.take (R.k + 1) ++ R.D) r
            (tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
              (r + 1))
      | .minus =>
          LeftTurnAt S (P.take (R.k + 1) ++ R.D) r
            (tl (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
              (r + 1)) := by
    cases hs : R.s with
    | plus =>
        simp only [hs] at hcmp ⊢
        exact ⟨by omega, hrRef, hturnPath, htauRef, hcmp⟩
    | minus =>
        simp only [hs] at hcmp ⊢
        exact ⟨by omega, hrRef, hturnPath, htauAct, hcmp⟩

  have hTurns :
      TurnsFrom S R.s
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1))
        (P.take (R.k + 1) ++ R.D) :=
    ⟨r, hQlen, hpref, hlocal⟩

  have hR3 := R.turn (Y.drop (j + 1)) a haD hPU hTurns

  -- The retained cutoff glue is still visible in the splice.
  have hpre0 : ps Y R.k = ps (Epre R) R.k := by
    exact congrArg (fun z : PTile Label => z.1)
      ((hc.pre R.k le_rfl).trans (SPrep.rec_tl_le R le_rfl).symm)
  have hpre1 : ps Y (R.k + 1) = ps (Epre R) (R.k + 1) := by
    calc
      ps Y (R.k + 1) = ps R.D 0 := hc.succ
      _ = ps P (R.k + 1) := SPrep.rec_D0 R
      _ = ps (Epre R) (R.k + 1) := (SPrep.rec_ps_succ R hD2).symm
  have hvisSplice : Visible (DSplice.splice (Epre R) Y r j) R.k :=
    DSplice.splice_visible (Epre R) Y r j R.k hrE hpos.symm hkr hkj
      hpre0 hpre1 (SPrep.rec_visE R) hc.vis
  have hvisH :
      Visible
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) R.k := by
    rw [hshape]
    exact hvisSplice

  -- No glue of the splice on `ℓ` can lie below `P`'s lowest `ℓ`-glue.
  obtain ⟨p1, hpP, hdirP, hpE⟩ := SPrep.rec_p1 R
  obtain ⟨v, hvP, hvk⟩ := R.encl.2.1
  have hvp1 : v = p1 :=
    SPrep.lowest_unique (SPrep.rec_hsucc R).1.1 hvP hpP
  subst v
  have hp1k : p1 + 1 ≤ R.k := hvk
  have hpMid : mid2 (Epre R) p1 = mid2 P p1 := by
    unfold mid2
    show ps (Epre R) p1 + ps (Epre R) (p1 + 1) = _
    rw [show ps (Epre R) p1 = ps P p1 from SPrep.rec_ps_le R (by omega),
      show ps (Epre R) (p1 + 1) = ps P (p1 + 1) from SPrep.rec_ps_le R hp1k]
  have h1t : 1 ≤ tdep R := by
    unfold tdep
    exact SKey.depth_pos (SPrep.rec_beyond R)
  have hyOn : yOn Y (ell2 S m) = yOn P (ell2 S m) := by
    have hy := hc.yclass.2 1 le_rfl h1t
    simpa only [Profile.y_one] using hy

  have hnoLower :
      ¬ LowerVisibleGlueOnEll S m
        (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) P := by
    rintro ⟨g, hgH, hbelow⟩
    have hstrict := hbelow p1 hpP
    have hbound :
        mid2 P p1 1 ≤
          mid2 (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g 1 := by
      by_cases hgr : g < r
      · have hmid :
            mid2 (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g =
              mid2 (Epre R) g := by
          rw [hshape]
          exact DSplice.mid2_splice_lt (Epre R) Y r j g hrE hgr
        have hgE : g + 1 < (Epre R).length := by omega
        have hlineE : mid2 (Epre R) g 0 = ell2 S m := by
          rw [← congrFun hmid 0]
          exact hgH.2.1
        have hle := SPrep.lowest_le hpE hgE hlineE
        calc
          mid2 P p1 1 = mid2 (Epre R) p1 1 := (congrFun hpMid 1).symm
          _ ≤ mid2 (Epre R) g 1 := hle
          _ = mid2
              (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g 1 :=
            (congrFun hmid 1).symm
      · have hrg : r ≤ g := by omega
        obtain ⟨q, hq⟩ : ∃ q : ℕ, q = j + (g - r) := ⟨_, rfl⟩
        have hmid :
            mid2 (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g =
              mid2 Y q := by
          rw [hshape, hq]
          exact DSplice.mid2_splice_ge (Epre R) Y r j g hrE hpos.symm hrg
        have hqY : q + 1 < Y.length := by
          have hgLen : g + 1 < (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)).length :=
              hgH.1
          rw [hshape, hlenSp] at hgLen
          rw [hq]
          omega
        have hlineY : mid2 Y q 0 = ell2 S m := by
          rw [← congrFun hmid 0]
          exact hgH.2.1
        have hleTop := SKey.yOn_le_glue hqY hlineY
        rw [hyOn, Profile.yOn_eq hpP] at hleTop
        have hle : mid2 P p1 1 ≤ mid2 Y q 1 := WithTop.coe_le_coe.1 hleTop
        calc
          mid2 P p1 1 ≤ mid2 Y q 1 := hle
          _ = mid2
              (P.take (R.k + 1) ++ R.D.take (a + 1) ++ Y.drop (j + 1)) g 1 :=
            (congrFun hmid 1).symm
    exact (not_lt_of_ge hbound) hstrict

  rcases hR3 with hnv | hlow
  · exact hnv hvisH
  · exact hnoLower hlow

end MW17.LemmaS
