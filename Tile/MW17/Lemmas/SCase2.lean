/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

/-! Small list/prefix adapters used below. -/

omit [DecidableEq Label] in
theorem ps_eq_of_prefix {F E : List (PTile Label)} (hpre : F <+: E) {i : ℕ}
    (hi : i < F.length) :
    ps E i = ps F i := by
  obtain ⟨T, hT⟩ := hpre
  rw [← hT]
  exact SKey.ps_prefix hi

omit [DecidableEq Label] in
theorem mid2_eq_of_prefix {F E : List (PTile Label)} (hpre : F <+: E) {i : ℕ}
    (hi : i + 1 < F.length) :
    mid2 E i = mid2 F i := by
  obtain ⟨T, hT⟩ := hpre
  rw [← hT]
  exact SKey.mid2_prefix hi

/-- The record prefix agrees positionwise with `P` through `k+1`; the endpoint uses `D₀`. -/
theorem rec_ps_le_succ {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k + 1) :
    ps (Epre R) i = ps P i := by
  by_cases hik : i ≤ R.k
  · simpa [Epre] using SPrep.rec_ps_le R hik
  · have hieq : i = R.k + 1 := by omega
    subst i
    simpa [Epre] using SPrep.rec_ps_succ R hD2

/-- A glue of the record prefix at an index at most `k` is the corresponding glue of `P`. -/
theorem rec_mid2_le_cut {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k) :
    mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [rec_ps_le_succ R hD2 (i := i) (by omega),
    rec_ps_le_succ R hD2 (i := i + 1) (by omega)]

/-- The common prefix hypotheses in `SCommon` identify the whole glue at every `p ≤ k`. -/
theorem common_mid2 {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P} {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y) {p : ℕ} (hp : p ≤ R.k) :
    mid2 Y p = mid2 P p := by
  have hp0 : ps Y p = ps P p := by
    simpa [ps] using congrArg Prod.fst (hc.pre p hp)
  have hp1 : ps Y (p + 1) = ps P (p + 1) := by
    by_cases hpk : p < R.k
    · simpa [ps] using congrArg Prod.fst (hc.pre (p + 1) (by omega))
    · have hpeq : p = R.k := by omega
      subst p
      exact hc.succ.trans (SPrep.rec_D0 R)
  unfold mid2
  rw [hp0, hp1]

/-- A lowest glue of `P` at an index `p ≤ k` is also the lowest glue of `Y` on that line. -/
theorem common_visibleGlueOn {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P} {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y) {s p : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ tdep R) (hp : p ≤ R.k)
    (hpP : VisibleGlueOn P (lam2 (ell2 S m) R.s s) p)
    (hyP : y (ell2 S m) P s = ((mid2 P p 1 : ℤ) : WithTop ℤ)) :
    VisibleGlueOn Y (lam2 (ell2 S m) R.s s) p := by
  have hmid := common_mid2 hc hp
  have hpY : p + 1 < Y.length := by
    have hk : R.k + 1 < Y.length := hc.vis.1
    omega
  have hline : mid2 Y p 0 = lam2 (ell2 S m) R.s s := by
    rw [congrFun hmid 0]
    exact hpP.2.1
  have hepsY : eps (ell2 S m) Y = R.s :=
    hc.yclass.1.trans (SPrep.rec_eps R)
  have hclass := hc.yclass.2 s hs1 hst
  have hyP' := hyP
  unfold Profile.y at hclass hyP'
  rw [hepsY, SPrep.rec_eps R] at hclass
  rw [SPrep.rec_eps R] at hyP'
  have hyY : yOn Y (lam2 (ell2 S m) R.s s) =
      ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by
    calc
      yOn Y (lam2 (ell2 S m) R.s s) =
          yOn P (lam2 (ell2 S m) R.s s) := hclass
      _ = ((mid2 P p 1 : ℤ) : WithTop ℤ) := hyP'
      _ = ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by
        rw [congrFun hmid 1]
  exact SKey.glueOn_of_yOn hpY hline hyY

omit [DecidableEq Label] in
/-- Every glue of a splice is either a prefix glue or a suffix glue; transfer a weak
lower-height bound across that dichotomy. -/
theorem splice_glue_le {F Y : List (PTile Label)} {v b : ℕ} {X c : ℤ}
    (hv : v < F.length) (hpos : ps Y b = ps F v)
    (hF : ∀ j, j + 1 < F.length → mid2 F j 0 = X → c ≤ mid2 F j 1)
    (hY : ∀ j, b ≤ j → j + 1 < Y.length → mid2 Y j 0 = X → c ≤ mid2 Y j 1) :
    ∀ j, j + 1 < (DSplice.splice F Y v b).length →
      mid2 (DSplice.splice F Y v b) j 0 = X →
      c ≤ mid2 (DSplice.splice F Y v b) j 1 := by
  intro j hj hline
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt F Y v b j hv hjv
    rw [hm] at hline ⊢
    exact hF j (by omega) hline
  · have hvj : v ≤ j := by omega
    have hlen := DSplice.length_splice F Y v b hv
    have hjY : b + (j - v) + 1 < Y.length := by omega
    have hm := DSplice.mid2_splice_ge F Y v b j hv hpos.symm hvj
    rw [hm] at hline ⊢
    exact hY (b + (j - v)) (by omega) hjY hline

omit [DecidableEq Label] in
/-- Strict version of `splice_glue_le`. -/
theorem splice_glue_lt {F Y : List (PTile Label)} {v b : ℕ} {X c : ℤ}
    (hv : v < F.length) (hpos : ps Y b = ps F v)
    (hF : ∀ j, j + 1 < F.length → mid2 F j 0 = X → c < mid2 F j 1)
    (hY : ∀ j, b ≤ j → j + 1 < Y.length → mid2 Y j 0 = X → c < mid2 Y j 1) :
    ∀ j, j + 1 < (DSplice.splice F Y v b).length →
      mid2 (DSplice.splice F Y v b) j 0 = X →
      c < mid2 (DSplice.splice F Y v b) j 1 := by
  intro j hj hline
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt F Y v b j hv hjv
    rw [hm] at hline ⊢
    exact hF j (by omega) hline
  · have hvj : v ≤ j := by omega
    have hlen := DSplice.length_splice F Y v b hv
    have hjY : b + (j - v) + 1 < Y.length := by omega
    have hm := DSplice.mid2_splice_ge F Y v b j hv hpos.symm hvj
    rw [hm] at hline ⊢
    exact hY (b + (j - v)) (by omega) hjY hline

/-- The stopped replay has already passed the native prefix `P[0..k]`. -/
theorem stop_ge_cut {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P} {Y : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y) :
    R.k + 1 ≤ (replayed α (Epre R)).length := by
  classical
  obtain ⟨c, hcdef⟩ : ∃ c, c = (replayed α (Epre R)).length := ⟨_, rfl⟩
  rw [← hcdef]
  have hstop : c < (Epre R).length := by
    rw [hcdef]
    exact hc.stop
  by_contra h
  have hck : c ≤ R.k := by omega
  have hcY : c < Y.length := by
    have hk : R.k + 1 < Y.length := hc.vis.1
    omega
  obtain ⟨t, ht0, hne0⟩ := replayed_stop α (Epre R) hc.stop
  have ht : α (ps (Epre R) c) = some t := by
    rw [hcdef]
    unfold ps tl
    rw [List.getD_eq_getElem _ _ hc.stop]
    exact ht0
  have hne : t ≠ (tl (Epre R) c).2 := by
    rw [hcdef]
    unfold tl
    rw [List.getD_eq_getElem _ _ hc.stop]
    exact hne0
  have htl : tl Y c = tl (Epre R) c := by
    calc
      tl Y c = tl P c := hc.pre c hck
      _ = tl (Epre R) c := by
        simpa [Epre] using (SPrep.rec_tl_le R hck).symm
  apply hc.live.2
  refine ⟨tl Y c, SP.tl_mem hcY, t, ?_, ?_⟩
  · change α (ps Y c) = some t
    have hps : ps Y c = ps (Epre R) c := by
      simpa [ps] using congrArg Prod.fst htl
    rw [hps]
    exact ht
  · simpa [htl] using hne

/-! ## Lemma S, line-entry case (2) -/

theorem line_case2 {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    {R : Record S m P} {Y : List (PTile Label)} {P' : List (PTile Label)}
    {R' : Record S m P'} {F' : List (PTile Label)} {s1 : ℕ}
    (hc : SCommon S m α w tie L P R Y)
    (he : SEarlier S m α (Epre R) R' F')
    (hl : LineEntry R R' s1) (hd : Case2Data R F' Y s1) : False := by
  classical
  unfold LineEntry at hl
  unfold Case2Data at hd
  obtain ⟨hs1, hsRt, hsR't, hsign, hbefore, hentry⟩ := hl
  obtain ⟨b, v, hv, hb, hpos, hdisj, p, hpk, hpP, hpb⟩ := hd

  have hFlen : F'.length ≤ (Epre R').length := he.pre.length_le
  have hFne : F' ≠ [] := by
    intro hnil
    have hlen := he.len
    rw [hnil] at hlen
    simp at hlen
  have hFgrows : GrowsFrom S S.seedState F' :=
    SKey.grows_prefix (SPrep.rec_grows R') he.pre hFne
  have hFlow : NowhereHSuccessful m F' :=
    SKey.low_prefix R'.low he.pre
  have hdisj' : ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F' a := by
    intro y a hy hyY hav
    exact hdisj y a hy hyY (by omega)
  have hQlive : DSplice.splice F' Y v b ∈ MinDepth.Live S m α := by
    simpa [DSplice.splice] using
      (SKey.splice_live hFgrows hFlow he.inα hc.live hv hb hpos hdisj')
  have hQpath : IsPath S (DSplice.splice F' Y v b) := hQlive.1.1.1

  have hstopge := stop_ge_cut hc
  have hlenR : (Epre R).length = R.k + 1 + (R.D.length - 1) := by
    simpa [Epre] using SPrep.rec_len R
  have hD2 : 2 ≤ R.D.length := by
    have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
    omega

  have hlenR' : (Epre R').length = R'.k + 1 + (R'.D.length - 1) := by
    simpa [Epre] using SPrep.rec_len R'
  have hD2' : 2 ≤ R'.D.length := by
    have hkE : R'.k + 1 < (Epre R').length := (SPrep.rec_visE R').1
    omega

  have hline_eq (s : ℕ) (hs : 1 ≤ s) (hss : s ≤ s1) :
      lam2 (ell2 S m) R'.s s = lam2 (ell2 S m) R.s s := by
    by_cases hsone : s = 1
    · subst s
      simp [Profile.lam2_one]
    · have hs12 : 2 ≤ s1 := by omega
      rw [hsign hs12]

  obtain ⟨p0, hp0k, hp0P, hp0E, hp0dir, hpafter, hyRs1⟩ :=
    SPrep.rec_line R hc.below hD2 hs1 hsRt
  have hp0eq : p0 = p :=
    SPrep.lowest_unique (SPrep.rec_hsucc R).1.1 hp0P hpP
  subst p0

  /- Every profile line up to `s1` is weakly raised by the splice. -/
  have hQlower : ∀ s, 1 ≤ s → s ≤ s1 →
      y (ell2 S m) P s ≤
        yOn (DSplice.splice F' Y v b) (lam2 (ell2 S m) R.s s) := by
    intro s hs hss
    have hstR : s ≤ tdep R := by omega
    have hstR' : s ≤ tdep R' := by omega
    obtain ⟨g, hgk, hgP, hgE, hgdir, hgafter, hyg⟩ :=
      SPrep.rec_line R hc.below hD2 hs hstR
    obtain ⟨g', hg'k, hg'P, hg'E, hg'dir, hg'after, hyg'⟩ :=
      SPrep.rec_line R' hc.below hD2' hs hstR'
    have hlines := hline_eq s hs hss
    have hbase : ((mid2 P g 1 : ℤ) : WithTop ℤ) ≤
        ((mid2 P' g' 1 : ℤ) : WithTop ℤ) := by
      by_cases hlast : s = s1
      · subst s
        have hh := hentry
        rw [hyg, hyg'] at hh
        exact le_of_lt hh
      · have hh := hbefore s hs (by omega)
        rw [hyg', hyg] at hh
        exact le_of_eq hh.symm
    have hFbound : ∀ j, j + 1 < F'.length →
        mid2 F' j 0 = lam2 (ell2 S m) R.s s →
        mid2 P g 1 ≤ mid2 F' j 1 := by
      intro j hj hjline
      have hm := mid2_eq_of_prefix he.pre hj
      have hjE : j + 1 < (Epre R').length := by omega
      have hjlineE : mid2 (Epre R') j 0 = lam2 (ell2 S m) R'.s s := by
        calc
          mid2 (Epre R') j 0 = mid2 F' j 0 := congrFun hm 0
          _ = lam2 (ell2 S m) R.s s := hjline
          _ = lam2 (ell2 S m) R'.s s := hlines.symm
      have hlow := SPrep.lowest_le hg'E hjE hjlineE
      have hrecg' := rec_mid2_le_cut R' hD2' hg'k
      have hlowP' : mid2 P' g' 1 ≤ mid2 (Epre R') j 1 := by
        rw [← (congrFun hrecg' 1)]
        exact hlow
      have hco : ((mid2 P g 1 : ℤ) : WithTop ℤ) ≤
          ((mid2 (Epre R') j 1 : ℤ) : WithTop ℤ) :=
        hbase.trans (WithTop.coe_le_coe.2 hlowP')
      rw [congrFun hm 1] at hco
      exact WithTop.coe_le_coe.1 hco
    have hepsY : eps (ell2 S m) Y = R.s :=
      hc.yclass.1.trans (SPrep.rec_eps R)
    have hYbound : ∀ j, b ≤ j → j + 1 < Y.length →
        mid2 Y j 0 = lam2 (ell2 S m) R.s s →
        mid2 P g 1 ≤ mid2 Y j 1 := by
      intro j hbj hj hjline
      have hle := SKey.yOn_le_glue hj hjline
      have hclass := hc.yclass.2 s hs hstR
      have hyPline := hyg
      unfold Profile.y at hclass hyPline
      rw [hepsY, SPrep.rec_eps R] at hclass
      rw [SPrep.rec_eps R] at hyPline
      have hyEq : yOn Y (lam2 (ell2 S m) R.s s) =
          ((mid2 P g 1 : ℤ) : WithTop ℤ) := hclass.trans hyPline
      rw [hyEq] at hle
      exact WithTop.coe_le_coe.1 hle
    rw [hyg]
    exact SKey.le_yOn
      (splice_glue_le hv hpos hFbound hYbound)

  /- On the distinguished line `s1`, both halves of the splice are strictly above
  `P`'s minimum. -/
  obtain ⟨g', hg'k, hg'P, hg'E, hg'dir, hg'after, hyR's1⟩ :=
    SPrep.rec_line R' hc.below hD2' hs1 hsR't
  have hlines1 := hline_eq s1 hs1 le_rfl
  have hbaseStrict : ((mid2 P p 1 : ℤ) : WithTop ℤ) <
      ((mid2 P' g' 1 : ℤ) : WithTop ℤ) := by
    have hh := hentry
    rw [hyRs1, hyR's1] at hh
    exact hh
  have hFstrict : ∀ j, j + 1 < F'.length →
      mid2 F' j 0 = lam2 (ell2 S m) R.s s1 →
      mid2 P p 1 < mid2 F' j 1 := by
    intro j hj hjline
    have hm := mid2_eq_of_prefix he.pre hj
    have hjE : j + 1 < (Epre R').length := by omega
    have hjlineE : mid2 (Epre R') j 0 = lam2 (ell2 S m) R'.s s1 := by
      calc
        mid2 (Epre R') j 0 = mid2 F' j 0 := congrFun hm 0
        _ = lam2 (ell2 S m) R.s s1 := hjline
        _ = lam2 (ell2 S m) R'.s s1 := hlines1.symm
    have hlow := SPrep.lowest_le hg'E hjE hjlineE
    have hrecg' := rec_mid2_le_cut R' hD2' hg'k
    have hlowP' : mid2 P' g' 1 ≤ mid2 (Epre R') j 1 := by
      rw [← (congrFun hrecg' 1)]
      exact hlow
    have hco : ((mid2 P p 1 : ℤ) : WithTop ℤ) <
        ((mid2 (Epre R') j 1 : ℤ) : WithTop ℤ) :=
      lt_of_lt_of_le hbaseStrict (WithTop.coe_le_coe.2 hlowP')
    rw [congrFun hm 1] at hco
    exact WithTop.coe_lt_coe.1 hco
  have hpY := common_visibleGlueOn hc hs1 hsRt hpk hpP hyRs1
  have hcommonp := common_mid2 hc hpk
  have hYstrict : ∀ j, b ≤ j → j + 1 < Y.length →
      mid2 Y j 0 = lam2 (ell2 S m) R.s s1 →
      mid2 P p 1 < mid2 Y j 1 := by
    intro j hbj hj hjline
    have hlt := SPrep.lowest_lt hc.live.1.1.1 hpY hj hjline (by omega)
    rw [congrFun hcommonp 1] at hlt
    exact hlt
  have hQstrict : y (ell2 S m) P s1 <
      yOn (DSplice.splice F' Y v b) (lam2 (ell2 S m) R.s s1) := by
    rw [hyRs1]
    exact SKey.lt_yOn
      (splice_glue_lt hv hpos hFstrict hYstrict)

  /- First key entry: if it is already strict, the first-live property is contradicted. -/
  have hle1 : y (ell2 S m) P 1 ≤
      y (ell2 S m) (DSplice.splice F' Y v b) 1 := by
    have h := hQlower 1 le_rfl (by omega)
    simpa only [Profile.y_one, Profile.lam2_one] using h
  rcases lt_or_eq_of_le hle1 with hlt1 | heq1
  · have hkey := SKey.keyBefore_of_profile
      (x2 := ell2 S m) (P := P) (L := L) (Q := DSplice.splice F' Y v b)
      hc.tw hc.inclass (r := 1) le_rfl (by omega)
      (fun s hs hsr => by omega) (fun hr => by omega) hlt1
    exact SKey.not_live hc.first hQlive hkey
  · /- Equality on `l` forces `s1 ≥ 2`, hence the two records have the same sign. -/
    have hs12 : 2 ≤ s1 := by
      by_contra h
      have hs1eq : s1 = 1 := by omega
      subst s1
      have hlt1' : y (ell2 S m) P 1 <
          y (ell2 S m) (DSplice.splice F' Y v b) 1 := by
        simpa only [Profile.y_one, Profile.lam2_one] using hQstrict
      exact (ne_of_lt hlt1') heq1

    obtain ⟨p1, hp1k, hp1P, hp1E, hp1dir, hp1after, hyR1⟩ :=
      SPrep.rec_line R hc.below hD2 (s := 1) le_rfl (show 1 ≤ tdep R by omega)
    obtain ⟨p1', hp1'k, hp1'P, hp1'E, hp1'dir, hp1'after, hyR'1⟩ :=
      SPrep.rec_line R' hc.below hD2' (s := 1) le_rfl (show 1 ≤ tdep R' by omega)
    have hp1Px : VisibleGlueOn P (ell2 S m) p1 := by
      simpa only [Profile.lam2_one] using hp1P
    have hp1'Ex : VisibleGlueOn (Epre R') (ell2 S m) p1' := by
      simpa only [Profile.lam2_one, Epre] using hp1'E
    have hp1p : p1 < p := hpafter p1 hp1Px hs12
    have hp1Y := common_visibleGlueOn hc le_rfl (by omega) hp1k hp1P hyR1

    have hyQ1On : yOn (DSplice.splice F' Y v b) (ell2 S m) =
        ((mid2 P p1 1 : ℤ) : WithTop ℤ) := by
      calc
        yOn (DSplice.splice F' Y v b) (ell2 S m) =
            y (ell2 S m) (DSplice.splice F' Y v b) 1 :=
          (Profile.y_one (ell2 S m) (DSplice.splice F' Y v b)).symm
        _ = y (ell2 S m) P 1 := heq1.symm
        _ = ((mid2 P p1 1 : ℤ) : WithTop ℤ) := hyR1
    have hneTop : yOn (DSplice.splice F' Y v b) (ell2 S m) ≠ ⊤ := by
      rw [hyQ1On]
      exact WithTop.coe_ne_top
    obtain ⟨q, hq⟩ := (Profile.yOn_ne_top_iff).1 hneTop
    have hqheight : mid2 (DSplice.splice F' Y v b) q 1 = mid2 P p1 1 := by
      exact WithTop.coe_eq_coe.mp
        ((Profile.yOn_eq hq).symm.trans hyQ1On)

    /- A lowest `l`-glue of the splice cannot be the seam or a suffix glue: all suffix
    indices are after `p1` in `Y` and are therefore strictly higher. -/
    have hqv : q < v := by
      by_contra h
      have hvq : v ≤ q := by omega
      have hlenQ := DSplice.length_splice F' Y v b hv
      have hqg := hq.1
      change q + 1 < (DSplice.splice F' Y v b).length at hqg
      have hYlen : b + (q - v) + 1 < Y.length := by omega
      have hm := DSplice.mid2_splice_ge F' Y v b q hv hpos.symm hvq
      have hlineY : mid2 Y (b + (q - v)) 0 = ell2 S m := by
        calc
          mid2 Y (b + (q - v)) 0 =
              mid2 (DSplice.splice F' Y v b) q 0 := (congrFun hm 0).symm
          _ = ell2 S m := hq.2.1
      have hltY := SPrep.lowest_lt hc.live.1.1.1 hp1Y hYlen (by rw [Profile.lam2_one]; exact hlineY)
          (by omega)
      have hmidp1 := common_mid2 hc hp1k
      have hltQ : mid2 P p1 1 < mid2 (DSplice.splice F' Y v b) q 1 := by
        calc
          mid2 P p1 1 = mid2 Y p1 1 := (congrFun hmidp1 1).symm
          _ < mid2 Y (b + (q - v)) 1 := hltY
          _ = mid2 (DSplice.splice F' Y v b) q 1 := (congrFun hm 1).symm
      omega

    have hprof1 := hbefore 1 le_rfl (by omega)
    have hheightEq : mid2 P' p1' 1 = mid2 P p1 1 := by
      rw [hyR'1, hyR1] at hprof1
      exact WithTop.coe_eq_coe.mp hprof1
    have hqF : q + 1 < F'.length := by omega
    have hqE : q + 1 < (Epre R').length := by omega
    have hmQF := DSplice.mid2_splice_lt F' Y v b q hv hqv
    have hmEF := mid2_eq_of_prefix he.pre hqF
    have hqE0 : mid2 (Epre R') q 0 = ell2 S m := by
      calc
        mid2 (Epre R') q 0 = mid2 F' q 0 := congrFun hmEF 0
        _ = mid2 (DSplice.splice F' Y v b) q 0 := (congrFun hmQF 0).symm
        _ = ell2 S m := hq.2.1
    have hqE1 : mid2 (Epre R') q 1 = mid2 P' p1' 1 := by
      calc
        mid2 (Epre R') q 1 = mid2 F' q 1 := congrFun hmEF 1
        _ = mid2 (DSplice.splice F' Y v b) q 1 := (congrFun hmQF 1).symm
        _ = mid2 P p1 1 := hqheight
        _ = mid2 P' p1' 1 := hheightEq.symm
    have hp1'mid := rec_mid2_le_cut R' hD2' hp1'k
    have hqE1' : mid2 (Epre R') q 1 = mid2 (Epre R') p1' 1 :=
      hqE1.trans (congrFun hp1'mid 1).symm
    have hqeq : q = p1' :=
      SPrep.glue_eq (SPrep.rec_path R') hqE hp1'Ex.1
        (hqE0.trans hp1'Ex.2.1.symm) hqE1'
    subst q

    have hQps0 : ps (DSplice.splice F' Y v b) p1' = ps P' p1' := by
      calc
        ps (DSplice.splice F' Y v b) p1' = ps F' p1' :=
          DLastContact.ps_splice_le F' Y v b p1' hv (by omega)
        _ = ps (Epre R') p1' := (ps_eq_of_prefix he.pre (by omega)).symm
        _ = ps P' p1' := rec_ps_le_succ R' hD2' (by omega)
    have hQps1 : ps (DSplice.splice F' Y v b) (p1' + 1) = ps P' (p1' + 1) := by
      calc
        ps (DSplice.splice F' Y v b) (p1' + 1) = ps F' (p1' + 1) :=
          DLastContact.ps_splice_le F' Y v b (p1' + 1) hv (by omega)
        _ = ps (Epre R') (p1' + 1) := (ps_eq_of_prefix he.pre (by omega)).symm
        _ = ps P' (p1' + 1) := rec_ps_le_succ R' hD2' (by omega)
    have hdirQ : OutputDir (DSplice.splice F' Y v b) p1' R'.s.dir := by
      refine ⟨hq.1, ?_⟩
      rw [hQps1, hQps0]
      exact hp1'dir.2
    have hepsQ' : eps (ell2 S m) (DSplice.splice F' Y v b) = R'.s :=
      SPrep.eps_eq_of hQpath hq hdirQ
    have hepsQ : eps (ell2 S m) (DSplice.splice F' Y v b) = R.s :=
      hepsQ'.trans (hsign hs12)
    have hepsQP : eps (ell2 S m) (DSplice.splice F' Y v b) = eps (ell2 S m) P :=
      hepsQ.trans (SPrep.rec_eps R).symm

    /- Now the profile lines of `Q` and `P` are literally the same. -/
    have hprofLe : ∀ s, 1 ≤ s → s ≤ s1 →
        y (ell2 S m) P s ≤ y (ell2 S m) (DSplice.splice F' Y v b) s := by
      intro s hs hss
      have h := hQlower s hs hss
      simpa only [Profile.y, SPrep.rec_eps R, hepsQ] using h
    have hprofStrict : y (ell2 S m) P s1 <
        y (ell2 S m) (DSplice.splice F' Y v b) s1 := by
      simpa only [Profile.y, SPrep.rec_eps R, hepsQ] using hQstrict

    /- Choose the first strict profile coordinate.  Weak monotonicity makes every
    preceding coordinate equal. -/
    have hex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ s1 ∧
        y (ell2 S m) P r < y (ell2 S m) (DSplice.splice F' Y v b) r :=
      ⟨s1, hs1, le_rfl, hprofStrict⟩
    obtain ⟨r, hrdef⟩ : ∃ r, r = Nat.find hex := ⟨_, rfl⟩
    have hr := Nat.find_spec hex
    rw [← hrdef] at hr
    have hmin : ∀ s, s < r →
        ¬ (1 ≤ s ∧ s ≤ s1 ∧
          y (ell2 S m) P s < y (ell2 S m) (DSplice.splice F' Y v b) s) := by
      intro s hsr
      rw [hrdef] at hsr
      exact Nat.find_min hex hsr
    have heqBefore : ∀ s, 1 ≤ s → s < r →
        y (ell2 S m) (DSplice.splice F' Y v b) s = y (ell2 S m) P s := by
      intro s hs hsr
      have hss : s ≤ s1 := by omega
      have hle := hprofLe s hs hss
      have hrev : y (ell2 S m) (DSplice.splice F' Y v b) s ≤
          y (ell2 S m) P s := by
        apply not_lt.mp
        intro hlt
        exact hmin s hsr ⟨hs, hss, hlt⟩
      exact le_antisymm hrev hle
    have hkey := SKey.keyBefore_of_profile
      (x2 := ell2 S m) (P := P) (L := L) (Q := DSplice.splice F' Y v b)
      hc.tw hc.inclass (r := r) hr.1 (by omega) heqBefore
      (fun _ => hepsQP) hr.2.2
    exact SKey.not_live hc.first hQlive hkey

end MW17.LemmaS
