/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.StopGeo
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Lemma S: line-entry setup and last contact

Lemma S is an internal lemma of the Section 6 argument for MW17 Theorem 6.1 (not printed in MW17).  This file
proves `MW17.LemmaS.line_setup`: the line entry (i)-(iv) of (S-ii), which builds the low closed return graph,
applies `StopGeo.stop_geo`, and exposes the two possible last-contact outcomes.  The file is complete: no
`sorry`, no `admit`, no `native_decide`, no new axiom.
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.Curve

variable {Label : Type*} [DecidableEq Label]

/-- Vertices allowed in the auxiliary return graph: seed cells, cells of `F`,
and the prefix `P[0..p]`. -/
private def setupV (S : System 2 Label) (F P : List (PTile Label)) (p : ℕ) :
    Set MW17.Pos :=
  {x | S.seed x ≠ none ∨
    (∃ a, a < F.length ∧ ps F a = x) ∨
    ∃ a, a ≤ p ∧ ps P a = x}

/-- The auxiliary return relation.  Besides adjacency and membership in the
allowed vertex set, an edge carries the strict ray inequality required by
`StopGeo.stop_geo`.  Thus no unrelated adjacent pair in the union is admitted. -/
private def setupRel (S : System 2 Label) (F P : List (PTile Label)) (p : ℕ) :
    MW17.Pos → MW17.Pos → Prop :=
  fun x y =>
    Curve.Nbr x y ∧
    x ∈ setupV S F P p ∧
    y ∈ setupV S F P p ∧
    (x 0 + y 0 = mid2 P p 0 → mid2 P p 1 < x 1 + y 1)

private theorem setupRel_symm {S : System 2 Label} {F P : List (PTile Label)}
    {p : ℕ} {x y : MW17.Pos} (h : setupRel S F P p x y) :
    setupRel S F P p y x := by
  rcases h with ⟨hxy, hx, hy, hray⟩
  refine ⟨hxy.symm, hy, hx, ?_⟩
  intro hline
  have h := hray (by rw [add_comm]; exact hline)
  rw [add_comm]; exact h

/-- A sequence of certified edges gives reflexive-transitive reachability
between any two ordered indices. -/
private theorem rtg_segment {β : Type*} {Rr : β → β → Prop} (f : ℕ → β)
    {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → Rr (f i) (f (i + 1))) :
    Relation.ReflTransGen Rr (f a) (f b) := by
  induction b generalizing a with
  | zero =>
      have ha : a = 0 := by omega
      subst a
      exact Relation.ReflTransGen.refl
  | succ b ih =>
      by_cases habEq : a = b + 1
      · subst a
        exact Relation.ReflTransGen.refl
      · have hab' : a ≤ b := by omega
        have hpre : Relation.ReflTransGen Rr (f a) (f b) :=
          ih (a := a) hab' (fun i hai hib => hstep i hai (by omega))
        exact hpre.tail (hstep b hab' (by omega))

private theorem epre_ps_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ} (hi : i ≤ R.k) :
    ps (Epre R) i = ps P i := by
  simpa [Epre] using SPrep.rec_ps_le R hi

private theorem epre_ps_succ_of_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) (hD2 : 2 ≤ R.D.length)
    {i : ℕ} (hi : i ≤ R.k) :
    ps (Epre R) (i + 1) = ps P (i + 1) := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · simpa [Epre] using SPrep.rec_ps_le R (i := i + 1) (by omega)
  · subst i
    simpa [Epre] using SPrep.rec_ps_succ R hD2

private theorem epre_mid2_eq {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) (hD2 : 2 ≤ R.D.length)
    {i : ℕ} (hi : i ≤ R.k) :
    mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [epre_ps_le R hi, epre_ps_succ_of_le R hD2 hi]

private theorem prefix_mid2_eq {F E : List (PTile Label)}
    (hpre : F <+: E) {i : ℕ} (hi : i + 1 < F.length) :
    mid2 E i = mid2 F i := by
  obtain ⟨T, rfl⟩ := hpre
  exact SKey.mid2_prefix hi

/-- R4w plus oddness excludes any adjacent edge with a seed endpoint from the
selected vertical line. -/
private theorem seed_nbr_off_line {S : System 2 Label} {X : ℤ}
    (hodd : X % 2 = 1) (hclear : SeedClearOf S X)
    {q r : MW17.Pos} (hq : S.seed q ≠ none) (hn : Curve.Nbr q r) :
    q 0 + r 0 ≠ X := by
  intro hline
  have hc := hclear q hq
  rw [Curve.nbr_iff] at hn
  rcases hn with h | h | h | h <;> omega

/-- LINE ENTRY (i)--(iv): construct the low closed return graph, apply
`StopGeo.stop_geo`, and expose its two possible last-contact outcomes. -/
theorem line_setup {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P}
    {Y : List (PTile Label)} {P' : List (PTile Label)}
    {R' : Record S m P'} {F' : List (PTile Label)} {s1 : ℕ}
    (hc : SCommon S m α w tie L P R Y)
    (he : SEarlier S m α (Epre R) R' F')
    (hl : LineEntry R R' s1) :
    Case2Data R F' Y s1 ∨ Case1Data R α Y := by
  classical
  rcases hl with ⟨hs1, hsR0, hsR'0, hsides, _hbefore, hstrict⟩
  have hsR : s1 ≤ Profile.depthAt (ell2 S m) R.s (mid2 P R.k 0) := by
    simpa only [tdep] using hsR0
  have hsR' : s1 ≤ Profile.depthAt (ell2 S m) R'.s (mid2 P' R'.k 0) := by
    simpa only [tdep] using hsR'0

  obtain ⟨c, hcdef⟩ :
      ∃ c, c = (replayed α (Epre R)).length := ⟨_, rfl⟩
  have hcstop : c < (Epre R).length := by
    simpa [hcdef] using hc.stop

  /- The replay cannot stop in the common prefix `0..k`. -/
  have hck1 : R.k + 1 ≤ c := by
    by_contra hkc
    have hck : c ≤ R.k := by omega
    have hcY : c < Y.length := by
      have hkY : R.k + 1 < Y.length := hc.vis.1
      omega
    obtain ⟨t, ht, hne⟩ := replayed_stop α (Epre R) hc.stop
    have ht' : α ((Epre R)[c]).1 = some t := by
      simpa [hcdef] using ht
    have hne' : t ≠ ((Epre R)[c]).2 := by
      simpa [hcdef] using hne
    have hEt : tl (Epre R) c = tl P c := by
      simpa [Epre] using SPrep.rec_tl_le R hck
    have hYE : tl Y c = tl (Epre R) c :=
      (hc.pre c hck).trans hEt.symm
    have htl : tl (Epre R) c = (Epre R)[c] := by
      simp [tl, hcstop]
    apply hc.live.2
    refine ⟨tl Y c, SP.tl_mem hcY, t, ?_, ?_⟩
    · change α (tl Y c).1 = some t
      rw [hYE, htl]
      exact ht'
    · intro heq
      apply hne'
      rw [← htl]
      exact heq.trans (congrArg Prod.snd hYE)

  have hD2 : 2 ≤ R.D.length := by
    have hlen : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
    have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
    omega

  have hFlenE : F'.length ≤ (Epre R').length := by
    obtain ⟨T, hT⟩ := he.pre
    rw [← hT]
    simp
  have hD2' : 2 ≤ R'.D.length := by
    have hlen : (Epre R').length = R'.k + 1 + (R'.D.length - 1) := SPrep.rec_len R'
    have hkE : R'.k + 1 < (Epre R').length := (SPrep.rec_visE R').1
    omega

  have hFpos : 0 < F'.length := by have := he.len; omega
  have hFne : F' ≠ [] := List.ne_nil_of_length_pos hFpos
  have hFgrows : GrowsFrom S S.seedState F' :=
    SKey.grows_prefix (SPrep.rec_grows R') he.pre hFne
  have hFlow : NowhereHSuccessful m F' :=
    SKey.low_prefix R'.low he.pre
  have hFpath : IsPath S F' := hFgrows.1

  have hEgrows : GrowsFrom S S.seedState (Epre R) := by
    simpa [Epre] using SPrep.rec_grows R
  have hEpath : IsPath S (Epre R) := hEgrows.1
  have hPhs : HSuccessful S m P := SPrep.rec_hsucc R
  have hPgrows : GrowsFrom S S.seedState P := hPhs.1
  have hPpath : IsPath S P := hPgrows.1
  have hYhs : HSuccessful S m Y := hc.live.1
  have hYgrows : GrowsFrom S S.seedState Y := hYhs.1
  have hYpath : IsPath S Y := hYgrows.1

  /- The lowest selected-line glues of the two records. -/
  obtain ⟨p, hpk, hpP, hpE, hpdir, _hpafter, hyP⟩ :=
    SPrep.rec_line R hc.below hD2 hs1 hsR
  obtain ⟨p', hp'k, _hp'P, hp'E, _hp'dir, _hp'after, hyP'⟩ :=
    SPrep.rec_line R' hc.below hD2' hs1 hsR'

  have hlineEq :
      Profile.lam2 (ell2 S m) R'.s s1 =
        Profile.lam2 (ell2 S m) R.s s1 := by
    by_cases h1 : s1 = 1
    · subst s1
      simp [Profile.lam2]
    · rw [hsides (by omega)]

  have hpE'X :
      VisibleGlueOn (Epre R')
        (Profile.lam2 (ell2 S m) R.s s1) p' := by
    rw [← hlineEq]
    exact hp'E

  have hpp' : mid2 P p 1 < mid2 P' p' 1 := by
    have hh := hstrict
    rw [hyP, hyP'] at hh
    exact WithTop.coe_lt_coe.mp hh

  have hmidE : mid2 (Epre R) p = mid2 P p :=
    epre_mid2_eq R hD2 hpk
  have hmidE' : mid2 (Epre R') p' = mid2 P' p' :=
    epre_mid2_eq R' hD2' hp'k
  have hmidE0 := congrFun hmidE 0
  have hmidE1 := congrFun hmidE 1

  have hEp : ps (Epre R) p = ps P p := epre_ps_le R hpk
  have hEp1 : ps (Epre R) (p + 1) = ps P (p + 1) :=
    epre_ps_succ_of_le R hD2 hpk
  have hYpP : ps Y p = ps P p := by
    simpa [ps] using congrArg (fun z : PTile Label => z.1) (hc.pre p hpk)
  have hYp1P : ps Y (p + 1) = ps P (p + 1) := by
    rcases lt_or_eq_of_le hpk with hlt | heq
    · simpa [ps] using
        congrArg (fun z : PTile Label => z.1) (hc.pre (p + 1) (by omega))
    · subst p
      exact hc.succ.trans (SPrep.rec_D0 R)

  /- Least `u>p` at which `E` meets a cell of `F'`. -/
  obtain ⟨vstop, hvstop, hcell⟩ := he.cell
  have hcellc : ps F' vstop = ps (Epre R) c := by
    simpa [hcdef] using hcell
  have hHitC :
      p < c ∧ ∃ v, v < F'.length ∧ ps (Epre R) c = ps F' v :=
    ⟨by omega, vstop, hvstop, hcellc.symm⟩
  have hex :
      ∃ u, p < u ∧ ∃ v, v < F'.length ∧ ps (Epre R) u = ps F' v :=
    ⟨c, hHitC⟩
  obtain ⟨u, hudef⟩ : ∃ u, u = Nat.find hex := ⟨_, rfl⟩
  have huSpec :
      p < u ∧ ∃ v, v < F'.length ∧ ps (Epre R) u = ps F' v := by
    rw [hudef]
    exact Nat.find_spec hex
  have huMin : ∀ j, j < u →
      ¬(p < j ∧ ∃ v, v < F'.length ∧ ps (Epre R) j = ps F' v) := by
    intro j hju
    rw [hudef] at hju
    exact Nat.find_min hex hju
  have huC : u ≤ c := by
    rw [hudef]
    exact Nat.find_min' hex hHitC
  rcases huSpec with ⟨hpu, vu, hvu, heu⟩

  have hoddLine :
      Profile.lam2 (ell2 S m) R.s s1 % 2 = 1 :=
    SPrep.lam_odd (SPrep.ell2_odd S m) R.s s1
  have hclearLine :
      SeedClearOf S (Profile.lam2 (ell2 S m) R.s s1) :=
    SPrep.rec_clear_line R hs1 hsR

  /- Certified edges of `F'`: their line height is at least the earlier
record's minimum, hence strictly above `P`'s selected minimum. -/
  have hRelF : ∀ a, a + 1 < F'.length →
      setupRel S F' P p (ps F' a) (ps F' (a + 1)) := by
    intro a ha
    refine ⟨nbr_of_isPath hFpath (i := a) ha,
      Or.inr (Or.inl ⟨a, by omega, rfl⟩),
      Or.inr (Or.inl ⟨a + 1, ha, rfl⟩), ?_⟩
    intro hline
    change mid2 F' a 0 = mid2 P p 0 at hline
    change mid2 P p 1 < mid2 F' a 1
    have hFaX :
        mid2 F' a 0 = Profile.lam2 (ell2 S m) R.s s1 :=
      hline.trans hpP.2.1
    have hpref := prefix_mid2_eq he.pre ha
    have hEaX :
        mid2 (Epre R') a 0 = Profile.lam2 (ell2 S m) R.s s1 := by
      rw [hpref]
      exact hFaX
    have haE : a + 1 < (Epre R').length :=
      lt_of_lt_of_le ha hFlenE
    have hlow := SPrep.lowest_le hpE'X haE hEaX
    have hp1 := congrFun hmidE' 1
    have ha1 := congrFun hpref 1
    rw [hp1, ha1] at hlow
    exact hpp'.trans_le hlow

  /- Certified edges of `P[0..p]`: all edges on the selected line other than
edge `p` are strictly above its unique minimum. -/
  have hRelP : ∀ a, a < p →
      setupRel S F' P p (ps P a) (ps P (a + 1)) := by
    intro a ha
    have haP : a + 1 < P.length := by
      have hkP := SPrep.rec_kP R
      omega
    refine ⟨nbr_of_isPath hPpath (i := a) haP,
      Or.inr (Or.inr ⟨a, by omega, rfl⟩),
      Or.inr (Or.inr ⟨a + 1, by omega, rfl⟩), ?_⟩
    intro hline
    change mid2 P a 0 = mid2 P p 0 at hline
    change mid2 P p 1 < mid2 P a 1
    exact SPrep.lowest_lt hPpath hpP haP
      (hline.trans hpP.2.1) (by omega)

  /- Every adjacent seed edge can be lifted to `setupRel`: R4w makes its ray
condition vacuous. -/
  have hSeedEdge :
      Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support ≤
        setupRel S F' P p := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, hadj⟩
    change S.seed x ≠ none at hx
    change S.seed y ≠ none at hy
    have hn : Curve.Nbr x y :=
      Tile.Geometry.Planar.unitStep_ofPosition_iff.mpr hadj
    refine ⟨hn, Or.inl hx, Or.inl hy, ?_⟩
    intro hline
    exfalso
    exact seed_nbr_off_line hoddLine hclearLine hx hn
      (hline.trans hpP.2.1)

  /- The two seed attachment edges. -/
  obtain ⟨qF, tF, hqF, hintF⟩ := hFgrows.2.2.2.1
  change S.seed qF = some tF at hqF
  have hqFne : S.seed qF ≠ none := by
    rw [hqF]
    simp
  have hAttachF0 : setupRel S F' P p qF (ps F' 0) := by
    have hn : Curve.Nbr qF (ps F' 0) := by
      simpa [ps] using nbr_of_interacts hintF
    refine ⟨hn, Or.inl hqFne,
      Or.inr (Or.inl ⟨0, hFpos, rfl⟩), ?_⟩
    intro hline
    exfalso
    exact seed_nbr_off_line hoddLine hclearLine hqFne hn
      (hline.trans hpP.2.1)

  obtain ⟨qP, tP, hqP, hintP⟩ := hPgrows.2.2.2.1
  change S.seed qP = some tP at hqP
  have hqPne : S.seed qP ≠ none := by
    rw [hqP]
    simp
  have hAttachP : setupRel S F' P p qP (ps P 0) := by
    have hn : Curve.Nbr qP (ps P 0) := by
      simpa [ps] using nbr_of_interacts hintP
    refine ⟨hn, Or.inl hqPne,
      Or.inr (Or.inr ⟨0, Nat.zero_le p, rfl⟩), ?_⟩
    intro hline
    exfalso
    exact seed_nbr_off_line hoddLine hclearLine hqPne hn
      (hline.trans hpP.2.1)

  have hSeedRaw :
      Relation.ReflTransGen
        (Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support)
        qF qP :=
    S.seed_isAssembly.2 hqFne hqPne
  have hSeedConn : Relation.ReflTransGen (setupRel S F' P p) qF qP :=
    Relation.ReflTransGen.mono hSeedEdge qF qP hSeedRaw

  have hFchain :
      Relation.ReflTransGen (setupRel S F' P p) (ps F' 0) (ps F' vu) :=
    rtg_segment (Rr := setupRel S F' P p)
      (a := 0) (b := vu) (fun i => ps F' i) (Nat.zero_le vu) (by
        intro i _ hi
        exact hRelF i (by omega))
  have hFchainRev :
      Relation.ReflTransGen (setupRel S F' P p) (ps F' vu) (ps F' 0) :=
    Tile.Geometry.reflTransGen_symm_of_symm
      (fun {_ _} h => setupRel_symm h) hFchain
  have hPchain :
      Relation.ReflTransGen (setupRel S F' P p) (ps P 0) (ps P p) :=
    rtg_segment (Rr := setupRel S F' P p)
      (a := 0) (b := p) (fun i => ps P i) (Nat.zero_le p) (by
        intro i _ hi
        exact hRelP i hi)

  have hStart :
      Relation.ReflTransGen (setupRel S F' P p)
        (ps (Epre R) u) (ps F' 0) := by
    rw [heu]
    exact hFchainRev
  have hConn1 := hStart.trans
    (Relation.ReflTransGen.single (setupRel_symm hAttachF0))
  have hConn2 := hConn1.trans hSeedConn
  have hConn3 := hConn2.trans (Relation.ReflTransGen.single hAttachP)
  have hConn4 := hConn3.trans hPchain
  have hconn :
      Relation.ReflTransGen (setupRel S F' P p)
        (ps (Epre R) u) (ps (Epre R) p) := by
    rw [hEp]
    exact hConn4

  /- The open E-arc avoids every allowed return-graph vertex. -/
  have hEV : ∀ j, p < j → j < u →
      ps (Epre R) j ∉ setupV S F' P p := by
    intro j hpj hju hV
    change S.seed (ps (Epre R) j) ≠ none ∨
      (∃ a, a < F'.length ∧ ps F' a = ps (Epre R) j) ∨
      ∃ a, a ≤ p ∧ ps P a = ps (Epre R) j at hV
    rcases hV with hseed | hF | hP
    · have hjE : j < (Epre R).length := by omega
      have hvac := hEgrows.2.2.1 (tl (Epre R) j) (SP.tl_mem hjE)
      have hnone : S.seed (ps (Epre R) j) = none := by
        simpa [ps, Tile.ATAM.System.seedState] using hvac
      exact (hseed hnone).elim
    · rcases hF with ⟨a, ha, hpos⟩
      exact (huMin j hju ⟨hpj, a, ha, hpos.symm⟩).elim
    · rcases hP with ⟨a, ha, hpos⟩
      have haK : a ≤ R.k := by omega
      have haE : a < (Epre R).length := by omega
      have hjE : j < (Epre R).length := by omega
      have hEaP := epre_ps_le R haK
      have haeq : ps (Epre R) a = ps (Epre R) j := hEaP.trans hpos
      have := hEpath.2 a j haE hjE haeq
      omega

  /- Height bounds for the E arc and every return-graph vertex. -/
  have hElow := SPrep.grows_low hc.below hEgrows R.low
  have hlowE : ∀ j, p ≤ j → j ≤ u →
      ps (Epre R) j 1 ≤ hHeight m - 1 := by
    intro j _ hju'
    have := hElow j (by omega)
    omega

  have hFlowPos := SPrep.grows_low hc.below hFgrows hFlow
  have hPtop := SPrep.hsucc_top hc.below hPhs
  have hPlast := (SKey.hsucc_last hPhs).2
  have hlowV : ∀ x ∈ setupV S F' P p, x 1 ≤ hHeight m - 1 := by
    intro x hx
    change S.seed x ≠ none ∨
      (∃ a, a < F'.length ∧ ps F' a = x) ∨
      ∃ a, a ≤ p ∧ ps P a = x at hx
    rcases hx with hx | hx | hx
    · have := hc.below x hx
      omega
    · rcases hx with ⟨a, ha, rfl⟩
      have := hFlowPos a ha
      omega
    · rcases hx with ⟨a, ha, rfl⟩
      have htop := hPtop a (by
        have hkP := SPrep.rec_kP R
        omega)
      rw [hPlast] at htop
      omega

  /- Ray inequalities. -/
  have hrayE : ∀ j, p ≤ j → j < u →
      ps (Epre R) j 0 + ps (Epre R) (j + 1) 0 =
        ps (Epre R) p 0 + ps (Epre R) (p + 1) 0 →
      ps (Epre R) p 1 + ps (Epre R) (p + 1) 1 ≤
        ps (Epre R) j 1 + ps (Epre R) (j + 1) 1 := by
    intro j _ hju' hline
    have hjE : j + 1 < (Epre R).length := by omega
    change mid2 (Epre R) j 0 = mid2 (Epre R) p 0 at hline
    have htargetX :
        mid2 (Epre R) p 0 = Profile.lam2 (ell2 S m) R.s s1 :=
      hmidE0.trans hpP.2.1
    have hjX :
        mid2 (Epre R) j 0 = Profile.lam2 (ell2 S m) R.s s1 :=
      hline.trans htargetX
    change mid2 (Epre R) p 1 ≤ mid2 (Epre R) j 1
    exact SPrep.lowest_le hpE hjE hjX

  have hRn : ∀ x y, setupRel S F' P p x y → Curve.Nbr x y := by
    intro x y hxy
    exact hxy.1
  have hRV : ∀ x y, setupRel S F' P p x y →
      x ∈ setupV S F' P p ∧ y ∈ setupV S F' P p := by
    intro x y hxy
    exact ⟨hxy.2.1, hxy.2.2.1⟩
  have hrayR : ∀ x y, setupRel S F' P p x y →
      x 0 + y 0 = ps (Epre R) p 0 + ps (Epre R) (p + 1) 0 →
      ps (Epre R) p 1 + ps (Epre R) (p + 1) 1 < x 1 + y 1 := by
    intro x y hxy hline
    have hr := hxy.2.2.2
    change mid2 (Epre R) p 1 < x 1 + y 1
    rw [hmidE1]
    apply hr
    change x 0 + y 0 = mid2 (Epre R) p 0 at hline
    exact hline.trans hmidE0

  /- Direction and the common initial edge of Y. -/
  have hcoords := SPrep.outputDir_coords hpdir
  have hdir :
      ps (Epre R) (p + 1) 0 =
        ps (Epre R) p 0 + Profile.sign R.s := by
    rw [hEp1, hEp]
    exact hcoords.1
  have hhor : ps (Epre R) (p + 1) 1 = ps (Epre R) p 1 := by
    rw [hEp1, hEp]
    exact hcoords.2
  have hsign_all : ∀ e : Side,
      Profile.sign e = 1 ∨ Profile.sign e = -1 := by
    intro e
    cases e <;> simp [Profile.sign]
  have hsign := hsign_all R.s
  have hfe : ps Y p = ps (Epre R) p := hYpP.trans hEp.symm
  have hfe1 : ps Y (p + 1) = ps (Epre R) (p + 1) :=
    hYp1P.trans hEp1.symm

  /- The h-successful tail. -/
  have hYlast := SKey.hsucc_last hYhs
  have hpn : p + 1 ≤ Y.length - 1 := by
    have hkY : R.k + 1 < Y.length := hc.vis.1
    omega
  have hstep : ∀ j < Y.length - 1, Curve.Nbr (ps Y j) (ps Y (j + 1)) := by
    intro j hj
    exact nbr_of_isPath hYpath (i := j) (by omega)
  have hfinj : ∀ i ≤ Y.length - 1, ∀ j ≤ Y.length - 1,
      ps Y i = ps Y j → i = j := by
    intro i hi j hj hij
    exact hYpath.2 i j (by omega) (by omega) hij
  have hhigh : hHeight m ≤ ps Y (Y.length - 1) 1 := by
    rw [hYlast.2]

  obtain ⟨j, hjp, hjn, hafter, hcase⟩ :=
    MW17.StopGeo.stop_geo
      (fun i => ps (Epre R) i) (p := p) (u := u) hpu
      (fun j hjp' hju' =>
        nbr_of_isPath hEpath (i := j) (by omega))
      (fun i _ hi j _ hj hij => hEpath.2 i j (by omega) (by omega) hij)
      (setupV S F' P p) (setupRel S F' P p)
      hRn hRV hconn hEV
      (hHeight m) hlowE hlowV
      (σ := Profile.sign R.s) hsign hdir hhor hrayE hrayR
      (fun i => ps Y i) (Y.length - 1) hpn hfe hfe1 hstep hfinj hhigh

  rcases hcase with hjV | ⟨r, hpr, hru, hjr, hturn⟩
  · /- Case (2): a graph vertex.  Seed and old P-prefix vertices are
    impossible, so this is a cell of F'; take the last such Y-index. -/
    have hjY : j < Y.length := by omega
    change S.seed (ps Y j) ≠ none ∨
      (∃ a, a < F'.length ∧ ps F' a = ps Y j) ∨
      ∃ a, a ≤ p ∧ ps P a = ps Y j at hjV
    rcases hjV with hseed | hF | hP
    · have hvac := hYgrows.2.2.1 (tl Y j) (SP.tl_mem hjY)
      have hnone : S.seed (ps Y j) = none := by
        simpa [ps, Tile.ATAM.System.seedState] using hvac
      exact (hseed hnone).elim
    · rcases hF with ⟨v, hv, hpos⟩
      have hposYF : ps Y j = ps F' v := hpos.symm
      obtain ⟨b, v', hjb, hbY, hv'b, hpos', hlast⟩ :=
        MW17.DLastContact.last_contact_exists
          F' Y (F'.length - 1) j v hjY (by omega) hposYF
      left
      refine ⟨b, v', by omega, hbY, hpos', ?_, p, hpk, hpP, by omega⟩
      intro y a hby hy ha
      exact hlast y a hby hy (by omega)
    · rcases hP with ⟨a, ha, hpos⟩
      have hYaP : ps Y a = ps P a := by
        simpa [ps] using
          congrArg (fun z : PTile Label => z.1) (hc.pre a (by omega))
      have hayj : ps Y a = ps Y j := hYaP.trans hpos
      have haj := hYpath.2 a j (by omega) hjY hayj
      omega
  · /- Case (1): an interior E-vertex, with exactly the no-later-contact and
    turn-side facts required by `Case1Data`. -/
    right
    refine ⟨p, u, r, j, hpk, hpr, hru, ?_, ?_, hjr, ?_, ?_⟩
    · simpa [hcdef] using huC
    · omega
    · intro j' hjj hj' i hip hiu
      exact hafter j' hjj (by omega) i hip hiu
    · simpa using hturn

end MW17.LemmaS
