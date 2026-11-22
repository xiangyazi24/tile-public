/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.DLastContact
import Tile.MW17.Lemmas.Escape
import Tile.MW17.Lemmas.StopGeo
import Tile.MW17.Lemmas.CurveKit
import Tile.MW17.Lemmas.PlanarToolkit
import Tile.MW17.Lemmas.SKey
import Tile.MW17.Lemmas.SPrep
import Tile.MW17.Lemmas.SP
import Tile.MW17.Lemmas.DSplice
import Tile.MW17.Lemmas.ClaimU
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Lemma T: planar escape/contact wrapper

The planar half of Lemma T (an internal lemma of the Section 6 argument for MW17 Theorem 6.1; the
algebraic half is `LemmaT`).  `lemmaT_escape_contact` is the single wrapper that `LemmaT` consumes.
The file is complete: no `sorry`, no `admit`, no `native_decide`, no new axiom.

The type-1 cases use `StopGeo.stop_geo` and `Escape.polygon_escape`.
The type-2 case constructs the three-piece doubled-lattice walk and invokes
`Escape.escape`; no additional planar theorem is introduced.
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk
open MW17 MW17.Profile MW17.LemmaS MW17.Curve MW17.Planar

variable {Label : Type*} [DecidableEq Label]

/-- The full reference word `P[0..k] D`. -/
def TRef {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D

private def Type1Closure {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) : Prop :=
  S.seed (ps R.D (R.D.length - 1)) ≠ none ∨
    ∃ z ∈ P.take (R.k + 1), z.1 = ps R.D (R.D.length - 1)

private def Type2Closure {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) : Prop :=
  2 ≤ R.D.length ∧
    mid2 R.D (R.D.length - 2) 0 = ell2 S m ∧
    ∀ j, HasGlue P j → mid2 P j 0 = ell2 S m →
      mid2 R.D (R.D.length - 2) 1 < mid2 P j 1

private def ContactConclusion {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (X : List (PTile Label)) : Prop :=
  ∃ e a : ℕ,
    a + 2 ≤ R.D.length ∧
    R.k + 1 ≤ e ∧ e + 1 < X.length ∧
    ps X e = ps (Epre R) (R.k + 1 + a) ∧
    (∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
      ps X y' ≠ ps (Epre R) i) ∧
    (tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps (TRef R) (R.k + 1 + a + 1) -
          ps (TRef R) (R.k + 1 + a)) <
      tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
      Profile.sign R.s = 1)

/-! ## List and record accessors -/

omit [DecidableEq Label] in
private theorem tl_take_of_lt (W : List (PTile Label)) {n i : ℕ} (hi : i < n) :
    tl (W.take n) i = tl W i := by
  simp [tl, List.getD, List.getElem?_take_of_lt hi]

private theorem take_dropLast_eq_take {β : Type*} (l : List β) {n : ℕ}
    (h : n < l.length) : l.dropLast.take n = l.take n := by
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

omit [DecidableEq Label] in
private theorem tl_dropLast_of_lt (D : List (PTile Label)) {i : ℕ}
    (hi : i < D.length - 1) : tl D.dropLast i = tl D i := by
  have ht := take_dropLast_eq_take D (n := i + 1) (by omega)
  calc
    tl D.dropLast i = tl (D.dropLast.take (i + 1)) i :=
      (tl_take_of_lt D.dropLast (n := i + 1) (i := i) (by omega)).symm
    _ = tl (D.take (i + 1)) i := by rw [ht]
    _ = tl D i := tl_take_of_lt D (n := i + 1) (i := i) (by omega)

private theorem Epre_len {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R

private theorem rec_D2 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) : 2 ≤ R.D.length := by
  have hv : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
  have hl := Epre_len R
  rw [hl] at hv
  omega

private theorem TRef_length {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    (TRef R).length = R.k + 1 + R.D.length := by
  have hk := SPrep.rec_kP R
  unfold TRef
  simp only [List.length_append, List.length_take]
  rw [Nat.min_eq_left (by omega)]

private theorem TRef_ps_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ} (hi : i ≤ R.k) :
    ps (TRef R) i = ps P i := by
  unfold TRef ps
  rw [ClaimU.tl_take_append_le P R.D (k := R.k) (j := i)
    (by have := SPrep.rec_kP R; omega) hi]

private theorem TRef_ps_D {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a < R.D.length) :
    ps (TRef R) (R.k + 1 + a) = ps R.D a := by
  unfold TRef ps
  rw [ClaimU.tl_take_append_gt P R.D
    (k := R.k) (j := R.k + 1 + a) (by have := SPrep.rec_kP R; omega) (by omega)]
  rw [show R.k + 1 + a - (R.k + 1) = a by omega]

private theorem Epre_ps_le {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ} (hi : i ≤ R.k) :
    ps (Epre R) i = ps P i := by
  simpa [Epre] using SPrep.rec_ps_le R hi

private theorem Epre_ps_D {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {a : ℕ}
    (ha : a < R.D.length - 1) :
    ps (Epre R) (R.k + 1 + a) = ps R.D a := by
  unfold Epre ps
  rw [ClaimU.tl_take_append_gt P R.D.dropLast
    (k := R.k) (j := R.k + 1 + a) (by have := SPrep.rec_kP R; omega) (by omega)]
  rw [show R.k + 1 + a - (R.k + 1) = a by omega,
    tl_dropLast_of_lt R.D ha]

private theorem TRef_Epre_ps {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ}
    (hi : i < (Epre R).length) : ps (TRef R) i = ps (Epre R) i := by
  by_cases hik : i ≤ R.k
  · rw [TRef_ps_le R hik, Epre_ps_le R hik]
  · obtain ⟨a, ha⟩ : ∃ a, i = R.k + 1 + a :=
      ⟨i - (R.k + 1), by omega⟩
    subst i
    have hlen := Epre_len R
    have ha' : a < R.D.length - 1 := by omega
    rw [TRef_ps_D R (by omega), Epre_ps_D R ha']

private theorem TRef_arc_adj {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {q : ℕ}
    (hq0 : R.k ≤ q) (hq1 : q < R.k + R.D.length) :
    Curve.Nbr (ps (TRef R) q) (ps (TRef R) (q + 1)) := by
  rcases R.encl with
    ⟨_hP, _hvis, _hk, _hne, hDpath, _hinv, _hnoback,
      _hgrows, _hD0, hjoin, _hvisE, _hclose⟩
  by_cases hqk : q = R.k
  · subst q
    rw [TRef_ps_le R le_rfl,
      show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D R (by have := rec_D2 R; omega)]
    simpa [ps] using nbr_of_interacts hjoin
  · obtain ⟨a, ha⟩ : ∃ a, q = R.k + 1 + a :=
      ⟨q - (R.k + 1), by omega⟩
    subst q
    have haD : a + 1 < R.D.length := by omega
    rw [TRef_ps_D R (by omega),
      show R.k + 1 + a + 1 = R.k + 1 + (a + 1) by omega,
      TRef_ps_D R haD]
    exact nbr_of_isPath hDpath (i := a) haD

private theorem TRef_arc_inj_of_last_ne {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hlast : ps R.D (R.D.length - 1) ≠ ps P R.k) :
    ∀ i, R.k ≤ i → i ≤ R.k + R.D.length →
      ∀ j, R.k ≤ j → j ≤ R.k + R.D.length →
        ps (TRef R) i = ps (TRef R) j → i = j := by
  intro i hik hiu j hjk hju hij
  have hD2 := rec_D2 R
  have hEpath := SPrep.rec_path R
  rcases R.encl with
    ⟨_hP, _hvis, _hk, _hne, hDpath, _hinv, _hnoback,
      _hgrows, _hD0, _hjoin, _hvisE, _hclose⟩
  by_cases hiLast : i = R.k + R.D.length
  · subst i
    by_cases hjLast : j = R.k + R.D.length
    · exact hjLast.symm
    · have hjlt : j < R.k + R.D.length := by omega
      by_cases hjk0 : j = R.k
      · subst j
        have hmap : ps (TRef R) (R.k + R.D.length) =
            ps R.D (R.D.length - 1) := by
          rw [show R.k + R.D.length =
              R.k + 1 + (R.D.length - 1) by omega,
            TRef_ps_D R (by omega)]
        rw [hmap, TRef_ps_le R le_rfl] at hij
        exact (hlast hij).elim
      · obtain ⟨a, ha⟩ : ∃ a, j = R.k + 1 + a :=
          ⟨j - (R.k + 1), by omega⟩
        subst j
        have haD : a < R.D.length - 1 := by omega
        have hpos : ps R.D (R.D.length - 1) = ps R.D a := by
          simpa only [show R.k + R.D.length =
              R.k + 1 + (R.D.length - 1) by omega,
            TRef_ps_D R (show R.D.length - 1 < R.D.length by omega),
            TRef_ps_D R (show a < R.D.length by omega)] using hij
        have := hDpath.2 (R.D.length - 1) a (by omega) (by omega) hpos
        omega
  · by_cases hjLast : j = R.k + R.D.length
    · subst j
      exact (TRef_arc_inj_of_last_ne R hlast
        (R.k + R.D.length) (by omega) le_rfl i hik hiu hij.symm).symm
    · have hiE : i < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hjE : j < (Epre R).length := by
        rw [Epre_len R]
        omega
      apply hEpath.2 i j hiE hjE
      exact (TRef_Epre_ps R hiE).symm.trans (hij.trans (TRef_Epre_ps R hjE))

/-! ## The common positional last contact -/

private theorem record_last_contact {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k) :
    ∃ e a : ℕ,
      a + 2 ≤ R.D.length ∧
      R.k + 1 ≤ e ∧ e + 1 < X.length ∧
      ps X e = ps (Epre R) (R.k + 1 + a) ∧
      ∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
        ps X y' ≠ ps (Epre R) i := by
  classical
  have hD2 := rec_D2 R
  have hkE : R.k + 1 < (Epre R).length := (SPrep.rec_visE R).1
  have hinit : ps X (R.k + 1) = ps (Epre R) (R.k + 1) := by
    calc
      ps X (R.k + 1) = ps R.D 0 := hsucc
      _ = ps (Epre R) (R.k + 1) :=
        (Epre_ps_D R (a := 0) (by omega)).symm
  obtain ⟨e, b, hke, heX, hb, hcontact, hafter⟩ :=
    DLastContact.last_contact_exists
      (Epre R) X ((Epre R).length - 1) (R.k + 1) (R.k + 1)
      hvis.1 (by omega) hinit
  have hbE : b < (Epre R).length := by omega
  have hbk : R.k + 1 ≤ b := by
    by_contra h
    have hble : b ≤ R.k := by omega
    have hXb : ps X b = ps P b := by
      simpa [ps] using congrArg Prod.fst (hpre b hble)
    have hEb : ps (Epre R) b = ps P b := Epre_ps_le R hble
    have hsame : ps X e = ps X b := hcontact.trans (hEb.trans hXb.symm)
    have := hX.1.1.2 e b heX (by have := hvis.1; omega) hsame
    omega
  have he1 : e + 1 < X.length := by
    by_contra h
    have helast : e + 1 = X.length := by omega
    have heh : ps X e 1 = hHeight m := (hX.2 e heX).2 helast
    have hlow := R.low (tl (Epre R) b) (SP.tl_mem hbE)
    change ps (Epre R) b 1 ≠ hHeight m at hlow
    apply hlow
    rw [← hcontact]
    exact heh
  have haD : b - (R.k + 1) + 2 ≤ R.D.length := by
    have hlen := Epre_len R
    omega
  refine ⟨e, b - (R.k + 1), haD, hke, he1, ?_, ?_⟩
  · simpa [show R.k + 1 + (b - (R.k + 1)) = b by omega] using hcontact
  · intro y i hey hy hi
    exact hafter y i hey hy (by omega)

/-! ## Type-1 return graph -/

private def t1V (S : System 2 Label) (P : List (PTile Label)) (k : ℕ) :
    Set MW17.Pos :=
  {x | S.seed x ≠ none ∨ ∃ a, a ≤ k ∧ ps P a = x}

private def t1Rel (S : System 2 Label) (P : List (PTile Label)) (k : ℕ) :
    MW17.Pos → MW17.Pos → Prop :=
  fun x y =>
    Curve.Nbr x y ∧
    x ∈ t1V S P k ∧ y ∈ t1V S P k ∧
    (x 0 + y 0 = mid2 P k 0 → mid2 P k 1 < x 1 + y 1)

private theorem t1Rel_symm {S : System 2 Label} {P : List (PTile Label)}
    {k : ℕ} {x y : MW17.Pos} (h : t1Rel S P k x y) : t1Rel S P k y x := by
  rcases h with ⟨hn, hx, hy, hr⟩
  refine ⟨hn.symm, hy, hx, ?_⟩
  intro hline
  have h1 := hr (by omega)
  omega

private theorem rtg_segment {β : Type*} {Rr : β → β → Prop} (f : ℕ → β)
    {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ i, a ≤ i → i < b → Rr (f i) (f (i + 1))) :
    Relation.ReflTransGen Rr (f a) (f b) := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact Relation.ReflTransGen.refl
  | succ b ih =>
      by_cases h : a = b + 1
      · subst a
        exact Relation.ReflTransGen.refl
      · have hab' : a ≤ b := by omega
        exact (ih (a := a) hab'
          (fun i hai hib => hstep i hai (by omega))).tail
          (hstep b hab' (by omega))

private theorem rec_clear_cut {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    SeedClearOf S (mid2 P R.k 0) := by
  obtain ⟨s, k, D, vis, encl, low, same, turn, cut, full, clear⟩ := R
  cases s with
  | plus =>
      apply clear
      exact ⟨le_of_lt cut.2, le_rfl⟩
  | minus =>
      apply clear
      exact ⟨le_rfl, le_of_lt cut.2⟩

private theorem seed_nbr_off_line {S : System 2 Label} {X : ℤ}
    (hodd : X % 2 = 1) (hclear : SeedClearOf S X)
    {q r : MW17.Pos} (hq : S.seed q ≠ none) (hn : Curve.Nbr q r) :
    q 0 + r 0 ≠ X := by
  intro hline
  have hc := hclear q hq
  rw [Curve.nbr_iff] at hn
  rcases hn with h | h | h | h <;> omega

private theorem index_of_mem_take {P : List (PTile Label)} {n : ℕ}
    {z : PTile Label} (hz : z ∈ P.take n) :
    ∃ a, a < n ∧ a < P.length ∧ z = tl P a := by
  rw [List.mem_iff_getElem] at hz
  rcases hz with ⟨a, ha, rfl⟩
  have haN : a < n := by
    have : (P.take n).length = min n P.length := List.length_take
    omega
  have haP : a < P.length := by
    have : (P.take n).length = min n P.length := List.length_take
    omega
  refine ⟨a, haN, haP, ?_⟩
  simp [tl, ha, haP]

/-! ## Ordinary type-1 closure: `stop_geo` -/

private theorem type1_stop_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (h1 : Type1Closure R)
    (hlast : ps R.D (R.D.length - 1) ≠ ps P R.k) :
    ContactConclusion R X := by
  classical
  have hD2 := rec_D2 R
  rcases R.encl with
    ⟨hP, _hinc, hkP, hDne, hDpath, _hinv, _hnoback,
      hEgrows0, hD0, hjoin, _hvisE0, _hclose0⟩
  have hEgrows : GrowsFrom S S.seedState (Epre R) := by
    simpa [Epre] using hEgrows0
  have hEpath : IsPath S (Epre R) := hEgrows.1
  have hPpath : IsPath S P := hP.1.1
  have hXpath : IsPath S X := hX.1.1
  have hElow := SPrep.grows_low hbelow hEgrows R.low
  have hPtop := SPrep.hsucc_top hbelow hP
  have hPlast := (SKey.hsucc_last hP).2

  have hcutGlue : VisibleGlueOn P (mid2 P R.k 0) R.k :=
    ClaimU.visibleGlueOn_of_visible R.cut.1.1
  have hoddCut := SPrep.rec_k_odd R
  have hclearCut := rec_clear_cut R

  have hRelP : ∀ a, a < R.k →
      t1Rel S P R.k (ps P a) (ps P (a + 1)) := by
    intro a ha
    have haP : a + 1 < P.length := by omega
    refine ⟨nbr_of_isPath hPpath (i := a) haP,
      Or.inr ⟨a, by omega, rfl⟩,
      Or.inr ⟨a + 1, by omega, rfl⟩, ?_⟩
    intro hline
    change mid2 P a 0 = mid2 P R.k 0 at hline
    change mid2 P R.k 1 < mid2 P a 1
    exact SPrep.lowest_lt hPpath hcutGlue haP hline (by omega)

  have hSeedEdge :
      Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support ≤
        t1Rel S P R.k := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, hadj⟩
    change S.seed x ≠ none at hx
    change S.seed y ≠ none at hy
    have hn := Tile.Geometry.Planar.unitStep_ofPosition_iff.mpr hadj
    refine ⟨hn, Or.inl hx, Or.inl hy, ?_⟩
    intro hline
    exact (seed_nbr_off_line hoddCut hclearCut hx hn hline).elim

  obtain ⟨qP, tP, hqP, hintP⟩ := hP.1.2.2.2.1
  change S.seed qP = some tP at hqP
  have hqPne : S.seed qP ≠ none := by rw [hqP]; simp
  have hAttachP : t1Rel S P R.k qP (ps P 0) := by
    have hn : Curve.Nbr qP (ps P 0) := by
      simpa [ps] using nbr_of_interacts hintP
    refine ⟨hn, Or.inl hqPne, Or.inr ⟨0, Nat.zero_le _, rfl⟩, ?_⟩
    intro hline
    exact (seed_nbr_off_line hoddCut hclearCut hqPne hn hline).elim

  have hPchain0 : Relation.ReflTransGen (t1Rel S P R.k)
      (ps P 0) (ps P R.k) :=
    rtg_segment (Rr := t1Rel S P R.k) (fun i => ps P i)
      (a := 0) (b := R.k) (Nat.zero_le _) (by
        intro i _ hi
        exact hRelP i hi)

  have hconn : Relation.ReflTransGen (t1Rel S P R.k)
      (ps (TRef R) (R.k + R.D.length)) (ps (TRef R) R.k) := by
    have hlastMap : ps (TRef R) (R.k + R.D.length) =
        ps R.D (R.D.length - 1) := by
      rw [show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
        TRef_ps_D R (by omega)]
    rw [hlastMap, TRef_ps_le R le_rfl]
    rcases h1 with hseed | hprefix
    · have hSeedRaw : Relation.ReflTransGen
          (Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent S.seed.support)
          (ps R.D (R.D.length - 1)) qP :=
        S.seed_isAssembly.2 hseed hqPne
      have hSeedConn : Relation.ReflTransGen (t1Rel S P R.k)
          (ps R.D (R.D.length - 1)) qP :=
        Relation.ReflTransGen.mono hSeedEdge (ps R.D (R.D.length - 1)) qP hSeedRaw
      exact ((hSeedConn.trans
        (Relation.ReflTransGen.single hAttachP)).trans hPchain0)
    · rcases hprefix with ⟨z, hz, hzpos⟩
      obtain ⟨a, haK1, haP, hza⟩ := index_of_mem_take hz
      have haK : a ≤ R.k := by omega
      have hstart : ps R.D (R.D.length - 1) = ps P a := by
        rw [← hzpos, hza]
        rfl
      rw [hstart]
      exact rtg_segment (Rr := t1Rel S P R.k) (fun i => ps P i)
        (a := a) (b := R.k) haK (by
          intro i _ hi
          exact hRelP i hi)

  have hEV : ∀ j, R.k < j → j < R.k + R.D.length →
      ps (TRef R) j ∉ t1V S P R.k := by
    intro j hkj hju hV
    have hjE : j < (Epre R).length := by
      rw [Epre_len R]
      omega
    have hmap := TRef_Epre_ps R hjE
    change S.seed (ps (TRef R) j) ≠ none ∨
      ∃ a, a ≤ R.k ∧ ps P a = ps (TRef R) j at hV
    rcases hV with hseed | hpref
    · have hvac := hEgrows.2.2.1 (tl (Epre R) j) (SP.tl_mem hjE)
      have hnone : S.seed (ps (Epre R) j) = none := by
          simpa [ps, Tile.ATAM.System.seedState] using hvac
      rw [hmap] at hseed
      exact (hseed hnone).elim
    · rcases hpref with ⟨a, ha, hpos⟩
      have haE : a < (Epre R).length := by omega
      have haMap := Epre_ps_le R ha
      have heq : ps (Epre R) a = ps (Epre R) j := by
        rw [haMap, ← hmap]
        exact hpos
      have := hEpath.2 a j haE hjE heq
      omega

  have hlowE : ∀ j, R.k ≤ j → j ≤ R.k + R.D.length →
      ps (TRef R) j 1 ≤ hHeight m - 1 := by
    intro j _ hju
    by_cases hlastj : j = R.k + R.D.length
    · subst j
      have hlastMap : ps (TRef R) (R.k + R.D.length) =
          ps R.D (R.D.length - 1) := by
        rw [show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
          TRef_ps_D R (by omega)]
      rw [hlastMap]
      rcases h1 with hseed | hprefix
      · have := hbelow _ hseed
        omega
      · rcases hprefix with ⟨z, hz, hzpos⟩
        obtain ⟨a, haK1, haP, hza⟩ := index_of_mem_take hz
        have htop := hPtop a (by omega)
        rw [hPlast] at htop
        have hpos : ps R.D (R.D.length - 1) = ps P a := by
          rw [← hzpos, hza]
          rfl
        rw [hpos]
        omega
    · have hjE : j < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hh := hElow j hjE
      rw [TRef_Epre_ps R hjE]
      omega

  have hlowV : ∀ x ∈ t1V S P R.k, x 1 ≤ hHeight m - 1 := by
    intro x hx
    change S.seed x ≠ none ∨ ∃ a, a ≤ R.k ∧ ps P a = x at hx
    rcases hx with hx | ⟨a, ha, rfl⟩
    · have := hbelow x hx
      omega
    · have htop := hPtop a (by omega)
      rw [hPlast] at htop
      omega

  have hrayE : ∀ j, R.k ≤ j → j < R.k + R.D.length →
      ps (TRef R) j 0 + ps (TRef R) (j + 1) 0 =
        ps (TRef R) R.k 0 + ps (TRef R) (R.k + 1) 0 →
      ps (TRef R) R.k 1 + ps (TRef R) (R.k + 1) 1 ≤
        ps (TRef R) j 1 + ps (TRef R) (j + 1) 1 := by
    intro j _ hju hline
    by_cases hjk : j = R.k
    · subst j
      exact le_rfl
    · have hjGlue : HasGlue (TRef R) j := by
        unfold HasGlue
        rw [TRef_length R]
        omega
      have hnot := R.full.2.2 j hjGlue hjk
      by_contra hlt
      apply hnot
      exact ⟨hline, (not_le.mp hlt).le⟩

  have hRn : ∀ x y, t1Rel S P R.k x y → Curve.Nbr x y :=
    fun _ _ h => h.1
  have hRV : ∀ x y, t1Rel S P R.k x y →
      x ∈ t1V S P R.k ∧ y ∈ t1V S P R.k :=
    fun _ _ h => ⟨h.2.1, h.2.2.1⟩
  have hrayR : ∀ x y, t1Rel S P R.k x y →
      x 0 + y 0 = ps (TRef R) R.k 0 + ps (TRef R) (R.k + 1) 0 →
      ps (TRef R) R.k 1 + ps (TRef R) (R.k + 1) 1 < x 1 + y 1 := by
    intro x y hxy hline
    have hk0 := TRef_ps_le R (i := R.k) le_rfl
    have hk1 : ps (TRef R) (R.k + 1) = ps P (R.k + 1) := by
      rw [show R.k + 1 = R.k + 1 + 0 by omega,
        TRef_ps_D R (by omega), SPrep.rec_D0 R]
    have hr := hxy.2.2.2
    have h0 : x 0 + y 0 = ps P R.k 0 + ps P (R.k + 1) 0 := by
      rw [← hk0, ← hk1]
      exact hline
    have h := hr h0
    rw [hk0, hk1]
    exact h

  have hcoords := SPrep.outputDir_coords R.cut.1.2
  have hk0 := TRef_ps_le R (i := R.k) le_rfl
  have hk1 : ps (TRef R) (R.k + 1) = ps P (R.k + 1) := by
    rw [show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D R (by omega), SPrep.rec_D0 R]
  have hdir : ps (TRef R) (R.k + 1) 0 =
      ps (TRef R) R.k 0 + Profile.sign R.s := by
    rw [hk0, hk1]
    exact hcoords.1
  have hhor : ps (TRef R) (R.k + 1) 1 = ps (TRef R) R.k 1 := by
    rw [hk0, hk1]
    exact hcoords.2
  have hsign : Profile.sign R.s = 1 ∨ Profile.sign R.s = -1 := by
    cases R.s <;> simp [Profile.sign]

  have hfe : ps X R.k = ps (TRef R) R.k := by
    rw [TRef_ps_le R le_rfl]
    simpa [ps] using congrArg Prod.fst (hpre R.k le_rfl)
  have hfe1 : ps X (R.k + 1) = ps (TRef R) (R.k + 1) := by
    rw [show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D R (by omega)]
    exact hsucc
  have hvg : R.k + 1 < X.length := hvis.1
  have hpn : R.k + 1 ≤ X.length - 1 := by omega
  have hstep : ∀ j < X.length - 1,
      Curve.Nbr (ps X j) (ps X (j + 1)) := by
    intro j hj
    exact nbr_of_isPath hXpath (i := j) (by omega)
  have hfinj : ∀ i ≤ X.length - 1, ∀ j ≤ X.length - 1,
      ps X i = ps X j → i = j := by
    intro i hi j hj hij
    exact hXpath.2 i j (by omega) (by omega) hij
  have hhigh : hHeight m ≤ ps X (X.length - 1) 1 := by
    rw [(SKey.hsucc_last hX).2]

  obtain ⟨e, he0, heN, hafterArc, hcase⟩ :=
    StopGeo.stop_geo
      (fun i => ps (TRef R) i)
      (p := R.k) (u := R.k + R.D.length) (by omega)
      (fun j hj0 hj1 => TRef_arc_adj R hj0 hj1)
      (TRef_arc_inj_of_last_ne R hlast)
      (t1V S P R.k) (t1Rel S P R.k)
      hRn hRV hconn hEV
      (hHeight m) hlowE hlowV
      (σ := Profile.sign R.s) hsign hdir hhor hrayE hrayR
      (fun i => ps X i) (X.length - 1) hpn hfe hfe1 hstep hfinj hhigh

  rcases hcase with heV | ⟨r, hkr, hru, her, hturn⟩
  · have heX : e < X.length := by omega
    change S.seed (ps X e) ≠ none ∨
      ∃ a, a ≤ R.k ∧ ps P a = ps X e at heV
    rcases heV with hseed | ⟨a, ha, hpos⟩
    · have hvac := hX.1.2.2.1 (tl X e) (SP.tl_mem heX)
      have hnone : S.seed (ps X e) = none := by simpa [ps, Tile.ATAM.System.seedState] using hvac
      exact (hseed hnone).elim
    · have hXa : ps X a = ps P a := by
        simpa [ps] using congrArg Prod.fst (hpre a ha)
      have := hXpath.2 a e (by omega) heX (hXa.trans hpos)
      omega
  · have hrE : r < (Epre R).length := by
      rw [Epre_len R]
      omega
    have hcontact : ps X e = ps (Epre R) r := by
      rw [← TRef_Epre_ps R hrE]
      exact her
    have he1 : e + 1 < X.length := by omega
    refine ⟨e, r - (R.k + 1), ?_, he0, he1, ?_, ?_, ?_⟩
    · omega
    · simpa [show R.k + 1 + (r - (R.k + 1)) = r by omega] using hcontact
    · intro y i hey hy hi
      by_cases hik : R.k ≤ i
      · have hi' := hi
        rw [Epre_len R] at hi'
        rw [← TRef_Epre_ps R hi]
        exact hafterArc y hey (by omega) i hik (by omega)
      · have hXi : ps X i = ps P i := by
          simpa [ps] using congrArg Prod.fst (hpre i (by omega))
        have hEi : ps (Epre R) i = ps P i := Epre_ps_le R (by omega)
        intro hEq
        have := hXpath.2 i y (by omega) hy (hXi.trans (hEi.symm.trans hEq.symm))
        omega
    · simpa [show R.k + 1 + (r - (R.k + 1)) = r by omega] using hturn

/-! ## Direct type-1 cycle: `polygon_escape` -/

private theorem type1_direct_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hdirect : ps R.D (R.D.length - 1) = ps P R.k) :
    ContactConclusion R X := by
  classical
  have hD2 := rec_D2 R
  obtain ⟨e, a, ha, he0, he1, hcontact, hafter⟩ :=
    record_last_contact R hX hpre hsucc hvis
  obtain ⟨c, hc⟩ : ∃ c : ℕ → MW17.Pos,
      c = fun q => ps (TRef R) (R.k + q) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = R.D.length := ⟨_, rfl⟩
  have hcyc : c N = c 0 := by
    rw [hc, hNdef]
    show ps (TRef R) (R.k + R.D.length) = ps (TRef R) (R.k + 0)
    rw [Nat.add_zero,
      show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
      TRef_ps_D R (by omega), TRef_ps_le R le_rfl]
    exact hdirect
  have hadj : ∀ q < N, Curve.Nbr (c q) (c (q + 1)) := by
    intro q hq
    rw [hNdef] at hq
    rw [hc]
    exact TRef_arc_adj R (q := R.k + q) (by omega) (by omega)
  have hinj : ∀ i < N, ∀ j < N, c i = c j → i = j := by
    intro i hi j hj hij
    have hiE : R.k + i < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hi
      omega
    have hjE : R.k + j < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hj
      omega
    have hEpath := SPrep.rec_path R
    have := hEpath.2 (R.k + i) (R.k + j) hiE hjE (by
      have hij' : ps (TRef R) (R.k + i) = ps (TRef R) (R.k + j) := by
        simpa [hc] using hij
      exact (TRef_Epre_ps R hiE).symm.trans (hij'.trans (TRef_Epre_ps R hjE)))
    omega
  have hN3 : 3 ≤ N := by
    have hN2 : 2 ≤ N := by simpa [hNdef] using hD2
    by_contra h
    have h23 : N = 2 ∨ N = 3 := by omega
    rcases h23 with h2 | h3
    · subst h2
      rcases R.encl with
        ⟨_hp, _hi, _hk, _hd, _hdp, _hinv, hnoback,
          _hg, _hD0, _hj, _hv, _hc⟩
      have hnb := hnoback R.k (by
        show R.k + 2 < (TRef R).length
        rw [TRef_length R, ← hNdef]
        omega)
      have hcyc' : ps (TRef R) (R.k + 2) = ps (TRef R) R.k := by
        simpa [hc] using hcyc
      apply hnb
      exact hcyc'
    · subst h3
      have h0 : Curve.Nbr (c 0) (c 1) := hadj 0 (by omega)
      have h1 : Curve.Nbr (c 1) (c 2) := hadj 1 (by omega)
      have h2 : Curve.Nbr (c 2) (c 3) := hadj 2 (by omega)
      rw [hcyc] at h2
      rw [Curve.nbr_iff] at h0 h1 h2
      rcases h0 with h0 | h0 | h0 | h0 <;>
        rcases h1 with h1 | h1 | h1 | h1 <;>
        rcases h2 with h2 | h2 | h2 | h2 <;> omega
  have hElow := SPrep.grows_low hbelow (SPrep.rec_grows R) R.low
  have hlow : ∀ q < N, c q 1 ≤ hHeight m - 1 := by
    intro q hq
    have hqE : R.k + q < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hq
      omega
    have hh : ps (Epre R) (R.k + q) 1 < hHeight m := hElow (R.k + q) hqE
    have hcq : c q = ps (TRef R) (R.k + q) := by rw [hc]
    rw [hcq, TRef_Epre_ps R hqE]
    omega
  have hsign : Profile.sign R.s = 1 ∨ Profile.sign R.s = -1 := by
    cases R.s <;> simp [Profile.sign]
  have hcoords := SPrep.outputDir_coords R.cut.1.2
  have hc0 : c 0 = ps P R.k := by
    rw [hc]
    show ps (TRef R) (R.k + 0) = ps P R.k
    rw [Nat.add_zero, TRef_ps_le R le_rfl]
  have hc1 : c 1 = ps P (R.k + 1) := by
    rw [hc]
    show ps (TRef R) (R.k + 1) = ps P (R.k + 1)
    rw [show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_D R (by omega), SPrep.rec_D0 R]
  have hdir : c 1 0 = c 0 0 + Profile.sign R.s := by
    rw [hc0, hc1]
    exact hcoords.1
  have hhor : c 1 1 = c 0 1 := by
    rw [hc0, hc1]
    exact hcoords.2
  have hray : ∀ q < N,
      c q 0 + c (q + 1) 0 = c 0 0 + c 1 0 →
      c 0 1 + c 1 1 ≤ c q 1 + c (q + 1) 1 := by
    intro q hq hline
    have hg : HasGlue (TRef R) (R.k + q) := by
      unfold HasGlue
      rw [TRef_length R]
      rw [hNdef] at hq
      omega
    by_cases hq0 : q = 0
    · subst q
      exact le_rfl
    · have hne : R.k + q ≠ R.k := by omega
      have hnot := R.full.2.2 (R.k + q) hg hne
      by_contra hlt
      apply hnot
      simpa [mid2, hc, TRef, Nat.add_zero, Nat.add_assoc] using And.intro hline (show
        c q 1 + c (q + 1) 1 ≤ c 0 1 + c 1 1 by omega)

  obtain ⟨f, hf⟩ : ∃ f : ℕ → MW17.Pos,
      f = fun t => ps X (e + t) := ⟨_, rfl⟩
  obtain ⟨n, hndef⟩ : ∃ n, n = X.length - 1 - e := ⟨_, rfl⟩
  have hf0 : f 0 = c (a + 1) := by
    rw [hf, hc]
    show ps X (e + 0) = ps (TRef R) (R.k + (a + 1))
    rw [Nat.add_zero, show R.k + (a + 1) = R.k + 1 + a by omega]
    exact hcontact.trans (TRef_Epre_ps R (by rw [Epre_len R]; omega)).symm
  have hstep : ∀ j < n, Curve.Nbr (f j) (f (j + 1)) := by
    intro j hj
    rw [hf]
    show Curve.Nbr (ps X (e + j)) (ps X (e + (j + 1)))
    exact nbr_of_isPath hX.1.1 (i := e + j) (by rw [hndef] at hj; omega)
  have hoff : ∀ j, 1 ≤ j → j ≤ n → ∀ i < N, f j ≠ c i := by
    intro j hj1 hjn i hi hEq
    have hEq' : ps X (e + j) = ps (TRef R) (R.k + i) := by
      rw [hf, hc] at hEq
      exact hEq
    have hiE : R.k + i < (Epre R).length := by
      rw [Epre_len R]
      rw [hNdef] at hi
      omega
    apply hafter (e + j) (R.k + i) (by omega)
      (by rw [hndef] at hjn; omega) hiE
    rw [← TRef_Epre_ps R hiE]
    exact hEq'
  have hhigh : hHeight m ≤ f n 1 := by
    rw [hf, hndef]
    show hHeight m ≤ ps X (e + (X.length - 1 - e)) 1
    rw [show e + (X.length - 1 - e) = X.length - 1 by omega,
      (SKey.hsucc_last hX).2]
  have hEsc := Escape.polygon_escape c N hN3 hcyc hadj hinj
    (hHeight m) hlow (i0 := 0) (by omega) hsign hdir hhor hray
    (r := a + 1) (by omega) (by rw [hNdef]; omega)
    f n hf0 hstep hoff hhigh
  refine ⟨e, a, ha, he0, he1, hcontact, hafter, ?_⟩
  have e1 : c (a + 1 - 1) = ps (TRef R) (R.k + 1 + a - 1) := by
    rw [hc]
    show ps (TRef R) (R.k + (a + 1 - 1)) = ps (TRef R) (R.k + 1 + a - 1)
    congr 1
    omega
  have e2 : c (a + 1) = ps (TRef R) (R.k + 1 + a) := by
    rw [hc]
    show ps (TRef R) (R.k + (a + 1)) = ps (TRef R) (R.k + 1 + a)
    congr 1
    omega
  have e3 : c (a + 1 + 1) = ps (TRef R) (R.k + 1 + a + 1) := by
    rw [hc]
    show ps (TRef R) (R.k + (a + 1 + 1)) = ps (TRef R) (R.k + 1 + a + 1)
    congr 1
    omega
  have e4 : f 1 = ps X (e + 1) := by rw [hf]
  rw [e1, e2, e3, e4] at hEsc
  exact hEsc

/-! ## Type-2 helpers -/

omit [DecidableEq Label] in
private theorem tl_mem_take_of_lt (P : List (PTile Label)) {n i : ℕ}
    (hi : i < n) (hn : n ≤ P.length) : tl P i ∈ P.take n := by
  have hlen : (P.take n).length = n := by simp [Nat.min_eq_left hn]
  have hm : tl (P.take n) i ∈ P.take n := SP.tl_mem (by rw [hlen]; exact hi)
  rw [tl_take_of_lt P hi] at hm
  exact hm

private theorem type2_last_ne_prefix {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) {j : ℕ} (hj : j ≤ R.k) :
    ps R.D (R.D.length - 1) ≠ ps P j := by
  intro heq
  apply hnot1
  right
  have hkP := SPrep.rec_kP R
  refine ⟨tl P j,
    tl_mem_take_of_lt P (n := R.k + 1) (i := j) (by omega) (by omega), ?_⟩
  change ps P j = ps R.D (R.D.length - 1)
  exact heq.symm

private theorem TRef_ps_last {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    ps (TRef R) (R.k + R.D.length) = ps R.D (R.D.length - 1) := by
  have := rec_D2 R
  rw [show R.k + R.D.length = R.k + 1 + (R.D.length - 1) by omega,
    TRef_ps_D R (by omega)]

private theorem TRef_mid2_k {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) :
    mid2 (TRef R) R.k = mid2 P R.k := by
  unfold mid2
  rw [TRef_ps_le R le_rfl,
    show R.k + 1 = R.k + 1 + 0 by omega,
    TRef_ps_D R (by have := rec_D2 R; omega), SPrep.rec_D0 R]

private theorem TRef_last_mid2 {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) (hD2 : 2 ≤ R.D.length) :
    mid2 (TRef R) (R.k + R.D.length - 1) =
      mid2 R.D (R.D.length - 2) := by
  unfold mid2
  rw [show R.k + R.D.length - 1 = R.k + 1 + (R.D.length - 2) by omega,
    TRef_ps_D R (by omega),
    show R.k + 1 + (R.D.length - 2) + 1 = R.k + 1 + (R.D.length - 1) by omega,
    TRef_ps_D R (by omega),
    show R.D.length - 2 + 1 = R.D.length - 1 by omega]

private theorem mid2_TRef_Epre {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ}
    (hi : i + 1 < (Epre R).length) :
    mid2 (TRef R) i = mid2 (Epre R) i := by
  unfold mid2
  rw [TRef_Epre_ps R (by omega), TRef_Epre_ps R hi]

private theorem mid2_Epre_P {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {i : ℕ}
    (hi : i + 1 ≤ R.k) : mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [Epre_ps_le R (by omega), Epre_ps_le R hi]

private theorem TRef_prefix_eq_only {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) {i j : ℕ}
    (hik : R.k ≤ i) (hiu : i ≤ R.k + R.D.length) (hjk : j ≤ R.k)
    (h : ps (TRef R) i = ps (TRef R) j) : i = R.k ∧ j = R.k := by
  have hPpath := (SPrep.rec_hsucc R).1.1
  by_cases hik' : i ≤ R.k
  · have hi : i = R.k := by omega
    have hiP : i < P.length := by have := SPrep.rec_kP R; omega
    have hjP : j < P.length := by have := SPrep.rec_kP R; omega
    have hidx := hPpath.2 i j hiP hjP (by
      rw [← TRef_ps_le R hik', ← TRef_ps_le R hjk]
      exact h)
    exact ⟨hi, by omega⟩
  · by_cases hilast : i = R.k + R.D.length
    · subst i
      have hne := type2_last_ne_prefix R hnot1 hjk
      apply (hne (by
        calc
          ps R.D (R.D.length - 1) = ps (TRef R) (R.k + R.D.length) :=
            (TRef_ps_last R).symm
          _ = ps (TRef R) j := h
          _ = ps P j := TRef_ps_le R hjk)).elim
    · have hiE : i < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hjE : j < (Epre R).length := by
        rw [Epre_len R]
        omega
      have hEpath := SPrep.rec_path R
      have hidx := hEpath.2 i j hiE hjE
        ((TRef_Epre_ps R hiE).symm.trans (h.trans (TRef_Epre_ps R hjE)))
      omega

private theorem dpt_P_TRef_of_lt {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {q : ℕ} (hq : q < 2 * R.k) :
    dpt (fun i => ps P i) q = dpt (fun i => ps (TRef R) i) q := by
  unfold dpt
  beta_reduce
  rw [TRef_ps_le R (i := q / 2) (by omega), TRef_ps_le R (i := (q + 1) / 2) (by omega)]

private theorem type2_A_inj {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) :
    (arc (fun i => ps (TRef R) i) (2 * R.k) (2 * R.D.length)).Inj := by
  have hlast : ps R.D (R.D.length - 1) ≠ ps P R.k :=
    type2_last_ne_prefix R hnot1 le_rfl
  apply arc_inj
  · intro q hq0 hq1
    exact TRef_arc_adj R (q := q / 2) (by omega) (by omega)
  · intro i i' hi0 hi1 hj0 hj1 heq
    exact TRef_arc_inj_of_last_ne R hlast i (by omega) (by omega)
      i' (by omega) (by omega) heq

private theorem type2_C_inj {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P) {p1 : ℕ} (hp1k : p1 < R.k) :
    (arc (fun i => ps P i) (2 * p1 + 1) (2 * (R.k - p1) - 1)).Inj := by
  have hPpath := (SPrep.rec_hsucc R).1.1
  apply arc_inj
  · intro q hq0 hq1
    exact nbr_of_isPath hPpath (i := q / 2) (by
      have := SPrep.rec_kP R
      omega)
  · intro i i' hi0 hi1 hj0 hj1 heq
    exact hPpath.2 i i'
      (by have := SPrep.rec_kP R; omega)
      (by have := SPrep.rec_kP R; omega) heq

private theorem type2_AC_disjoint {S : System 2 Label} {m : ℕ+}
    {P : List (PTile Label)} (R : Record S m P)
    (hnot1 : ¬ Type1Closure R) {p1 : ℕ} (hp1k : p1 < R.k) :
    ∀ q,
      (arc (fun i => ps (TRef R) i) (2 * R.k) (2 * R.D.length)).Mem q →
      (arc (fun i => ps P i) (2 * p1 + 1) (2 * (R.k - p1) - 1)).Mem q → False := by
  intro q hA hC
  rcases arc_mem.1 hA with ⟨qA, hA0, hA1, hAq⟩
  rcases arc_mem.1 hC with ⟨qC, hC0, hC1, hCq⟩
  have hqC : qC < 2 * R.k := by omega
  have heq : dpt (fun i => ps (TRef R) i) qA =
      dpt (fun i => ps (TRef R) i) qC := by
    calc
      dpt (fun i => ps (TRef R) i) qA = q := hAq
      _ = dpt (fun i => ps P i) qC := hCq.symm
      _ = dpt (fun i => ps (TRef R) i) qC := dpt_P_TRef_of_lt R hqC
  have hAdjA : Curve.Nbr
      (ps (TRef R) (qA / 2)) (ps (TRef R) (qA / 2 + 1)) :=
    TRef_arc_adj R (q := qA / 2) (by omega) (by omega)
  have hAdjC : Curve.Nbr
      (ps (TRef R) (qC / 2)) (ps (TRef R) (qC / 2 + 1)) := by
    rw [TRef_ps_le R (by omega), TRef_ps_le R (by omega)]
    exact nbr_of_isPath (SPrep.rec_hsucc R).1.1 (i := qC / 2)
      (by have := SPrep.rec_kP R; omega)
  rcases dpt_eq (fun i => ps (TRef R) i) hAdjA hAdjC heq with
    ⟨i, i', eA, eC, hcell⟩ |
      ⟨i, i', eA, eC, hsame | hrev⟩
  · have hm := TRef_prefix_eq_only R hnot1
      (i := i) (j := i') (by omega) (by omega) (by omega) hcell
    omega
  · have hm := TRef_prefix_eq_only R hnot1
      (i := i) (j := i') (by omega) (by omega) (by omega) hsame.1
    omega
  · have hm1 := TRef_prefix_eq_only R hnot1
      (i := i) (j := i' + 1) (by omega) (by omega) (by omega) hrev.1
    have hm2 := TRef_prefix_eq_only R hnot1
      (i := i + 1) (j := i') (by omega) (by omega) (by omega) hrev.2
    omega

omit [DecidableEq Label] in
private theorem open_vert_bounds {x y0 y1 : ℤ} (hgap : y0 + 2 ≤ y1) {q : Point}
    (hq : (vert x (y0 + 1) 1 ((y1 - y0 - 1).toNat)).Mem q) :
    q.1 = x ∧ y0 < q.2 ∧ q.2 < y1 := by
  rw [vert_mem] at hq
  rcases hq with ⟨i, hi, rfl⟩
  have hcast : ((y1 - y0 - 1).toNat : ℤ) = y1 - y0 - 1 := by omega
  have hiZ : (i : ℤ) < ((y1 - y0 - 1).toNat : ℤ) := by exact_mod_cast hi
  rw [hcast] at hiZ
  simp only [Prod.fst, Prod.snd]
  constructor
  · trivial
  · push_cast
    omega

/-! ## The type-2 half-edge curve -/

private theorem type2_escape_from_last_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1)
    (hnot1 : ¬ Type1Closure R) (h2 : Type2Closure R)
    {e a : ℕ} (ha : a + 2 ≤ R.D.length)
    (he0 : R.k + 1 ≤ e) (he1 : e + 1 < X.length)
    (hcontact : ps X e = ps (Epre R) (R.k + 1 + a))
    (hafter : ∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
      ps X y' ≠ ps (Epre R) i) :
    (tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps (TRef R) (R.k + 1 + a + 1) -
          ps (TRef R) (R.k + 1 + a)) <
      tauIndex
        (ps (TRef R) (R.k + 1 + a - 1) -
          ps (TRef R) (R.k + 1 + a))
        (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
      Profile.sign R.s = 1) := by
  classical
  rcases h2 with ⟨hD2, hlastX, hlastLow⟩
  rcases R.encl with
    ⟨hP, hinc, hkP, hDne, hDpath, hinv, hnoback,
      hEgrows0, hD0, hjoin, hvisE0, hclose0⟩
  have hPpath : IsPath S P := hP.1.1
  have hXpath : IsPath S X := hX.1.1
  have hEpath : IsPath S (Epre R) := SPrep.rec_path R
  obtain ⟨p1, hp1P, hp1dir, hp1E⟩ := SPrep.rec_p1 R
  obtain ⟨v, hv, hvk⟩ := hinc
  have hpv := SPrep.lowest_unique hPpath hp1P hv
  have hp1k : p1 < R.k := by omega

  obtain ⟨yd, hyd⟩ : ∃ yd : ℤ, yd = mid2 R.D (R.D.length - 2) 1 := ⟨_, rfl⟩
  obtain ⟨yp, hyp⟩ : ∃ yp : ℤ, yp = mid2 P p1 1 := ⟨_, rfl⟩
  have hydyp : yd < yp := by
    rw [hyd, hyp]
    exact hlastLow p1 hp1P.1 hp1P.2.1
  have hlastHoriz := SPrep.horiz_of_odd hDpath
    (j := R.D.length - 2) (by omega) (by
      rw [hlastX]
      exact SPrep.ell2_odd S m)
  have hp1Horiz := SPrep.horiz_of_odd hPpath hp1P.1 (by
    rw [hp1P.2.1]
    exact SPrep.ell2_odd S m)
  have hydEven : yd % 2 = 0 := by
    rw [hyd]
    have hl1 : R.D.length - 2 + 1 = R.D.length - 1 := by omega
    have hm : mid2 R.D (R.D.length - 2) 1 =
        ps R.D (R.D.length - 2) 1 + ps R.D (R.D.length - 2 + 1) 1 := by
      unfold mid2
      rfl
    rw [hm, hlastHoriz.1]
    omega
  have hypEven : yp % 2 = 0 := by
    rw [hyp]
    change (ps P p1 1 + ps P (p1 + 1) 1) % 2 = 0
    rw [hp1Horiz.1]
    omega
  have hgap : yd + 2 ≤ yp := by omega

  obtain ⟨nb, hnb⟩ : ∃ nb : ℕ, nb = (yp - yd - 1).toNat := ⟨_, rfl⟩
  have hnbCast : (nb : ℤ) = yp - yd - 1 := by rw [hnb]; omega
  have hnbPos : 0 < nb := by rw [hnb]; omega

  have hp1Erow : mid2 (Epre R) p1 1 = yp := by
    rw [mid2_Epre_P R (by omega), ← hyp]
  rw [Profile.y_one, Profile.y_one] at hl
  have hyP : yOn P (ell2 S m) = (yp : WithTop ℤ) := by
    rw [Profile.yOn_eq hp1P, ← hyp]
  have hyX : yOn X (ell2 S m) = (yp : WithTop ℤ) := hl.trans hyP
  have hNoLowX : ∀ q, q + 1 < X.length → mid2 X q 0 = ell2 S m →
      yp ≤ mid2 X q 1 := by
    intro q hq hx
    have hle := SKey.yOn_le_glue hq hx
    rw [hyX] at hle
    exact WithTop.coe_le_coe.1 hle

  obtain ⟨A, hAdef⟩ : ∃ A : Seg,
      A = arc (fun i => ps (TRef R) i) (2 * R.k) (2 * R.D.length) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Seg,
      B = vert (ell2 S m) (yd + 1) 1 nb := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : Seg,
      C = arc (fun i => ps P i) (2 * p1 + 1) (2 * (R.k - p1) - 1) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : Seg, G = (A.cat B).cat C := ⟨_, rfl⟩

  have hApos : 0 < A.n := by rw [hAdef, arc_n]; omega
  have hBpos : 0 < B.n := by rw [hBdef, vert_n]; exact hnbPos
  have hCpos : 0 < C.n := by rw [hCdef, arc_n]; omega
  have hGpos : 0 < G.n := by rw [hGdef, Seg.cat_n, Seg.cat_n]; omega
  have hG3 : 3 ≤ G.n := by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega

  have hlastPoint :
      midP (ps (TRef R) (R.k + R.D.length - 1))
        (ps (TRef R) (R.k + R.D.length - 1 + 1)) = (ell2 S m, yd) := by
    have hm := midP_eq_iff_mid2 (TRef R) (R.k + R.D.length - 1)
    rw [hm, TRef_last_mid2 R hD2, hlastX, ← hyd]
  have hp1Point : midP (ps P p1) (ps P (p1 + 1)) = (ell2 S m, yp) := by
    rw [midP_eq_iff_mid2, hp1P.2.1, ← hyp]

  have hAinj : A.Inj := by rw [hAdef]; exact type2_A_inj R hnot1
  have hBinj : B.Inj := by
    rw [hBdef]
    exact vert_inj _ _ _ (Or.inl rfl) _
  have hCinj : C.Inj := by rw [hCdef]; exact type2_C_inj R hp1k

  have hABdisj : ∀ q, A.Mem q → B.Mem q → False := by
    intro q hqa hqb
    rw [hAdef] at hqa
    rw [hBdef, hnb] at hqb
    have hbnd := open_vert_bounds hgap hqb
    rcases arc_pt hqa with hcell | hedge
    · rcases hcell with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      have hodd := SPrep.ell2_odd S m
      simp only [Prod.fst] at hbnd
      omega
    · rcases hedge with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      obtain ⟨hb1, hb2, hb3⟩ := hbnd
      change mid2 (TRef R) i 0 = ell2 S m at hb1
      change yd < mid2 (TRef R) i 1 at hb2
      change mid2 (TRef R) i 1 < yp at hb3
      by_cases hilast : i = R.k + R.D.length - 1
      · subst i
        have hrow := congrFun (TRef_last_mid2 R hD2) 1
        rw [← hyd] at hrow
        omega
      · have hiE : i + 1 < (Epre R).length := by
          rw [Epre_len R]
          omega
        have hm := mid2_TRef_Epre R hiE
        have hxE : mid2 (Epre R) i 0 = ell2 S m := by
          rw [← congrFun hm 0]
          exact hb1
        have hlow : mid2 (Epre R) p1 1 ≤ mid2 (Epre R) i 1 :=
          SPrep.lowest_le hp1E hiE hxE
        rw [hp1Erow] at hlow
        have hrow := congrFun hm 1
        omega

  have hBCdisj : ∀ q, B.Mem q → C.Mem q → False := by
    intro q hqb hqc
    rw [hBdef, hnb] at hqb
    rw [hCdef] at hqc
    have hbnd := open_vert_bounds hgap hqb
    rcases arc_pt hqc with hcell | hedge
    · rcases hcell with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      have hodd := SPrep.ell2_odd S m
      simp only [Prod.fst] at hbnd
      omega
    · rcases hedge with ⟨i, hi0, hi1, hq⟩
      rw [hq] at hbnd
      obtain ⟨hb1, hb2, hb3⟩ := hbnd
      change mid2 P i 0 = ell2 S m at hb1
      change mid2 P i 1 < yp at hb3
      have hiP : i + 1 < P.length := by omega
      have hlow := SPrep.lowest_le hp1P hiP hb1
      rw [← hyp] at hlow
      omega

  have hACdisj : ∀ q, A.Mem q → C.Mem q → False := by
    intro q hqa hqc
    exact type2_AC_disjoint R hnot1 hp1k q (by rwa [hAdef] at hqa) (by rwa [hCdef] at hqc)

  have hGinj : G.Inj := by
    rw [hGdef]
    exact Seg.cat_inj (Seg.cat_inj hAinj hBinj hABdisj) hCinj (by
      intro q hAB hC
      rcases Seg.cat_mem.1 hAB with hA | hB
      · exact hACdisj q hA hC
      · exact hBCdisj q hB hC)

  have hAsteps : A.Steps := by
    rw [hAdef]
    apply arc_steps
    intro q hq0 hq1
    exact TRef_arc_adj R (q := q / 2) (by omega) (by omega)
  have hBsteps : B.Steps := by
    rw [hBdef]
    exact vert_steps _ _ _ (Or.inl rfl) _
  have hCsteps : C.Steps := by
    rw [hCdef]
    apply arc_steps
    intro q hq0 hq1
    exact nbr_of_isPath hPpath (i := q / 2) (by omega)

  have hAlast : A.f (A.n - 1) = (ell2 S m, yd) := by
    rw [hAdef, arc_n, arc_f,
      show 2 * R.k + (2 * R.D.length - 1) =
        2 * (R.k + R.D.length - 1) + 1 by omega,
      dpt_odd, hlastPoint]
  have hBzero : B.f 0 = (ell2 S m, yd + 1) := by
    rw [hBdef, vert_f]
    simp
  have hBlast : B.f (B.n - 1) = (ell2 S m, yp - 1) := by
    rw [hBdef, vert_n, vert_f]
    simp only [Prod.mk.injEq]
    constructor
    · trivial
    · push_cast
      omega
  have hCzero : C.f 0 = (ell2 S m, yp) := by
    rw [hCdef, arc_f, dpt_odd, hp1Point]
  have hClast : C.f (C.n - 1) = midP (ps P (R.k - 1)) (ps P R.k) := by
    rw [hCdef, arc_n, arc_f,
      show 2 * p1 + 1 + (2 * (R.k - p1) - 1 - 1) = 2 * (R.k - 1) + 1 by omega,
      dpt_odd, show R.k - 1 + 1 = R.k by omega]
  have hAzero : A.f 0 = dbl (ps P R.k) := by
    rw [hAdef, arc_f, Nat.add_zero, dpt_even, TRef_ps_le R le_rfl]
  have hABjoin : UnitStep (A.f (A.n - 1)) (B.f 0) := by
    rw [hAlast, hBzero]
    exact unitStep_vert _ _ _ (Or.inl rfl)
  have hBCjoin : UnitStep (B.f (B.n - 1)) (C.f 0) := by
    rw [hBlast, hCzero]
    simpa using unitStep_vert (ell2 S m) (yp - 1) 1 (Or.inl rfl)
  have hCAjoin : UnitStep (C.f (C.n - 1)) (A.f 0) := by
    rw [hClast, hAzero]
    have h := (unitStep_dbl_midP
      (nbr_of_isPath hPpath (i := R.k - 1) (by omega))).2
    rwa [show R.k - 1 + 1 = R.k by omega] at h

  have hABsteps : (A.cat B).Steps :=
    Seg.cat_steps hAsteps hBsteps (fun _ _ => hABjoin)
  have hGsteps : G.Steps := by
    rw [hGdef]
    exact Seg.cat_steps hABsteps hCsteps (fun _ _ => by
      rw [Seg.cat_f_last A B hBpos]
      exact hBCjoin)
  have hABpos : 0 < (A.cat B).n := by rw [Seg.cat_n]; omega
  have hGclose : 0 < G.n → UnitStep (G.f (G.n - 1)) (G.f 0) := by
    intro _
    rw [hGdef, Seg.cat_f_last (A.cat B) C hCpos,
      Seg.cat_f_zero (A.cat B) C hABpos, Seg.cat_f_zero A B hApos]
    exact hCAjoin

  obtain ⟨w, hw⟩ : ∃ w : ClosedWalk, w = G.close hGsteps hGclose := ⟨_, rfl⟩
  have hwlen : w.length = G.n := by rw [hw]; rfl
  have hwv : ∀ j, j < G.n → w.vertex j = G.f j := by
    intro j hj
    rw [hw]
    exact Seg.close_vertex hj
  have hwvis : ∀ q, w.Visits q ↔ G.Mem q := by
    intro q
    rw [hw]
    exact Seg.close_visits hGpos
  have hwmem : ∀ j, G.Mem (w.vertex j) := by
    intro j
    rw [hw]
    exact Seg.close_vertex_mem hGpos j
  have hwsimple : w.IsSimple := by
    rw [hw]
    exact Seg.close_isSimple hG3 hGinj

  have hGfA : ∀ t, t < A.n → G.f t = A.f t := by
    intro t ht
    rw [hGdef, Seg.cat_f_left (A.cat B) C (by rw [Seg.cat_n]; omega),
      Seg.cat_f_left A B ht]
  have hGfB : ∀ t, t < B.n → G.f (A.n + t) = B.f t := by
    intro t ht
    rw [hGdef, Seg.cat_f_left (A.cat B) C (by rw [Seg.cat_n]; omega),
      Seg.cat_f_right A B t]
  have hGfC : ∀ t, G.f (A.n + B.n + t) = C.f t := by
    intro t
    rw [hGdef, show A.n + B.n + t = (A.cat B).n + t by rfl,
      Seg.cat_f_right (A.cat B) C t]

  have hv0 : w.vertex 0 = dbl (ps P R.k) := by
    rw [hwv 0 hGpos, hGfA 0 hApos, hAzero]
  have hv1 : w.vertex 1 = midP (ps P R.k) (ps P (R.k + 1)) := by
    rw [hwv 1 (by omega), hGfA 1 (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f, dpt_odd,
      show R.k + 1 = R.k + 1 + 0 by omega,
      TRef_ps_le R le_rfl, TRef_ps_D R (by omega), SPrep.rec_D0 R]
  have hv1coord : w.vertex 1 = (mid2 P R.k 0, mid2 P R.k 1) := by
    rw [hv1, midP_eq_iff_mid2]
  have hsign : Profile.sign R.s = 1 ∨ Profile.sign R.s = -1 := by
    cases R.s <;> simp [Profile.sign]
  have hcoords := SPrep.outputDir_coords R.cut.1.2
  have hdir : w.vertex 1 = ((w.vertex 0).1 + Profile.sign R.s, (w.vertex 0).2) := by
    rw [hv0, hv1]
    simp only [dbl, midP, Prod.mk.injEq]
    constructor <;> omega
  have hline_ne : ell2 S m ≠ mid2 P R.k 0 := by
    intro heq
    have hb := SPrep.rec_beyond R
    rw [← heq] at hb
    simp at hb
  have hfull : Visible (TRef R) R.k := by simpa [TRef] using R.full

  have hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex 1).1 →
      (w.vertex 1).2 ≤ (w.vertex j).2 := by
    intro j hj hx
    have hmem := hwmem j
    rw [hGdef] at hmem
    rw [hv1coord] at hx ⊢
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          rw [hq] at hx ⊢
          have hodd := SPrep.rec_k_odd R
          simp only [Prod.fst, Prod.snd] at hx ⊢
          omega
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          rw [hq] at hx ⊢
          change mid2 (TRef R) i 0 = mid2 P R.k 0 at hx
          change mid2 P R.k 1 ≤ mid2 (TRef R) i 1
          have hiGlue : HasGlue (TRef R) i := by
            unfold HasGlue
            rw [TRef_length R]
            omega
          by_cases hik : i = R.k
          · subst i
            rw [congrFun (TRef_mid2_k R) 1]
          · have hnot := hfull.2.2 i hiGlue hik
            by_contra hlt
            apply hnot
            refine ⟨?_, ?_⟩
            · rw [congrFun (TRef_mid2_k R) 0]
              exact hx
            · rw [congrFun (TRef_mid2_k R) 1]
              exact (not_le.mp hlt).le
      · rw [hBdef] at hB
        rcases vert_mem.1 hB with ⟨t, ht, hq⟩
        rw [hq] at hx
        simp only [Prod.fst] at hx
        exact (hline_ne (by omega)).elim
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        rw [hq] at hx ⊢
        have hodd := SPrep.rec_k_odd R
        simp only [Prod.fst, Prod.snd] at hx ⊢
        omega
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        rw [hq] at hx ⊢
        change mid2 P i 0 = mid2 P R.k 0 at hx
        change mid2 P R.k 1 ≤ mid2 P i 1
        have hiGlue : HasGlue P i := by unfold HasGlue; omega
        have hne : i ≠ R.k := by omega
        have hnot := R.cut.1.1.2.2 i hiGlue hne
        by_contra hlt
        apply hnot
        exact ⟨hx, (not_le.mp hlt).le⟩

  have hElow := SPrep.grows_low hbelow (SPrep.rec_grows R) R.low
  have hPtop := SPrep.hsucc_top hbelow hP
  have hPlast := (SKey.hsucc_last hP).2
  have hPbelow : ∀ i, i ≤ R.k → ps P i 1 ≤ hHeight m - 1 := by
    intro i hi
    have ht := hPtop i (by omega)
    rw [hPlast] at ht
    omega
  have hYpLow : yp ≤ 2 * hHeight m - 2 := by
    have h0 := hPbelow p1 (by omega)
    have h1 := hPbelow (p1 + 1) (by omega)
    rw [hyp]
    change ps P p1 1 + ps P (p1 + 1) 1 ≤ 2 * hHeight m - 2
    omega
  have hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ 2 * hHeight m - 2 := by
    intro j hj
    have hmem := hwmem j
    rw [hGdef] at hmem
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          rw [hq]
          have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
          have hh : ps (Epre R) i 1 < hHeight m := hElow i hiE
          rw [← TRef_Epre_ps R hiE] at hh
          simp only [Prod.snd]
          omega
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          rw [hq]
          simp only [Prod.snd]
          by_cases hilast : i = R.k + R.D.length - 1
          · subst i
            have hrow : ps (TRef R) (R.k + R.D.length - 1) 1 +
                ps (TRef R) (R.k + R.D.length - 1 + 1) 1 = yd := by
              have h := congrFun (TRef_last_mid2 R hD2) 1
              rw [← hyd] at h
              exact h
            omega
          · have hiE : i + 1 < (Epre R).length := by rw [Epre_len R]; omega
            have hiE0 : i < (Epre R).length := by omega
            have h0 : ps (Epre R) i 1 < hHeight m := hElow i hiE0
            have h1 : ps (Epre R) (i + 1) 1 < hHeight m := hElow (i + 1) hiE
            rw [← TRef_Epre_ps R hiE0] at h0
            rw [← TRef_Epre_ps R hiE] at h1
            omega
      · rw [hBdef, hnb] at hB
        have hbnd := open_vert_bounds hgap hB
        omega
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        rw [hq]
        simp only [Prod.snd]
        have hh := hPbelow i (by omega)
        omega
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        rw [hq]
        simp only [Prod.snd]
        have h0 := hPbelow i (by omega)
        have h1 := hPbelow (i + 1) (by omega)
        omega

  obtain ⟨f, hf⟩ : ∃ f : ℕ → MW17.Pos, f = fun t => ps X (e + t) := ⟨_, rfl⟩
  obtain ⟨n, hndef⟩ : ∃ n, n = X.length - 1 - e := ⟨_, rfl⟩
  have hnpos : 1 ≤ n := by rw [hndef]; omega
  have hcontactT : ps X e = ps (TRef R) (R.k + 1 + a) :=
    hcontact.trans (TRef_Epre_ps R (by rw [Epre_len R]; omega)).symm
  have hf0 : dbl (f 0) = w.vertex (2 * a + 1 + 1) := by
    rw [hf]
    show dbl (ps X (e + 0)) = w.vertex (2 * a + 1 + 1)
    rw [Nat.add_zero, hcontactT,
      hwv (2 * a + 1 + 1) (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1 + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1 + 1) = 2 * (R.k + 1 + a) by omega,
      dpt_even]
  have hstep : ∀ j < n, Curve.Nbr (f j) (f (j + 1)) := by
    intro j hj
    rw [hf]
    exact nbr_of_isPath hXpath (i := e + j) (by rw [hndef] at hj; omega)
  have htailOff : ∀ j, 1 ≤ j → j ≤ n → ∀ i, i < (Epre R).length →
      f j ≠ ps (Epre R) i := by
    intro j hj1 hjn i hi
    rw [hf]
    exact hafter (e + j) i (by omega) (by rw [hndef] at hjn; omega) hi
  have hNoLowF : ∀ j, j < n →
      (midP (f j) (f (j + 1))).1 = ell2 S m →
      yp ≤ (midP (f j) (f (j + 1))).2 := by
    intro j hj hx
    have hlen : e + j + 1 < X.length := by rw [hndef] at hj; omega
    have hx' : mid2 X (e + j) 0 = ell2 S m := by
      rw [hf] at hx
      simpa [midP, mid2, show e + (j + 1) = e + j + 1 by omega] using hx
    have hh := hNoLowX (e + j) hlen hx'
    rw [hf]
    simpa [midP, mid2, show e + (j + 1) = e + j + 1 by omega] using hh

  have hcell : ∀ j, 1 ≤ j → j ≤ n → ¬ w.Visits (dbl (f j)) := by
    intro j hj1 hjn hv
    have hmem : G.Mem (dbl (f j)) := (hwvis _).1 hv
    rw [hGdef] at hmem
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          have heq : dbl (f j) = dbl (ps (TRef R) i) := by simpa [dbl] using hq
          have hpos := dbl_inj heq
          have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
          apply htailOff j hj1 hjn i hiE
          rw [← TRef_Epre_ps R hiE]
          exact hpos
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          have hn := TRef_arc_adj R (q := i) (by omega) (by omega)
          exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq)
      · rw [hBdef, hnb] at hB
        have hbnd := open_vert_bounds hgap hB
        have hodd := SPrep.ell2_odd S m
        simp only [dbl, Prod.fst] at hbnd
        omega
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        have heq : dbl (f j) = dbl (ps P i) := by simpa [dbl] using hq
        have hpos := dbl_inj heq
        have hiK : i ≤ R.k := by omega
        have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
        apply htailOff j hj1 hjn i hiE
        rw [Epre_ps_le R hiK]
        exact hpos
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        have hn := nbr_of_isPath hPpath (i := i) (by omega)
        exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq)

  have hmid : ∀ j < n, ¬ w.Visits (midP (f j) (f (j + 1))) := by
    intro j hj hv
    have hmem : G.Mem (midP (f j) (f (j + 1))) := (hwvis _).1 hv
    rw [hGdef] at hmem
    rcases Seg.cat_mem.1 hmem with hAB | hC
    · rcases Seg.cat_mem.1 hAB with hA | hB
      · rw [hAdef] at hA
        rcases arc_pt hA with hcell | hedge
        · rcases hcell with ⟨i, hi0, hi1, hq⟩
          have hn := hstep j hj
          exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq.symm)
        · rcases hedge with ⟨i, hi0, hi1, hq⟩
          have heq : midP (f j) (f (j + 1)) =
              midP (ps (TRef R) i) (ps (TRef R) (i + 1)) := by
            simpa [midP] using hq
          by_cases hilast : i = R.k + R.D.length - 1
          · subst i
            have hpt : midP (f j) (f (j + 1)) = (ell2 S m, yd) :=
              heq.trans hlastPoint
            have hlo := hNoLowF j hj (by rw [hpt])
            have hy : (midP (f j) (f (j + 1))).2 = yd := by rw [hpt]
            omega
          · have hnC := TRef_arc_adj R (q := i) (by omega) (by omega)
            rcases midP_inj (hstep j hj) hnC heq with hsame | hrev
            · have hiE : i + 1 < (Epre R).length := by rw [Epre_len R]; omega
              apply htailOff (j + 1) (by omega) (by omega) (i + 1) hiE
              rw [← TRef_Epre_ps R hiE]
              exact hsame.2
            · have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
              apply htailOff (j + 1) (by omega) (by omega) i hiE
              rw [← TRef_Epre_ps R hiE]
              exact hrev.2
      · rw [hBdef, hnb] at hB
        have hbnd := open_vert_bounds hgap hB
        have hlo := hNoLowF j hj hbnd.1
        omega
    · rw [hCdef] at hC
      rcases arc_pt hC with hcell | hedge
      · rcases hcell with ⟨i, hi0, hi1, hq⟩
        have hn := hstep j hj
        exact (dbl_ne_midP hn) (by simpa [dbl, midP] using hq.symm)
      · rcases hedge with ⟨i, hi0, hi1, hq⟩
        have heq : midP (f j) (f (j + 1)) = midP (ps P i) (ps P (i + 1)) := by
          simpa [midP] using hq
        have hnC := nbr_of_isPath hPpath (i := i) (by omega)
        rcases midP_inj (hstep j hj) hnC heq with hsame | hrev
        · have hiK : i + 1 ≤ R.k := by omega
          have hiE : i + 1 < (Epre R).length := by rw [Epre_len R]; omega
          apply htailOff (j + 1) (by omega) (by omega) (i + 1) hiE
          rw [Epre_ps_le R hiK]
          exact hsame.2
        · have hiK : i ≤ R.k := by omega
          have hiE : i < (Epre R).length := by rw [Epre_len R]; omega
          apply htailOff (j + 1) (by omega) (by omega) i hiE
          rw [Epre_ps_le R hiK]
          exact hrev.2

  have hhigh : hHeight m ≤ f n 1 := by
    rw [hf, hndef]
    show hHeight m ≤ ps X (e + (X.length - 1 - e)) 1
    rw [show e + (X.length - 1 - e) = X.length - 1 by omega,
      (SKey.hsucc_last hX).2]

  have hEsc := Escape.escape w hwsimple (hHeight m) hlow
    (i0 := 0) (by rw [hwlen]; omega) hsign hdir hray
    (r := 2 * a + 1) (by rw [hwlen, hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega)
    f n hf0 hstep hcell hmid hhigh

  have vr0 : w.vertex (2 * a + 1) =
      midP (ps (TRef R) (R.k + 1 + a - 1))
        (ps (TRef R) (R.k + 1 + a)) := by
    rw [hwv (2 * a + 1) (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1) = 2 * (R.k + a) + 1 by omega,
      dpt_odd]
    congr 2 <;> omega
  have vr1 : w.vertex (2 * a + 1 + 1) =
      dbl (ps (TRef R) (R.k + 1 + a)) := by
    rw [hwv (2 * a + 1 + 1) (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1 + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1 + 1) = 2 * (R.k + 1 + a) by omega,
      dpt_even]
  have vr2 : w.vertex (2 * a + 1 + 1 + 1) =
      midP (ps (TRef R) (R.k + 1 + a))
        (ps (TRef R) (R.k + 1 + a + 1)) := by
    rw [hwv (2 * a + 1 + 1 + 1)
        (by rw [hGdef, Seg.cat_n, Seg.cat_n, hAdef, arc_n]; omega),
      hGfA (2 * a + 1 + 1 + 1) (by rw [hAdef, arc_n]; omega),
      hAdef, arc_f,
      show 2 * R.k + (2 * a + 1 + 1 + 1) =
        2 * (R.k + 1 + a) + 1 by omega,
      dpt_odd]
  have vf1 : f 1 = ps X (e + 1) := by rw [hf]
  rw [vr0, vr1, vr2] at hEsc
  have d0 : Point.ofPosition
      (ps (TRef R) (R.k + 1 + a - 1) - ps (TRef R) (R.k + 1 + a)) =
      midP (ps (TRef R) (R.k + 1 + a - 1))
          (ps (TRef R) (R.k + 1 + a)) -
        dbl (ps (TRef R) (R.k + 1 + a)) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d1 : Point.ofPosition
      (ps (TRef R) (R.k + 1 + a + 1) - ps (TRef R) (R.k + 1 + a)) =
      midP (ps (TRef R) (R.k + 1 + a))
          (ps (TRef R) (R.k + 1 + a + 1)) -
        dbl (ps (TRef R) (R.k + 1 + a)) := by
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  have d2 : Point.ofPosition
      (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) =
      midP (f 0) (f 1) - dbl (ps (TRef R) (R.k + 1 + a)) := by
    have hf0pos : f 0 = ps (TRef R) (R.k + 1 + a) := by
      rw [hf, Nat.add_zero]
      exact hcontactT
    rw [hf0pos, vf1]
    ext <;> simp [midP, dbl, Point.ofPosition] <;> ring
  rw [tauIndex_eq_tauP, tauIndex_eq_tauP, d0, d1, d2]
  exact hEsc

/--
**THE ONE PLANAR WRAPPER.**

This is exactly Lemma T Steps 4--6 in the form consumed by the algebraic
part of Lemma T.
-/
theorem lemmaT_escape_contact {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    {P : List (PTile Label)} (R : Record S m P) {X : List (PTile Label)}
    (hX : HSuccessful S m X)
    (hpre : ∀ i, i ≤ R.k → tl X i = tl P i)
    (hsucc : ps X (R.k + 1) = ps R.D 0)
    (hvis : Visible X R.k)
    (hl : y (ell2 S m) X 1 = y (ell2 S m) P 1) :
    ∃ e a : ℕ,
      a + 2 ≤ R.D.length ∧
      R.k + 1 ≤ e ∧ e + 1 < X.length ∧
      ps X e = ps (Epre R) (R.k + 1 + a) ∧
      (∀ y' i, e < y' → y' < X.length → i < (Epre R).length →
        ps X y' ≠ ps (Epre R) i) ∧
      (tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps (TRef R) (R.k + 1 + a + 1) -
            ps (TRef R) (R.k + 1 + a)) <
        tauIndex
          (ps (TRef R) (R.k + 1 + a - 1) -
            ps (TRef R) (R.k + 1 + a))
          (ps X (e + 1) - ps (TRef R) (R.k + 1 + a)) ↔
        Profile.sign R.s = 1) := by
  classical
  rcases R.encl with
    ⟨_hP, _hinc, _hk, _hDne, _hDpath, _hinv, _hnoback,
      _hgrows, _hD0, _hjoin, _hvisE, hclose⟩
  have hclose' : Type1Closure R ∨ Type2Closure R := by
    simpa [Type1Closure, Type2Closure] using hclose
  by_cases h1 : Type1Closure R
  · by_cases hdirect : ps R.D (R.D.length - 1) = ps P R.k
    · simpa [ContactConclusion] using
        type1_direct_contact hbelow R hX hpre hsucc hvis hdirect
    · simpa [ContactConclusion] using
        type1_stop_contact hbelow R hX hpre hsucc hvis h1 hdirect
  · have h2 : Type2Closure R := hclose'.resolve_left h1
    obtain ⟨e, a, ha, he0, he1, hcontact, hafter⟩ :=
      record_last_contact R hX hpre hsucc hvis
    refine ⟨e, a, ha, he0, he1, hcontact, hafter, ?_⟩
    exact type2_escape_from_last_contact hbelow R hX hpre hsucc hvis hl
      h1 h2 ha he0 he1 hcontact hafter

end MW17.LemmaTN
