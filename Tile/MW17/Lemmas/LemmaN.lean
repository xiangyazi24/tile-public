/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.SKey
import Tile.MW17.Lemmas.SPrep
import Tile.MW17.Lemmas.SP
import Tile.MW17.Lemmas.DSplice
import Tile.MW17.Lemmas.DLastContact
import Tile.MW17.Lemmas.ClaimU
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Lemma N: normalization at the replayed cutoff

Lemma N is an internal lemma of the Section 6 argument for MW17 Theorem 6.1 (not printed in MW17):
`Xnorm R X q` is the normalization of a live path `X` of the replayed class at the cut `q`, and
`lemma_N` shows that for such `X` there is a cut `q` at which `X` leaves the reference `P[0..k]`
through the first tile of `R.D` and its normalization is again live, agrees with `P` up to `k` and
steps to `R.D 0`. Intended environment: Lean 4.30.0,
Mathlib c5ea00351c28e24afc9f0f84379aa41082b1188f.
-/

namespace MW17.LemmaTN

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

/-- `X° = P[0..k] D_0 X[q+2..]` of Lemma N. -/
def Xnorm {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)} (R : Record S m P)
    (X : List (PTile Label)) (q : ℕ) : List (PTile Label) :=
  P.take (R.k + 1) ++ R.D.take 1 ++ X.drop (q + 2)

/-! ## List access and compatibility -/

private theorem n_tl_take {W : List (PTile Label)} {n i : ℕ} (hi : i < n) :
    tl (W.take n) i = tl W i := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hi]

private theorem n_take_index {W : List (PTile Label)} {n : ℕ} {a : PTile Label}
    (ha : a ∈ W.take n) :
    ∃ i, i < n ∧ i < W.length ∧ tl W i = a := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  have hil : i < min n W.length := by
    simpa only [List.length_take] using hi
  have hin : i < n := by omega
  have hiW : i < W.length := by omega
  refine ⟨i, hin, hiW, ?_⟩
  calc
    tl W i = tl (W.take n) i := (n_tl_take hin).symm
    _ = (W.take n)[i] := by
      unfold tl
      rw [List.getD_eq_getElem _ _ hi]
    _ = a := he

private theorem n_replayed_length_le
    (α : RawAssembly 2 (GluePort Label)) (E : List (PTile Label)) :
    (replayed α E).length ≤ E.length := by
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have h := congrArg List.length hT
  simp only [List.length_append] at h
  omega

private theorem n_live_before_replay
    {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)}
    {E X : List (PTile Label)}
    (hX : X ∈ MinDepth.Live S m (replayAsm α E)) :
    X ∈ MinDepth.Live S m α := by
  refine ⟨hX.1, ?_⟩
  rintro ⟨a, ha, t, hat, hne⟩
  exact hX.2 ⟨a, ha, t, replayAsm_extends α E a.1 t hat, hne⟩

/-- Only the retained first-source prefix, not the whole source, needs
    to have been replayed. -/
private theorem n_splice_live_replay
    {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)}
    {E X : List (PTile Label)} {v b : ℕ}
    (hE : GrowsFrom S S.seedState E) (hElow : NowhereHSuccessful m E)
    (hX : X ∈ MinDepth.Live S m (replayAsm α E))
    (hv : v < (replayed α E).length) (hb : b < X.length)
    (hpos : ps X b = ps E v)
    (hdisj : ∀ y a, b < y → y < X.length → a ≤ v → ps X y ≠ ps E a) :
    DSplice.splice E X v b ∈ MinDepth.Live S m (replayAsm α E) := by
  have hvE : v < E.length := lt_of_lt_of_le hv (n_replayed_length_le α E)
  have heq : tl X b = tl E v :=
    SKey.tile_eq_replay hE.1 hX.2 hv hb hpos
  refine ⟨SP.sp_mem_PU hE hElow hX.1 hvE hb heq hdisj, ?_⟩
  rintro ⟨a, ha, t, hat, hne⟩
  change a ∈ E.take (v + 1) ++ X.drop (b + 1) at ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨i, hiv, _, hai⟩ := n_take_index ha
    have hh := SKey.replayAsm_of_lt (α := α) hE.1 (r := i) (by omega)
    change replayAsm α E (tl E i).1 = some (tl E i).2 at hh
    rw [hai] at hh
    rw [hh] at hat
    exact hne (Option.some.inj hat).symm
  · exact hX.2 ⟨a, List.mem_of_mem_drop ha, t, hat, hne⟩

/-! ## Lowest glues, directions, and splice edges -/

private theorem n_visible_of_lowest
    {S : System 2 Label} {W : List (PTile Label)} {C : ℤ} {p : ℕ}
    (hW : IsPath S W) (hodd : C % 2 = 1) (hp : VisibleGlueOn W C p) :
    Visible W p := by
  have hhor := SPrep.horiz_of_odd hW (j := p) hp.1 (by rw [hp.2.1]; exact hodd)
  refine ⟨hp.1, hhor.1, ?_⟩
  intro j hj hne hm
  have hlt := SPrep.lowest_lt hW hp hj (hm.1.trans hp.2.1) hne
  exact (not_le_of_gt hlt) hm.2

private theorem n_lowest_from_height
    {W : List (PTile Label)} {C c : ℤ}
    (hy : yOn W C = ((c : ℤ) : WithTop ℤ)) :
    ∃ p, VisibleGlueOn W C p ∧ mid2 W p 1 = c := by
  have hne : yOn W C ≠ ⊤ := by
    rw [hy]
    exact WithTop.coe_ne_top
  obtain ⟨p, hp⟩ := yOn_ne_top_iff.mp hne
  have he : ((mid2 W p 1 : ℤ) : WithTop ℤ) = ((c : ℤ) : WithTop ℤ) :=
    (yOn_eq hp).symm.trans hy
  refine ⟨p, hp, ?_⟩
  exact le_antisymm
    (WithTop.coe_le_coe.mp (le_of_eq he))
    (WithTop.coe_le_coe.mp (le_of_eq he.symm))

private theorem n_lowest_output
    {S : System 2 Label} {W : List (PTile Label)} {C : ℤ} {p : ℕ}
    (hW : IsPath S W) (hodd : C % 2 = 1) (hp : VisibleGlueOn W C p) :
    OutputDir W p (eps C W).dir := by
  have hh := SPrep.horiz_of_odd hW (j := p) hp.1 (by rw [hp.2.1]; exact hodd)
  rcases hh.2 with he | hw
  · have hd : OutputDir W p Side.plus.dir :=
      SPrep.outputDir_of_coords (s := .plus) hp.1
        (by simpa only [Profile.sign] using he) hh.1
    have heps := SPrep.eps_eq_of hW hp hd
    rw [heps]
    exact hd
  · have hd : OutputDir W p Side.minus.dir :=
      SPrep.outputDir_of_coords (s := .minus) hp.1
        (by simp only [Profile.sign]; omega) hh.1
    have heps := SPrep.eps_eq_of hW hp hd
    rw [heps]
    exact hd

private theorem n_output_transfer
    {F W : List (PTile Label)} {u i : ℕ} {e : Side}
    (hi : i + 1 < W.length)
    (h0 : ps W i = ps F u) (h1 : ps W (i + 1) = ps F (u + 1))
    (hd : OutputDir F u e.dir) : OutputDir W i e.dir := by
  refine ⟨hi, ?_⟩
  change ps W (i + 1) = Position.translate e.dir.step (ps W i)
  rw [h0, h1]
  exact hd.2

/-- KEY is used only to transport the direction of a lowest glue to an
    outward line. The sign is not implemented by reflecting the system. -/
private theorem n_key_direction
    {S : System 2 Label} {W : List (PTile Label)} {x2 C : ℤ}
    {v q : ℕ} {e : Side}
    (hW : IsPath S W)
    (htop : ∀ i, i + 1 < W.length → ps W i 1 < ps W (W.length - 1) 1)
    (hx2 : x2 % 2 = 1) (hC : C % 2 = 1)
    (hv : VisibleGlueOn W x2 v) (hdv : OutputDir W v e.dir)
    (hq : VisibleGlueOn W C q) (hb : 0 < sign e * (C - x2)) :
    v < q ∧ OutputDir W q e.dir := by
  have hvc := SPrep.outputDir_coords hdv
  have hqv := n_visible_of_lowest hW hC hq
  have hb' : 0 < (ps W (v + 1) 0 - ps W v 0) * (mid2 W q 0 - x2) := by
    rw [hq.2.1, hvc.1, add_sub_cancel_left]
    exact hb
  obtain ⟨hvq, hdir⟩ := ClaimU.key_order hW htop hx2 hv hqv hb'
  refine ⟨hvq, SPrep.outputDir_of_coords (s := e) hq.1 ?_ hqv.2.1⟩
  omega

/-- Every splice edge is either a retained prefix edge or a source-suffix
    edge, including the joining edge. -/
private theorem n_splice_edge_property
    {E X : List (PTile Label)} {v b : ℕ} {C : ℤ} {pred : ℤ → Prop}
    (hv : v < E.length) (hb : b < X.length) (hpos : ps E v = ps X b)
    (hE : ∀ j, j < v → mid2 E j 0 = C → pred (mid2 E j 1))
    (hX : ∀ j, b ≤ j → j + 1 < X.length → mid2 X j 0 = C → pred (mid2 X j 1)) :
    ∀ j, j + 1 < (DSplice.splice E X v b).length →
      mid2 (DSplice.splice E X v b) j 0 = C →
        pred (mid2 (DSplice.splice E X v b) j 1) := by
  intro j hj hc
  have hlen := DSplice.length_splice E X v b hv
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt E X v b j hv hjv
    rw [hm] at hc ⊢
    exact hE j hjv hc
  · have hvj : v ≤ j := by omega
    have hm := DSplice.mid2_splice_ge E X v b j hv hpos hvj
    rw [hm] at hc ⊢
    exact hX (b + (j - v)) (by omega) (by rw [hlen] at hj; omega) hc

/-- If a splice keeps the finite base-line minimum shared by its two
    source paths, it also keeps their common orientation. This is the
    orientation-coordinate check, independent of any common path index. -/
private theorem n_eps_splice_equal
    {S : System 2 Label} {F X : List (PTile Label)} {v b : ℕ} {C : ℤ}
    (hF : IsPath S F) (hX : IsPath S X)
    (hQ : IsPath S (DSplice.splice F X v b))
    (hv : v < F.length) (hb : b < X.length) (hpos : ps F v = ps X b)
    (hodd : C % 2 = 1) (hne : yOn F C ≠ ⊤)
    (hYX : yOn X C = yOn F C) (heps : eps C X = eps C F)
    (hy : yOn (DSplice.splice F X v b) C = yOn F C) :
    eps C (DSplice.splice F X v b) = eps C F := by
  have hneQ : yOn (DSplice.splice F X v b) C ≠ ⊤ := by
    intro h
    exact hne (hy.symm.trans h)
  obtain ⟨j, hj⟩ := yOn_ne_top_iff.mp hneQ
  have hbase : yOn F C =
      ((mid2 (DSplice.splice F X v b) j 1 : ℤ) : WithTop ℤ) :=
    hy.symm.trans (yOn_eq hj)
  have hlen := DSplice.length_splice F X v b hv
  by_cases hjv : j < v
  · have hm := DSplice.mid2_splice_lt F X v b j hv hjv
    have hjF : j + 1 < F.length := by omega
    have hcF : mid2 F j 0 = C := by simpa only [hm] using hj.2.1
    have hyF : yOn F C = ((mid2 F j 1 : ℤ) : WithTop ℤ) := by
      simpa only [hm] using hbase
    have hgF := SKey.glueOn_of_yOn hjF hcF hyF
    have hdF := n_lowest_output hF hodd hgF
    have h0 : ps (DSplice.splice F X v b) j = ps F j :=
      DLastContact.ps_splice_le F X v b j hv (by omega)
    have h1 : ps (DSplice.splice F X v b) (j + 1) = ps F (j + 1) :=
      DLastContact.ps_splice_le F X v b (j + 1) hv (by omega)
    exact SPrep.eps_eq_of hQ hj (n_output_transfer hj.1 h0 h1 hdF)
  · have hvj : v ≤ j := by omega
    have hm := DSplice.mid2_splice_ge F X v b j hv hpos hvj
    have hjX : b + (j - v) + 1 < X.length := by
      have hj' := hj.1
      change j + 1 < (DSplice.splice F X v b).length at hj'
      rw [hlen] at hj'
      omega
    have hcX : mid2 X (b + (j - v)) 0 = C := by
      simpa only [hm] using hj.2.1
    have hyX : yOn X C = ((mid2 X (b + (j - v)) 1 : ℤ) : WithTop ℤ) := by
      exact hYX.trans (by simpa only [hm] using hbase)
    have hgX := SKey.glueOn_of_yOn hjX hcX hyX
    have hdX := n_lowest_output hX hodd hgX
    have h0 : ps (DSplice.splice F X v b) j = ps X (b + (j - v)) :=
      DSplice.ps_splice_ge F X v b j hv hpos hvj
    have h1 : ps (DSplice.splice F X v b) (j + 1) =
        ps X (b + (j - v) + 1) := by
      have hh := DSplice.ps_splice_ge F X v b (j + 1) hv hpos (by omega)
      simpa only [show b + (j + 1 - v) = b + (j - v) + 1 by omega] using hh
    exact (SPrep.eps_eq_of hQ hj (n_output_transfer hj.1 h0 h1 hdX)).trans heps

/-! ## Record-prefix bookkeeping -/

private theorem n_E_ps
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k + 1) :
    ps (Epre R) i = ps P i := by
  by_cases hik : i ≤ R.k
  · exact SPrep.rec_ps_le R hik
  · have he : i = R.k + 1 := by omega
    subst i
    exact SPrep.rec_ps_succ R hD2

private theorem n_E_mid
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) {i : ℕ} (hi : i ≤ R.k) :
    mid2 (Epre R) i = mid2 P i := by
  unfold mid2
  rw [n_E_ps R hD2 (by omega), n_E_ps R hD2 (by omega)]

private theorem n_E_tl_succ
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) :
    tl (Epre R) (R.k + 1) = tl R.D 0 := by
  change tl (P.take (R.k + 1) ++ R.D.dropLast) (R.k + 1) = tl R.D 0
  rw [ClaimU.tl_take_append_gt P R.D.dropLast
    (k := R.k) (j := R.k + 1) (by have := SPrep.rec_kP R; omega) (by omega)]
  simp only [Nat.sub_self]
  exact ClaimU.tl_dropLast_zero hD2

private theorem n_take_dropLast_one {D : List (PTile Label)} (hD2 : 2 ≤ D.length) :
    D.dropLast.take 1 = D.take 1 := by
  cases D with
  | nil => simp at hD2
  | cons a D =>
    cases D with
    | nil => simp at hD2
    | cons b T => simp

private theorem n_E_take
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) :
    (Epre R).take (R.k + 2) = P.take (R.k + 1) ++ R.D.take 1 := by
  have hl : (P.take (R.k + 1)).length = R.k + 1 := by
    have hk := SPrep.rec_kP R
    simp only [List.length_take]
    omega
  change (P.take (R.k + 1) ++ R.D.dropLast).take (R.k + 2) = _
  rw [List.take_append, List.take_take,
    Nat.min_eq_right (show R.k + 1 ≤ R.k + 2 by omega), hl,
    show R.k + 2 - (R.k + 1) = 1 by omega,
    n_take_dropLast_one hD2]

private theorem n_norm_splice
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) (hD2 : 2 ≤ R.D.length) (X : List (PTile Label)) (q : ℕ) :
    Xnorm R X q = DSplice.splice (Epre R) X (R.k + 1) (q + 1) := by
  change P.take (R.k + 1) ++ R.D.take 1 ++ X.drop (q + 2) =
    (Epre R).take (R.k + 2) ++ X.drop (q + 2)
  rw [n_E_take R hD2]

private theorem n_E_eps
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) : eps (ell2 S m) (Epre R) = R.s := by
  obtain ⟨p, hp, hd, hpE⟩ := SPrep.rec_p1 R
  have hpk : p + 1 ≤ R.k := by
    obtain ⟨r, hr, hrk⟩ := R.encl.2.1
    have he : r = p := SPrep.lowest_unique (SPrep.rec_hsucc R).1.1 hr hp
    simpa only [he] using hrk
  have hdE : OutputDir (Epre R) p R.s.dir :=
    n_output_transfer hpE.1
      (SPrep.rec_ps_le R (by omega)) (SPrep.rec_ps_le R hpk) hd
  exact SPrep.eps_eq_of (SPrep.rec_path R) hpE hdE

private theorem n_depth_line
    {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (R : Record S m P) :
    1 ≤ tdep R ∧ lam2 (ell2 S m) R.s (tdep R) = mid2 P R.k 0 := by
  have ht : 1 ≤ tdep R := SKey.depth_pos (SPrep.rec_beyond R)
  have hr := SPrep.lam_range (SPrep.ell2_odd S m) (SPrep.rec_k_odd R)
    (SPrep.rec_beyond R) (s := tdep R) ht (show tdep R ≤ tdep R from le_rfl)
  exact ⟨ht, hr.2.2.2.2 rfl⟩

/-- Compare on fixed record-side lines first. The base-height equality
    is precisely where the orientation of the candidate must be proved. -/
private theorem n_before_of_fixed_lines
    {S : System 2 Label} {m : ℕ+} {P L Q : List (PTile Label)} {w : ℕ}
    (R : Record S m P) (htw : tdep R ≤ w)
    (hLP : InClass (ell2 S m) P (tdep R) L)
    (hweak : ∀ s, 1 ≤ s → s ≤ tdep R →
      y (ell2 S m) P s ≤ yOn Q (lam2 (ell2 S m) R.s s))
    (hstrict : y (ell2 S m) P (tdep R) <
      yOn Q (lam2 (ell2 S m) R.s (tdep R)))
    (heps : yOn Q (ell2 S m) = yOn P (ell2 S m) → eps (ell2 S m) Q = R.s) :
    KeyBefore (ell2 S m) w Q L := by
  classical
  have ht1 := (n_depth_line R).1
  have hw1 : y (ell2 S m) P 1 ≤ y (ell2 S m) Q 1 := by
    simpa only [y_one, lam2_one] using hweak 1 le_rfl ht1
  by_cases heq1 : y (ell2 S m) Q 1 = y (ell2 S m) P 1
  · have hepsQ : eps (ell2 S m) Q = R.s :=
      heps (by simpa only [y_one] using heq1)
    have hw : ∀ s, 1 ≤ s → s ≤ tdep R → y (ell2 S m) P s ≤ y (ell2 S m) Q s := by
      intro s hs hst
      calc
        y (ell2 S m) P s ≤ yOn Q (lam2 (ell2 S m) R.s s) := hweak s hs hst
        _ = y (ell2 S m) Q s := by unfold y; rw [hepsQ]
    have ht : y (ell2 S m) P (tdep R) < y (ell2 S m) Q (tdep R) := by
      calc
        y (ell2 S m) P (tdep R) < yOn Q (lam2 (ell2 S m) R.s (tdep R)) := hstrict
        _ = y (ell2 S m) Q (tdep R) := by unfold y; rw [hepsQ]
    have hex : ∃ r, 1 ≤ r ∧ r ≤ tdep R ∧ y (ell2 S m) P r < y (ell2 S m) Q r :=
      ⟨tdep R, ht1, le_rfl, ht⟩
    have hr := Nat.find_spec hex
    refine SKey.keyBefore_of_profile htw hLP (r := Nat.find hex)
      hr.1 hr.2.1 ?_ ?_ hr.2.2
    · intro s hs hsr
      have hst : s ≤ tdep R := by omega
      have hle := hw s hs hst
      have hnot : ¬ y (ell2 S m) P s < y (ell2 S m) Q s := by
        intro hh
        exact Nat.find_min hex hsr ⟨hs, hst, hh⟩
      exact le_antisymm (le_of_not_gt hnot) hle
    · intro _
      exact hepsQ.trans (SPrep.rec_eps R).symm
  · have hlt : y (ell2 S m) P 1 < y (ell2 S m) Q 1 := by
      rcases lt_or_eq_of_le hw1 with hh | hh
      · exact hh
      · exact (heq1 hh.symm).elim
    exact SKey.keyBefore_of_profile htw hLP (r := 1) le_rfl ht1
      (fun s hs hsr => by omega) (fun h2 => by omega) hlt

/-! ## The target -/

theorem lemma_N {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {L P : List (PTile Label)}
    (R : Record S m P) (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfirst : MinDepth.IsFirst (ell2 S m) w tie (MinDepth.Live S m α) L)
    (hP : P ∈ MinDepth.Live S m α) (htw : tdep R ≤ w)
    (hLP : InClass (ell2 S m) P (tdep R) L)
    (hF : R.k + 2 ≤ (replayed α (Epre R)).length)
    {X : List (PTile Label)} (hX : X ∈ MinDepth.Live S m (replayAsm α (Epre R)))
    (hXP : InClass (ell2 S m) P (tdep R) X) :
    ∃ q, q + 1 < X.length ∧ tl X q = tl P R.k ∧ tl X (q + 1) = tl R.D 0 ∧
      (∀ i, q + 2 ≤ i → i < X.length → ∀ j, j ≤ R.k → ps X i ≠ ps P j) ∧
      Xnorm R X q ∈ MinDepth.Live S m (replayAsm α (Epre R)) ∧
      (∀ i, i ≤ R.k → tl (Xnorm R X q) i = tl P i) ∧
      ps (Xnorm R X q) (R.k + 1) = ps R.D 0 ∧
      Visible (Xnorm R X q) R.k ∧
      InClass (ell2 S m) P (tdep R) (Xnorm R X q) := by
  classical
  have hEg : GrowsFrom S S.seedState (Epre R) := SPrep.rec_grows R
  have hEp : IsPath S (Epre R) := hEg.1
  have hElow : NowhereHSuccessful m (Epre R) := R.low
  have hXp : IsPath S X := hX.1.1.1
  have hlenF := n_replayed_length_le α (Epre R)
  have hlenE : (Epre R).length = R.k + 1 + (R.D.length - 1) := SPrep.rec_len R
  have hD2 : 2 ≤ R.D.length := by omega
  have hkE : R.k + 1 < (Epre R).length := by omega
  have hepsP : eps (ell2 S m) P = R.s := SPrep.rec_eps R
  have hepsE : eps (ell2 S m) (Epre R) = R.s := n_E_eps R
  have hepsX : eps (ell2 S m) X = R.s := hXP.1.trans hepsP
  obtain ⟨ht1, htline⟩ := n_depth_line R

  -- Claim U supplies a finite minimum on each fixed record-side line.
  -- The class equality supplies the same lower bound for the whole X.
  have hlines : ∀ s, 1 ≤ s → s ≤ tdep R →
      ∃ p, p ≤ R.k ∧ VisibleGlueOn (Epre R) (lam2 (ell2 S m) R.s s) p ∧
        y (ell2 S m) P s = ((mid2 (Epre R) p 1 : ℤ) : WithTop ℤ) ∧
        yOn X (lam2 (ell2 S m) R.s s) = ((mid2 (Epre R) p 1 : ℤ) : WithTop ℤ) := by
    intro s hs hst
    obtain ⟨p, hpk, _, hpE, _, _, hy⟩ := SPrep.rec_line R hbelow hD2 hs hst
    have hym : y (ell2 S m) P s = ((mid2 (Epre R) p 1 : ℤ) : WithTop ℤ) := by
      rw [n_E_mid R hD2 hpk]
      exact hy
    have hyXP : yOn X (lam2 (ell2 S m) R.s s) = y (ell2 S m) P s := by
      calc
        yOn X (lam2 (ell2 S m) R.s s) = y (ell2 S m) X s := by
          unfold y
          rw [hepsX]
        _ = y (ell2 S m) P s := hXP.2 s hs hst
    exact ⟨p, hpk, hpE, hym, hyXP.trans hym⟩

  have hmidk : mid2 (Epre R) R.k = mid2 P R.k := n_E_mid R hD2 le_rfl
  have hkline : VisibleGlueOn (Epre R) (lam2 (ell2 S m) R.s (tdep R)) R.k := by
    rw [htline, ← congrFun hmidk 0]
    exact ClaimU.visibleGlueOn_of_visible (SPrep.rec_visE R)
  obtain ⟨p, _, hpE, hyPt, hyXt⟩ := hlines (tdep R) ht1 le_rfl
  have hpk : p = R.k := SPrep.lowest_unique hEp hpE hkline
  subst p
  obtain ⟨q, hq, hqy⟩ := n_lowest_from_height hyXt

  obtain ⟨p1, hp1k, hp1raw, hyP1, hyX1raw⟩ := hlines 1 le_rfl ht1
  have hp1E : VisibleGlueOn (Epre R) (ell2 S m) p1 := by
    simpa only [lam2_one] using hp1raw
  have hyX1 : yOn X (ell2 S m) = ((mid2 (Epre R) p1 1 : ℤ) : WithTop ℤ) := by
    simpa only [lam2_one] using hyX1raw
  have hyXE : yOn X (ell2 S m) = yOn (Epre R) (ell2 S m) :=
    hyX1.trans (yOn_eq hp1E).symm
  have hyEP : yOn (Epre R) (ell2 S m) = yOn P (ell2 S m) := by
    calc
      yOn (Epre R) (ell2 S m) = ((mid2 (Epre R) p1 1 : ℤ) : WithTop ℤ) := yOn_eq hp1E
      _ = y (ell2 S m) P 1 := hyP1.symm
      _ = yOn P (ell2 S m) := y_one _ _
  have hneE : yOn (Epre R) (ell2 S m) ≠ ⊤ := yOn_ne_top_iff.mpr ⟨p1, hp1E⟩
  have hepsXE : eps (ell2 S m) X = eps (ell2 S m) (Epre R) :=
    hepsX.trans hepsE.symm

  -- Identify the directed cutoff edge of X, not just its midpoint.
  obtain ⟨v, hv, _⟩ := n_lowest_from_height hyX1
  have hdv : OutputDir X v R.s.dir := by
    have hh := n_lowest_output hXp (SPrep.ell2_odd S m) hv
    simpa only [hepsX] using hh
  have hqPline : VisibleGlueOn X (mid2 P R.k 0) q := by
    simpa only [htline] using hq
  obtain ⟨_, hdq⟩ := n_key_direction hXp (SPrep.hsucc_top hbelow hX.1)
    (SPrep.ell2_odd S m) (SPrep.rec_k_odd R) hv hdv hqPline (SPrep.rec_beyond R)
  have hqc := SPrep.outputDir_coords hdq
  have hkc := SPrep.outputDir_coords R.cut.1.2
  have hm0 : ps X q 0 + ps X (q + 1) 0 = ps P R.k 0 + ps P (R.k + 1) 0 :=
    hqPline.2.1
  have hm1 : ps X q 1 + ps X (q + 1) 1 = ps P R.k 1 + ps P (R.k + 1) 1 :=
    hqy.trans (congrFun hmidk 1)
  have hposq : ps X q = ps P R.k := by
    apply (SKey.pos_eq_iff _ _).mpr
    exact ⟨by omega, by omega⟩
  have hposq1 : ps X (q + 1) = ps P (R.k + 1) := by
    apply (SKey.pos_eq_iff _ _).mpr
    exact ⟨by omega, by omega⟩
  have hqE : tl X q = tl (Epre R) R.k :=
    SKey.tile_eq_replay hEp hX.2 (r := R.k) (j := q)
      (by omega) (by have := hq.1; unfold HasGlue at this; omega)
      (hposq.trans (SPrep.rec_ps_le R le_rfl).symm)
  have hqP : tl X q = tl P R.k := hqE.trans (SPrep.rec_tl_le R le_rfl)
  have hq1E : tl X (q + 1) = tl (Epre R) (R.k + 1) :=
    SKey.tile_eq_replay hEp hX.2 (r := R.k + 1) (j := q + 1)
      (by omega) hq.1 (hposq1.trans (SPrep.rec_ps_succ R hD2).symm)
  have hqD : tl X (q + 1) = tl R.D 0 := hq1E.trans (n_E_tl_succ R hD2)

  -- A last return to the native prefix would yield an earlier live path.
  have htail : ∀ i, q + 2 ≤ i → i < X.length →
      ∀ j, j ≤ R.k → ps X i ≠ ps P j := by
    intro i hi hiX j hj hij
    obtain ⟨c, b, hic, hcX, hbk, hcb, hlast⟩ :=
      DLastContact.last_contact_exists P X R.k i j hiX hj hij
    have hbE : b < (Epre R).length := by omega
    have hcbE : ps X c = ps (Epre R) b :=
      hcb.trans (SPrep.rec_ps_le R hbk).symm
    have hlastE : ∀ y a, c < y → y < X.length → a ≤ b → ps X y ≠ ps (Epre R) a := by
      intro y a hcy hyX hab hya
      exact hlast y a hcy hyX (by omega)
        (hya.trans (SPrep.rec_ps_le R (by omega)))
    have hQlive : DSplice.splice (Epre R) X b c ∈
        MinDepth.Live S m (replayAsm α (Epre R)) :=
      n_splice_live_replay hEg hElow hX (by omega) hcX hcbE hlastE
    have hQα : DSplice.splice (Epre R) X b c ∈ MinDepth.Live S m α :=
      n_live_before_replay hQlive
    have hweak : ∀ s, 1 ≤ s → s ≤ tdep R →
        y (ell2 S m) P s ≤
          yOn (DSplice.splice (Epre R) X b c) (lam2 (ell2 S m) R.s s) := by
      intro s hs hst
      obtain ⟨r, _, hrE, hyPr, hyXr⟩ := hlines s hs hst
      rw [hyPr]
      apply SKey.le_yOn
      apply n_splice_edge_property (pred := fun z => mid2 (Epre R) r 1 ≤ z) hbE hcX hcbE.symm
      · intro u hub huC
        exact SPrep.lowest_le hrE (by omega) huC
      · intro u hcu huX huC
        have hh := SKey.yOn_le_glue huX huC
        rw [hyXr] at hh
        exact WithTop.coe_le_coe.mp hh
    have hstrict : y (ell2 S m) P (tdep R) <
        yOn (DSplice.splice (Epre R) X b c) (lam2 (ell2 S m) R.s (tdep R)) := by
      rw [hyPt]
      apply SKey.lt_yOn
      apply n_splice_edge_property (pred := fun z => mid2 (Epre R) R.k 1 < z) hbE hcX hcbE.symm
      · intro u hub huC
        exact SPrep.lowest_lt hEp hkline (by omega) huC (by omega)
      · intro u hcu huX huC
        have hh := SPrep.lowest_lt hXp hq huX huC (by omega)
        rw [hqy] at hh
        exact hh
    have hepsQ :
        yOn (DSplice.splice (Epre R) X b c) (ell2 S m) = yOn P (ell2 S m) →
          eps (ell2 S m) (DSplice.splice (Epre R) X b c) = R.s := by
      intro hy
      exact (n_eps_splice_equal hEp hXp hQlive.1.1.1 hbE hcX hcbE.symm
        (SPrep.ell2_odd S m) hneE hyXE hepsXE (hy.trans hyEP.symm)).trans hepsE
    have hbefore := n_before_of_fixed_lines R htw hLP hweak hstrict hepsQ
    exact SKey.not_live hfirst hQα hbefore

  -- Normalize by splicing after the replayed D_0.
  have hposS : ps X (q + 1) = ps (Epre R) (R.k + 1) :=
    congrArg Prod.fst hq1E
  have hdisjN : ∀ y a, q + 1 < y → y < X.length → a ≤ R.k + 1 →
      ps X y ≠ ps (Epre R) a := by
    intro y a hqy hyX hak hya
    by_cases hak' : a ≤ R.k
    · exact htail y (by omega) hyX a hak'
        (hya.trans (SPrep.rec_ps_le R hak'))
    · have ha : a = R.k + 1 := by omega
      subst a
      have hsame : ps X y = ps X (q + 1) := hya.trans hposS.symm
      have he := hXp.2 y (q + 1) hyX hq.1 hsame
      omega
  have hNlive : DSplice.splice (Epre R) X (R.k + 1) (q + 1) ∈
      MinDepth.Live S m (replayAsm α (Epre R)) :=
    n_splice_live_replay hEg hElow hX (by omega) hq.1 hposS hdisjN
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = DSplice.splice (Epre R) X (R.k + 1) (q + 1) := ⟨_, rfl⟩
  have hZlive : Z ∈ MinDepth.Live S m (replayAsm α (Epre R)) := by
    rw [hZ]
    exact hNlive
  have hZlen : R.k + 1 < Z.length := by
    rw [hZ, DSplice.length_splice (Epre R) X (R.k + 1) (q + 1) hkE]
    omega
  have hZpre : ∀ i, i ≤ R.k + 1 → tl Z i = tl (Epre R) i := by
    intro i hi
    rw [hZ]
    exact DSplice.tl_splice_le (Epre R) X (R.k + 1) (q + 1) i hkE hi
  have hZmid : ∀ i, i ≤ R.k → mid2 Z i = mid2 (Epre R) i := by
    intro i hi
    rw [hZ]
    exact DSplice.mid2_splice_lt (Epre R) X (R.k + 1) (q + 1) i hkE (by omega)

  -- The retained E prefix contains a lowest glue for every protected line.
  -- All remaining edges are X edges, so none can be below that minimum.
  have hZfixed : ∀ s, 1 ≤ s → s ≤ tdep R →
      yOn Z (lam2 (ell2 S m) R.s s) = y (ell2 S m) P s := by
    intro s hs hst
    obtain ⟨r, hrk, hrE, hyPr, hyXr⟩ := hlines s hs hst
    rw [hyPr]
    apply le_antisymm
    · have hm := hZmid r hrk
      have hrZ : r + 1 < Z.length := by omega
      have hcZ : mid2 Z r 0 = lam2 (ell2 S m) R.s s := by
        rw [hm]
        exact hrE.2.1
      have hh := SKey.yOn_le_glue hrZ hcZ
      simpa only [hm] using hh
    · rw [hZ]
      apply SKey.le_yOn
      apply n_splice_edge_property (pred := fun z => mid2 (Epre R) r 1 ≤ z) hkE hq.1 hposS.symm
      · intro u huk huC
        exact SPrep.lowest_le hrE (by omega) huC
      · intro u hqu huX huC
        have hh := SKey.yOn_le_glue huX huC
        rw [hyXr] at hh
        exact WithTop.coe_le_coe.mp hh

  have hZeps : eps (ell2 S m) Z = R.s := by
    have hyZP : yOn Z (ell2 S m) = yOn P (ell2 S m) := by
      simpa only [lam2_one, y_one] using hZfixed 1 le_rfl ht1
    have hyZE : yOn Z (ell2 S m) = yOn (Epre R) (ell2 S m) :=
      hyZP.trans hyEP.symm
    have hh := n_eps_splice_equal hEp hXp hNlive.1.1.1 hkE hq.1 hposS.symm
      (SPrep.ell2_odd S m) hneE hyXE hepsXE (by simpa only [hZ] using hyZE)
    rw [← hZ] at hh
    exact hh.trans hepsE
  have hZvis : Visible Z R.k := by
    have hcZ : mid2 Z R.k 0 = lam2 (ell2 S m) R.s (tdep R) := by
      rw [hZmid R.k le_rfl]
      exact hkline.2.1
    have hyZ : yOn Z (lam2 (ell2 S m) R.s (tdep R)) =
        ((mid2 Z R.k 1 : ℤ) : WithTop ℤ) := by
      rw [hZmid R.k le_rfl]
      exact (hZfixed (tdep R) ht1 le_rfl).trans hyPt
    have hgZ := SKey.glueOn_of_yOn hZlen hcZ hyZ
    exact n_visible_of_lowest hZlive.1.1.1
      (SPrep.lam_odd (SPrep.ell2_odd S m) R.s (tdep R)) hgZ
  have hZclass : InClass (ell2 S m) P (tdep R) Z := by
    refine ⟨hZeps.trans hepsP.symm, ?_⟩
    intro s hs hst
    calc
      y (ell2 S m) Z s = yOn Z (lam2 (ell2 S m) R.s s) := by
        unfold y
        rw [hZeps]
      _ = y (ell2 S m) P s := hZfixed s hs hst
  have hnorm : Xnorm R X q = Z := (n_norm_splice R hD2 X q).trans hZ.symm
  refine ⟨q, hq.1, hqP, hqD, htail, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]
    exact hZlive
  · intro i hi
    rw [hnorm, hZpre i (by omega)]
    exact SPrep.rec_tl_le R hi
  · rw [hnorm]
    change (tl Z (R.k + 1)).1 = (tl R.D 0).1
    rw [hZpre (R.k + 1) le_rfl, n_E_tl_succ R hD2]
  · rw [hnorm]
    exact hZvis
  · rw [hnorm]
    exact hZclass

end MW17.LemmaTN
