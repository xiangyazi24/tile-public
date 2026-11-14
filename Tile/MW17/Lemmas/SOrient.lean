/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.DLastContact
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Lemma S: the orientation-entry branch

Lemma S is an internal lemma of the Section 6 argument for MW17 Theorem 6.1 (not printed in MW17).  This file
proves `MW17.LemmaS.orient_case`, the orientation entry of (S-ii): the earlier record crosses the common
lowest `ℓ`-glue eastward while the current record crosses it westward.  The file is complete: no `sorry`,
no `admit`, no `native_decide`, no new axiom.
-/

namespace MW17.LemmaS

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
private theorem ps_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) {i : ℕ} (hi : i < F.length) :
    ps F i = ps E i := by
  obtain ⟨T, rfl⟩ := hFE
  exact (SKey.ps_prefix (F := F) (T := T) hi).symm

omit [DecidableEq Label] in
private theorem mid2_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) {i : ℕ} (hi : i + 1 < F.length) :
    mid2 F i = mid2 E i := by
  obtain ⟨T, rfl⟩ := hFE
  exact (SKey.mid2_prefix (F := F) (T := T) hi).symm

omit [DecidableEq Label] in
private theorem length_le_of_prefix {F E : List (PTile Label)}
    (hFE : F <+: E) : F.length ≤ E.length := by
  obtain ⟨T, rfl⟩ := hFE
  simp

/-- The orientation entry of (S-ii): the earlier record crosses the common
lowest `ℓ`-glue eastward while the current record crosses it westward. -/
theorem orient_case {S : System 2 Label} {m : ℕ+}
    {α : RawAssembly 2 (GluePort Label)} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop}
    {L P : List (PTile Label)} {R : Record S m P}
    {Y : List (PTile Label)} {P' : List (PTile Label)}
    {R' : Record S m P'} {F' : List (PTile Label)}
    (hc : SCommon S m α w tie L P R Y)
    (he : SEarlier S m α (Epre R) R' F')
    (ho : OrientEntry R R') : False := by
  classical

  rcases ho with ⟨hyPP, hs', hs⟩

  have hPpath : IsPath S P := (SPrep.rec_hsucc R).1.1
  have hP'path : IsPath S P' := (SPrep.rec_hsucc R').1.1
  have hYpath : IsPath S Y := hc.live.1.1.1

  obtain ⟨p, hpP, hdp, hpE0⟩ := SPrep.rec_p1 R
  obtain ⟨f, hfP, hdf, hfE0⟩ := SPrep.rec_p1 R'
  have hfE : VisibleGlueOn (Epre R') (ell2 S m) f := by
    simpa only [Epre] using hfE0

  /- The lowest `ℓ`-glue lies strictly before each record cut. -/
  obtain ⟨p₀, hp₀, hp₀k⟩ := R.encl.2.1
  have hpp₀ : p = p₀ := SPrep.lowest_unique hPpath hpP hp₀
  have hpk : p + 1 ≤ R.k := by omega
  have hple : p ≤ R.k := by omega

  obtain ⟨f₀, hf₀, hf₀k⟩ := R'.encl.2.1
  have hff₀ : f = f₀ := SPrep.lowest_unique hP'path hfP hf₀
  have hfk : f + 1 ≤ R'.k := by omega
  have hfle : f ≤ R'.k := by omega

  have hpY : p + 1 < Y.length := by
    have hkY : R.k + 1 < Y.length := hc.vis.1
    omega
  have hlenF := he.len
  have hfF : f < F'.length := by omega
  have hf1F : f + 1 < F'.length := by omega

  /- Equality of `y₁` identifies the midpoint height. -/
  have hmid1 : mid2 P' f 1 = mid2 P p 1 := by
    have h := hyPP
    rw [Profile.y_one (ell2 S m) P', Profile.y_one (ell2 S m) P,
      Profile.yOn_eq hfP, Profile.yOn_eq hpP] at h
    exact WithTop.coe_eq_coe.mp h

  /- The two glues have the same midpoint, but opposite directions. -/
  have hpdx : ps P (p + 1) 0 = ps P p 0 - 1 := by
    have h := (SPrep.outputDir_coords hdp).1
    rw [hs] at h
    simp only [Profile.sign] at h
    omega
  have hpdy : ps P (p + 1) 1 = ps P p 1 :=
    (SPrep.outputDir_coords hdp).2
  have hfdx : ps P' (f + 1) 0 = ps P' f 0 + 1 := by
    have h := (SPrep.outputDir_coords hdf).1
    rw [hs'] at h
    simp only [Profile.sign] at h
    omega
  have hfdy : ps P' (f + 1) 1 = ps P' f 1 :=
    (SPrep.outputDir_coords hdf).2

  have hpX : ps P p 0 + ps P (p + 1) 0 = ell2 S m := by
    simpa only [mid2, Pi.add_apply] using hpP.2.1
  have hfX : ps P' f 0 + ps P' (f + 1) 0 = ell2 S m := by
    simpa only [mid2, Pi.add_apply] using hfP.2.1
  have hmidY :
      ps P' f 1 + ps P' (f + 1) 1 =
        ps P p 1 + ps P (p + 1) 1 := by
    simpa only [mid2, Pi.add_apply] using hmid1

  have hEast : ps P p = ps P' (f + 1) := by
    exact pos_ext (by omega) (by omega)
  have hWest : ps P (p + 1) = ps P' f := by
    exact pos_ext (by omega) (by omega)

  /- `F'` contains both endpoints of its lowest glue, and agrees there with
     the record path `P'`. -/
  have hE'f : ps (Epre R') f = ps P' f := by
    simpa only [Epre] using (SPrep.rec_ps_le R' hfle)
  have hE'f1 : ps (Epre R') (f + 1) = ps P' (f + 1) := by
    simpa only [Epre] using (SPrep.rec_ps_le R' hfk)
  have hF'f : ps F' f = ps P' f := by
    calc
      ps F' f = ps (Epre R') f := ps_of_prefix he.pre hfF
      _ = ps P' f := hE'f
  have hF'f1 : ps F' (f + 1) = ps P' (f + 1) := by
    calc
      ps F' (f + 1) = ps (Epre R') (f + 1) :=
        ps_of_prefix he.pre hf1F
      _ = ps P' (f + 1) := hE'f1

  /- The current live path has the record prefix through the two cells of its
     lowest glue. -/
  have hYp : ps Y p = ps P p := by
    change (tl Y p).1 = (tl P p).1
    exact congrArg Prod.fst (hc.pre p hple)
  have hYp1 : ps Y (p + 1) = ps P (p + 1) := by
    change (tl Y (p + 1)).1 = (tl P (p + 1)).1
    exact congrArg Prod.fst (hc.pre (p + 1) hpk)

  have hYEast : ps Y p = ps F' (f + 1) := by
    calc
      ps Y p = ps P p := hYp
      _ = ps P' (f + 1) := hEast
      _ = ps F' (f + 1) := hF'f1.symm
  have hcontact₀ : ps Y (p + 1) = ps F' f := by
    calc
      ps Y (p + 1) = ps P (p + 1) := hYp1
      _ = ps P' f := hWest
      _ = ps F' f := hF'f.symm

  /- Take the last contact of `Y` with the finite prefix `F'[0..f]`. -/
  obtain ⟨b, v, hpb, hbY, hvf, hpos, hlast⟩ :=
    DLastContact.last_contact_exists F' Y f (p + 1) f hpY le_rfl hcontact₀
  have hvF : v < F'.length := by omega
  have hpb' : p < b := by omega

  have hdisj :
      ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F' a := by
    intro y a hy hyY hav
    exact hlast y a hy hyY (by omega)

  /- The old prefix is a low path grown from the seed. -/
  have hE'grows : GrowsFrom S S.seedState (Epre R') := by
    simpa only [Epre] using SPrep.rec_grows R'
  have hF'ne : F' ≠ [] := by
    intro hnil
    have hzero : F'.length = 0 := by simp [hnil]
    omega
  have hF'grows : GrowsFrom S S.seedState F' :=
    SKey.grows_prefix hE'grows he.pre hF'ne
  have hE'low : NowhereHSuccessful m (Epre R') := by
    simpa only [Epre] using R'.low
  have hF'low : NowhereHSuccessful m F' :=
    SKey.low_prefix hE'low he.pre

  obtain ⟨Q, hQ⟩ : ∃ Q : List (PTile Label),
      Q = DSplice.splice F' Y v b := ⟨_, rfl⟩

  have hQlive₀ :
      F'.take (v + 1) ++ Y.drop (b + 1) ∈ MinDepth.Live S m α :=
    SKey.splice_live hF'grows hF'low he.inα hc.live hvF hbY hpos hdisj
  have hQlive : Q ∈ MinDepth.Live S m α := by
    rw [hQ]
    exact hQlive₀

  /- The edge `p` is also the lowest `ℓ`-glue of `Y`. -/
  have htpos : 1 ≤ tdep R := by
    unfold tdep
    exact SKey.depth_pos (SPrep.rec_beyond R)
  have hyYP : yOn Y (ell2 S m) = yOn P (ell2 S m) := by
    have h := hc.yclass.2 1 le_rfl htpos
    rw [Profile.y_one (ell2 S m) Y, Profile.y_one (ell2 S m) P] at h
    exact h
  have hmidYP : mid2 Y p = mid2 P p := by
    unfold mid2
    rw [hYp, hYp1]
  have hpYX : mid2 Y p 0 = ell2 S m := by
    rw [hmidYP]
    exact hpP.2.1
  have hpYY :
      yOn Y (ell2 S m) = ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by
    calc
      yOn Y (ell2 S m) = yOn P (ell2 S m) := hyYP
      _ = ((mid2 P p 1 : ℤ) : WithTop ℤ) := Profile.yOn_eq hpP
      _ = ((mid2 Y p 1 : ℤ) : WithTop ℤ) := by rw [hmidYP]
  have hpYvis : VisibleGlueOn Y (ell2 S m) p :=
    SKey.glueOn_of_yOn hpY hpYX hpYY

  have hE'path : IsPath S (Epre R') := by
    simpa only [Epre] using SPrep.rec_path R'
  have hE'fmid : mid2 (Epre R') f = mid2 P' f := by
    unfold mid2
    rw [hE'f, hE'f1]
  have hbaseE : mid2 (Epre R') f 1 = mid2 P p 1 := by
    calc
      mid2 (Epre R') f 1 = mid2 P' f 1 := congrFun hE'fmid 1
      _ = mid2 P p 1 := hmid1

  have hQlen :
      Q.length = v + 1 + (Y.length - (b + 1)) := by
    rw [hQ]
    exact DSplice.length_splice F' Y v b hvF

  /- Every glue of the splice on `ℓ` is strictly above the common old
     lowest glue.  Before the seam it is an `E'` glue of index `< f`; at or
     after the seam it is a `Y` glue of index `≥ b > p`. -/
  have hQabove :
      ∀ j, j + 1 < Q.length → mid2 Q j 0 = ell2 S m →
        mid2 P p 1 < mid2 Q j 1 := by
    intro j hjQ hjX
    by_cases hjv : j < v
    · have hjF : j + 1 < F'.length := by omega
      have hQF : mid2 Q j = mid2 F' j := by
        rw [hQ]
        exact DSplice.mid2_splice_lt F' Y v b j hvF hjv
      have hFE : mid2 F' j = mid2 (Epre R') j :=
        mid2_of_prefix he.pre hjF
      have hjE : j + 1 < (Epre R').length := by
        have hlen := length_le_of_prefix he.pre
        omega
      have hjXE : mid2 (Epre R') j 0 = ell2 S m := by
        calc
          mid2 (Epre R') j 0 = mid2 F' j 0 := congrFun hFE.symm 0
          _ = mid2 Q j 0 := congrFun hQF.symm 0
          _ = ell2 S m := hjX
      have hlt := SPrep.lowest_lt hE'path hfE hjE hjXE (by omega)
      calc
        mid2 P p 1 = mid2 (Epre R') f 1 := hbaseE.symm
        _ < mid2 (Epre R') j 1 := hlt
        _ = mid2 F' j 1 := congrFun hFE.symm 1
        _ = mid2 Q j 1 := congrFun hQF.symm 1
    · have hvj : v ≤ j := Nat.le_of_not_gt hjv
      have hQY : mid2 Q j = mid2 Y (b + (j - v)) := by
        rw [hQ]
        exact DSplice.mid2_splice_ge F' Y v b j hvF hpos.symm hvj
      have hrY : b + (j - v) + 1 < Y.length := by
        omega
      have hrX : mid2 Y (b + (j - v)) 0 = ell2 S m := by
        calc
          mid2 Y (b + (j - v)) 0 = mid2 Q j 0 := congrFun hQY.symm 0
          _ = ell2 S m := hjX
      have hlt := SPrep.lowest_lt hYpath hpYvis hrY hrX (by omega)
      calc
        mid2 P p 1 = mid2 Y p 1 := congrFun hmidYP.symm 1
        _ < mid2 Y (b + (j - v)) 1 := hlt
        _ = mid2 Q j 1 := congrFun hQY.symm 1

  have hQyOn :
      ((mid2 P p 1 : ℤ) : WithTop ℤ) < yOn Q (ell2 S m) :=
    SKey.lt_yOn hQabove
  have hprofile : y (ell2 S m) P 1 < y (ell2 S m) Q 1 := by
    rw [Profile.y_one (ell2 S m) P, Profile.y_one (ell2 S m) Q,
      Profile.yOn_eq hpP]
    exact hQyOn

  have hkey : KeyBefore (ell2 S m) w Q L :=
    SKey.keyBefore_of_profile
      (x2 := ell2 S m) (w := w) (t := tdep R)
      (P := P) (L := L) (Q := Q)
      hc.tw hc.inclass (r := 1) le_rfl htpos
      (fun s hs1 hsr => by omega)
      (fun hr => by omega)
      hprofile

  exact SKey.not_live hc.first hQlive hkey

end MW17.LemmaS
