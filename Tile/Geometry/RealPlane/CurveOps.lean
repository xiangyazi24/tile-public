/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.PrintedCurves
import Tile.MRW20.Dominant
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-plane curve operations and the selected oblique ray

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 32 theorems, axioms propext,
Classical.choice, Quot.sound. MRW20 section 2.5.2 uses an arbitrary real interval, not the
normalized [0,1] clock of Printed.printedConcat. The translation of the second curve
is exactly t ↦ t + (c - b). Reversal is t ↦ -t on the negated interval.

The oblique ray is expressed at the ordinary real tile-coordinate scale.
The existing discrete H4 functional is at four times this scale; dividing
H4 by 4 * v_x gives the ray's intersection height at x_i + 1/2.

The counterexample at the end concerns the printed claim that the ray
through P_(i+1) always starts on the south glue ray. It is the S18 defect.
-/

namespace Tile.Geometry.RealPlane

open Set
open MRW20 ATAM ATAM.Paths

noncomputable section

/-! ## Arbitrary-interval curves -/

/-- The paper's first domain is [a,b] or (a,b]. -/
def paperFirstDomain (a b : ℝ) (openStart : Bool) : Set ℝ :=
  if openStart then Set.Ioc a b else Set.Icc a b

/-- The paper's second domain is [c,d] or [c,d). -/
def paperSecondDomain (c d : ℝ) (openEnd : Bool) : Set ℝ :=
  if openEnd then Set.Ico c d else Set.Icc c d

/-- MRW20's concatenation, using the first curve's (unscaled) clock.
The second input time at t is t + (c - b). -/
def paperConcat (C D : ℝ → Plane) (b c : ℝ) : ℝ → Plane :=
  fun t => if t ≤ b then C t else D (t + (c - b))

/-- Precisely the union of the two original, shifted parameter domains.
The first piece owns the seam t=b. -/
def paperConcatDomain (a b c d : ℝ)
    (openStart openEnd : Bool) : Set ℝ :=
  paperFirstDomain a b openStart ∪
    {t | t + (c - b) ∈ paperSecondDomain c d openEnd}

theorem paperConcat_left (C D : ℝ → Plane) (b c t : ℝ)
    (h : t ≤ b) : paperConcat C D b c t = C t := by
  simp [paperConcat, h]

theorem paperConcat_right (C D : ℝ → Plane) (b c t : ℝ)
    (h : b < t) :
    paperConcat C D b c t = D (t + (c - b)) := by
  simp [paperConcat, not_le.mpr h]

theorem paperConcat_at_seam (C D : ℝ → Plane) (b c : ℝ) :
    paperConcat C D b c b = C b := by
  simp [paperConcat]

theorem paperConcat_at_seam_right
    (C D : ℝ → Plane) (b c : ℝ) (h : C b = D c) :
    paperConcat C D b c b = D c := by
  rw [paperConcat_at_seam, h]

/-- The closed-domain special case is exactly [a,b+d-c]. -/
theorem paperConcatDomain_closed (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) :
    paperConcatDomain a b c d false false =
      Set.Icc a (b + (d - c)) := by
  ext t
  simp only [paperConcatDomain, paperFirstDomain, paperSecondDomain,
    ite_false, Set.mem_union, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, by linarith [h.2, hcd]⟩
    · exact ⟨by linarith [h.1, hab], by linarith [h.2]⟩
  · intro h
    by_cases hb : t ≤ b
    · exact Or.inl ⟨h.1, hb⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- A total-function continuity adapter: matching endpoints are essential.
No implicit reparametrization is performed. -/
theorem paperConcat_continuous
    (C D : ℝ → Plane) (b c : ℝ)
    (hC : Continuous C) (hD : Continuous D)
    (hmatch : C b = D c) :
    Continuous (paperConcat C D b c) := by
  have hleft :
      ContinuousOn (paperConcat C D b c) (Set.Iic b) := by
    exact hC.continuousOn.congr
      (fun t ht => paperConcat_left C D b c t ht)
  have hshift : Continuous (fun t : ℝ => t + (c - b)) :=
    continuous_id.add continuous_const
  have hrightEq :
      ∀ t ∈ Set.Ici b,
        paperConcat C D b c t = D (t + (c - b)) := by
    intro t ht
    by_cases heq : t = b
    · subst t
      rw [paperConcat_at_seam, hmatch]
      congr 1
      ring
    · exact paperConcat_right C D b c t
        (lt_of_le_of_ne ht (Ne.symm heq))
  have hright :
      ContinuousOn (paperConcat C D b c) (Set.Ici b) := by
    exact (hD.comp hshift).continuousOn.congr
      (fun t ht => hrightEq t ht)
  have hcover :
      Set.Iic b ∪ Set.Ici b = (Set.univ : Set ℝ) := by
    ext t
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici,
      Set.mem_univ, iff_true]
    exact le_total t b
  have h := hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
  rw [hcover] at h
  exact continuousOn_univ.mp h

/-- On closed intervals the carrier of the concatenation is exactly the
union of the two carriers, including the shared seam. -/
theorem paperConcat_image_closed
    (C D : ℝ → Plane) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hmatch : C b = D c) :
    paperConcat C D b c '' Set.Icc a (b + (d - c)) =
      C '' Set.Icc a b ∪ D '' Set.Icc c d := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases Set.mem_Icc.mp ht with ⟨hta, htd⟩
    by_cases hb : t ≤ b
    · exact Or.inl ⟨t, ⟨hta, hb⟩,
        (paperConcat_left C D b c t hb).symm⟩
    · have hbt : b < t := lt_of_not_ge hb
      refine Or.inr
        ⟨t + (c - b), ⟨by linarith only [hbt],
          by linarith only [htd]⟩, ?_⟩
      exact (paperConcat_right C D b c t hbt).symm
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t, ⟨ht.1, by linarith [ht.2, hcd]⟩, ?_⟩
      exact paperConcat_left C D b c t ht.2
    · let u : ℝ := t - (c - b)
      have hu : u ∈ Set.Icc a (b + (d - c)) := by
        dsimp [u]
        exact ⟨by linarith [hab, ht.1], by linarith [ht.2]⟩
      refine ⟨u, hu, ?_⟩
      by_cases heq : t = c
      · subst t
        have hub : u = b := by dsimp [u]; ring
        rw [hub, paperConcat_at_seam]
        exact hmatch
      · have htc : c < t :=
          lt_of_le_of_ne ht.1 (Ne.symm heq)
        have hbu : b < u := by dsimp [u]; linarith
        rw [paperConcat_right C D b c u hbu]
        have he : u + (c - b) = t := by dsimp [u]; ring
        rw [he]

/-! ## Reversal on the original, non-normalized interval -/

/-- The exact reversal in section 2.5.2: C^←(t) = C(-t). -/
def paperReverse (C : ℝ → Plane) : ℝ → Plane :=
  fun t => C (-t)

theorem paperReverse_domain_iff (a b t : ℝ) :
    t ∈ Set.Icc (-b) (-a) ↔
      -t ∈ Set.Icc a b := by
  simp only [Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith

theorem paperReverse_openStart_domain_iff (a b t : ℝ) :
    t ∈ Set.Ico (-b) (-a) ↔
      -t ∈ Set.Ioc a b := by
  simp only [Set.mem_Ico, Set.mem_Ioc]
  constructor <;> intro h <;> constructor <;> linarith

theorem paperReverse_openEnd_domain_iff (a b t : ℝ) :
    t ∈ Set.Ioc (-b) (-a) ↔
      -t ∈ Set.Ico a b := by
  simp only [Set.mem_Ioc, Set.mem_Ico]
  constructor <;> intro h <;> constructor <;> linarith

theorem paperReverse_reverse (C : ℝ → Plane) :
    paperReverse (paperReverse C) = C := by
  funext t
  simp [paperReverse]

theorem paperReverse_continuous (C : ℝ → Plane)
    (hC : Continuous C) : Continuous (paperReverse C) := by
  unfold paperReverse
  exact hC.comp continuous_neg

theorem paperReverse_image (C : ℝ → Plane) (a b : ℝ) :
    paperReverse C '' Set.Icc (-b) (-a) =
      C '' Set.Icc a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, (paperReverse_domain_iff a b t).mp ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨-t, ?_, ?_⟩
    · exact (paperReverse_domain_iff a b (-t)).mpr
        (by simpa using ht)
    · simp [paperReverse]

/-- If a paper arc is defined on [a,b], its reversed start is the old end. -/
theorem paperReverse_at_start (C : ℝ → Plane) (a b : ℝ) :
    paperReverse C (-b) = C b := by simp [paperReverse]

theorem paperReverse_at_finish (C : ℝ → Plane) (a b : ℝ) :
    paperReverse C (-a) = C a := by simp [paperReverse]

/-! ## The bridge to the existing normalized Printed clock -/

/-- For two matched normalized pieces, the existing equal-subdivision
concatenation is the paper's arbitrary-interval concatenation of the
two rescaled half-interval curves. This is an equality on [0,1]. -/
theorem printedConcat_pair_paperClock
    (f : Fin 2 → ℝ → Plane) (hmatch : Printed.EndpointMatched f)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Printed.printedConcat 2 f t =
      paperConcat
        (fun s => f ⟨0, by decide⟩ (2 * s))
        (fun s => f ⟨1, by decide⟩ (2 * s))
        (1 / 2) 0 t := by
  by_cases hleft : t ≤ (1 / 2 : ℝ)
  · have hp : t ∈ Printed.pieceInterval 2
        (⟨0, by decide⟩ : Fin 2) := by
      unfold Printed.pieceInterval
      refine Set.mem_Icc.mpr ⟨?_, ?_⟩
      · simpa [Printed.cutTime] using ht.1
      · simpa [Printed.cutTime] using hleft
    rw [Printed.printedConcat_eq_on_Icc
      (by decide : 0 < 2) f hmatch ⟨0, by decide⟩ hp,
      paperConcat_left _ _ (1 / 2) 0 t hleft]
    simp only [Printed.localParameter, Fin.val_mk, Nat.cast_zero,
      sub_zero, Nat.cast_ofNat]
    congr 1
    ring
  · have hright : (1 / 2 : ℝ) < t := lt_of_not_ge hleft
    have hp : t ∈ Printed.pieceInterval 2
        (⟨1, by decide⟩ : Fin 2) := by
      unfold Printed.pieceInterval
      refine Set.mem_Icc.mpr ⟨?_, ?_⟩
      · simpa [Printed.cutTime] using hright.le
      · simpa [Printed.cutTime] using ht.2
    rw [Printed.printedConcat_eq_on_Icc
      (by decide : 0 < 2) f hmatch ⟨1, by decide⟩ hp,
      paperConcat_right _ _ (1 / 2) 0 t hright]
    simp only [Printed.localParameter, Fin.val_mk,
      Nat.cast_one, Nat.cast_ofNat]
    congr 1
    ring

/-- A two-edge printed path really is a concatenation in the paper clock.
The general k-piece identity E = printedConcat is already in
PrintedCurves.lean; this is its concrete two-piece consequence. -/
theorem printedEmbedding_pair_paperClock
    (a b d : Position 2)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Printed.E a [b, d] t =
      paperConcat
        (fun s => Printed.edgePieces a [b, d]
          ⟨0, by simp⟩ (2 * s))
        (fun s => Printed.edgePieces a [b, d]
          ⟨1, by simp⟩ (2 * s))
        (1 / 2) 0 t := by
  have hmatch : Printed.EndpointMatched
      (Printed.edgePieces a [b, d]) := by
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have hiz : i = 0 := by omega
    subst i
    simp [Printed.edgePieces, Printed.lineSegment, vertexAt]
  calc
    Printed.E a [b, d] t =
        Printed.printedConcat 2 (Printed.edgePieces a [b, d]) t :=
      Printed.E_eq_printedConcat a [b, d] (by simp) ht
    _ = _ :=
      printedConcat_pair_paperClock
        (Printed.edgePieces a [b, d]) hmatch t ht

/-! ## Generic real oblique rays and the selected rho -/

/-- Closed forward ray at arbitrary real base and vector, including t=0. -/
def realObliqueRay (base vector : Plane) : Set Plane :=
  {p | ∃ t : ℝ, 0 ≤ t ∧
    p = (base.1 + t * vector.1, base.2 + t * vector.2)}

theorem realObliqueRay_origin (base vector : Plane) :
    base ∈ realObliqueRay base vector := by
  refine ⟨0, le_rfl, ?_⟩
  simp

theorem realObliqueRay_at (base vector : Plane) {t : ℝ}
    (ht : 0 ≤ t) :
    (base.1 + t * vector.1, base.2 + t * vector.2) ∈
      realObliqueRay base vector :=
  ⟨t, ht, rfl⟩

theorem realObliqueRay_mem_iff (base vector p : Plane) :
    p ∈ realObliqueRay base vector ↔
      ∃ t : ℝ, 0 ≤ t ∧
        p.1 = base.1 + t * vector.1 ∧
        p.2 = base.2 + t * vector.2 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl, rfl⟩
  · rintro ⟨t, ht, hfst, hsnd⟩
    exact ⟨t, ht, Prod.ext hfst hsnd⟩

section DominantRho

variable {Label : Type*} [DecidableEq Label]
variable {law : Model.InteractionLaw (GluePort Label)}

/-- The paper's translation vector P_i P_j, at scale one. -/
def rhoVector (P : TypedPath 2 law) (i j : ℕ) : Plane :=
  (((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ),
   ((pathPos P j 1 - pathPos P i 1 : ℤ) : ℝ))

/-- Height at the source glue column of the ray through P_a.
The factor 4 compensates for Dominant.H4's microgrid convention. -/
def rhoStartHeight (P : TypedPath 2 law) (i j a : ℕ) : ℝ :=
  (H4 P i j (pathPos P a) : ℝ) /
    (4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ))

/-- Intersection of that ray with the line x=x(P_i)+1/2. -/
def rhoStart (P : TypedPath 2 law) (i j a : ℕ) : Plane :=
  ((pathPos P i 0 : ℝ) + 1 / 2, rhoStartHeight P i j a)

/-- The candidate ray through a tile P_a, measured in the real plane. -/
def candidateRho (P : TypedPath 2 law) (i j a : ℕ) :
    Set Plane :=
  realObliqueRay (rhoStart P i j a) (rhoVector P i j)

/-- The selected real ray rho, with origin determined by the dominant tile. -/
def dominantRho (P : TypedPath 2 law) (i j m : ℕ) :
    Set Plane :=
  candidateRho P i j m

/-- Transfer of eligible_iff_ray from its exact rational parameters to
the real ray with the H4-derived origin. This uses no rounding or sampling. -/
theorem candidateRho_contains_eligible
    (P : TypedPath 2 law) {i j k a : ℕ}
    (hv : 0 < pathPos P j 0 - pathPos P i 0)
    (ha : Eligible P i j k a) :
    toReal (pathPos P a) ∈ candidateRho P i j a := by
  obtain ⟨_, _, s, t, _, ht, hx, hy, hH⟩ :=
    (eligible_iff_ray P hv).mp ha
  have hvR :
      (0 : ℝ) <
        4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) := by
    have hv' : (0 : ℝ) <
        ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) := by
      exact_mod_cast hv
    positivity
  have hHr :
      (H4 P i j (pathPos P a) : ℝ) =
        4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) * (s : ℝ) := by
    exact_mod_cast hH
  have hs : rhoStartHeight P i j a = (s : ℝ) := by
    unfold rhoStartHeight
    apply (div_eq_iff (ne_of_gt hvR)).mpr
    nlinarith [hHr]
  change toReal (pathPos P a) ∈
    realObliqueRay (rhoStart P i j a) (rhoVector P i j)
  refine ⟨(t : ℝ), by exact_mod_cast ht, ?_⟩
  apply Prod.ext
  · change (pathPos P a 0 : ℝ) =
        (pathPos P i 0 : ℝ) + 1 / 2 +
          (t : ℝ) * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ)
    have hxR := congrArg (fun q : ℚ => (q : ℝ)) hx
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_one, Rat.cast_ofNat, Int.cast_sub] using hxR
  · change (pathPos P a 1 : ℝ) =
        rhoStartHeight P i j a +
          (t : ℝ) * ((pathPos P j 1 - pathPos P i 1 : ℤ) : ℝ)
    rw [hs]
    exact_mod_cast hy

/-- The dominant tile lies on rho, as a real point rather than only a
rational or microgrid sample. -/
theorem dominantRho_contains_dominant
    (P : TypedPath 2 law) {i j k m : ℕ}
    (hv : 0 < pathPos P j 0 - pathPos P i 0)
    (hm : IsDominant P i j k m) :
    toReal (pathPos P m) ∈ dominantRho P i j m :=
  candidateRho_contains_eligible P hv hm.eligible

/-- The selected ray starts on the closed south glue ray l^i. -/
theorem dominantRho_start_on_glueRay
    (P : TypedPath 2 law) {i j k m : ℕ}
    (hv : 0 < pathPos P j 0 - pathPos P i 0)
    (hm : IsDominant P i j k m) :
    (rhoStart P i j m).1 = (pathPos P i 0 : ℝ) + 1 / 2 ∧
    (rhoStart P i j m).2 ≤ (pathPos P i 1 : ℝ) := by
  constructor
  · rfl
  · change rhoStartHeight P i j m ≤ _
    unfold rhoStartHeight
    have hvR :
        (0 : ℝ) <
          4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) := by
      have hv' : (0 : ℝ) <
          ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) := by
        exact_mod_cast hv
      positivity
    apply (div_le_iff₀ hvR).mpr
    have hbelowR :
        (H4 P i j (pathPos P m) : ℝ) ≤
          4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) *
            (pathPos P i 1 : ℝ) := by
      exact_mod_cast hm.eligible.below
    calc
      (H4 P i j (pathPos P m) : ℝ) ≤
          4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) *
            (pathPos P i 1 : ℝ) := hbelowR
      _ = (pathPos P i 1 : ℝ) *
          (4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ)) :=
        mul_comm _ _

/-- Among all eligible tiles, rho starts at the lowest intersection
height at the source glue column. -/
theorem dominantRho_lowest
    (P : TypedPath 2 law) {i j k m : ℕ}
    (hv : 0 < pathPos P j 0 - pathPos P i 0)
    (hm : IsDominant P i j k m)
    (a : ℕ) (ha : Eligible P i j k a) :
    rhoStartHeight P i j m ≤ rhoStartHeight P i j a := by
  unfold rhoStartHeight
  have hvR :
      (0 : ℝ) <
        4 * ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) := by
    have hv' : (0 : ℝ) <
        ((pathPos P j 0 - pathPos P i 0 : ℤ) : ℝ) := by
      exact_mod_cast hv
    positivity
  apply (div_le_div_iff_of_pos_right hvR).mpr
  exact_mod_cast hm.lowest a ha

/-- All eligible tiles of the same H4 height use the very same real
ray rho (not merely a parallel ray). -/
theorem dominantRho_eq_candidate_of_sameHeight
    (P : TypedPath 2 law) {i j m a : ℕ}
    (heq : H4 P i j (pathPos P a) =
      H4 P i j (pathPos P m)) :
    candidateRho P i j a = dominantRho P i j m := by
  unfold dominantRho candidateRho rhoStart rhoStartHeight
  rw [heq]

/-- On rho, the dominant tile is easternmost among eligible tiles.
The H4 equality is the exact same-ray test. -/
theorem dominantRho_eastmost
    (P : TypedPath 2 law) {i j k m a : ℕ}
    (hm : IsDominant P i j k m)
    (ha : Eligible P i j k a)
    (hsame : H4 P i j (pathPos P a) =
      H4 P i j (pathPos P m)) :
    pathPos P a 0 ≤ pathPos P m 0 :=
  hm.eastmost a ha hsame

end DominantRho

/-! ## Explicit PAPER-GAP: MRW20-S18 -/

/-- A simple four-position path
(0,0) -> (1,0) -> (1,-1) -> (2,-1)
has i=0, j=2, v=(1,-1). The ray through P_(i+1)=(1,0)
meets the source glue column x=1/2 at height +1/2.
Thus the paper's proposed unconditional south-ray witness fails.
Scope: this is only the coordinate arithmetic of the S18 example; it is not
instantiated on a `TypedPath`/`Eligible` object. The repair used by the proof is
`IsShield.exists_dominant` (via `P_j` when `v_y < 0`). -/
theorem printed_candidateRay_southWitness_false :
    ¬ ∃ s t : ℚ,
      s ≤ 0 ∧ 0 ≤ t ∧
        (1 : ℚ) = 1 / 2 + t ∧
        (0 : ℚ) = s - t := by
  rintro ⟨s, t, hs, _, hx, hy⟩
  have ht : t = (1 / 2 : ℚ) := by linarith
  have hss : s = (1 / 2 : ℚ) := by linarith [ht, hy]
  have hpositive : (0 : ℚ) < 1 / 2 := by norm_num
  linarith

end

end Tile.Geometry.RealPlane
