/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Dominant

/-!
# MRW20 region `D` inside the workspace `C` (row 31a)

MRW20 PLAN v10 §2 row **31a** (mrw. 1296–1297, nesting scope SL2(c)): "since each of the five
curves used to define `d` are in `C` … `D` is a subset of `C`".  On the carrier the nesting
theorem G1.11 needs every cut edge of `d` to be a cut edge of `c` or to have both flanking
cells right of `c`, and one cell left of both cuts.  The cut steps of `d` from its core on are
cut steps of `c` (the core of `d` is a slice of that of `c`, the north tails coincide); the
south tail `l^j` below glue `j` is strictly right of `c` (it avoids `c` by the south
visibility of glue `j`, and lies east of `l^i`, G1.18).  A cell far west is left of both.
Module map §5.2 (`MRW20/RegionD`).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section RegionD

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem IsShield.cutD_m (h : IsShield S P i j k) : h.cutD.m = 4 * (k - j) := glueCut_m

theorem IsShield.cut_m (h : IsShield S P i j k) : h.cut.m = 4 * (k - i) := glueCut_m

/-- The core of `d` is the slice of the core of `c` after glue `j`. -/
theorem IsShield.cutD_core (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * (k - j)) :
    h.cutD.core.pt t = h.cut.core.pt (t + 4 * (j - i)) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  show (glueCore (positionPath P) h.le_jk h.len_pos).pt t =
    (glueCore (positionPath P) h.lt_ik.le h.len_pos).pt (t + 4 * (j - i))
  rw [glueCore_pt _ _ _ ht, glueCore_pt _ _ _ (by omega)]
  congr 1
  omega

/-- From its core on, the chain of `d` is the chain of `c` shifted by `4(j − i)`. -/
theorem IsShield.cutD_cutPt (h : IsShield S P i j k) {t : ℤ} (ht : 0 ≤ t) :
    h.cutD.cutPt t = h.cut.cutPt (t + 4 * ((j : ℤ) - i)) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hmc := h.cut_m
  have hmd := h.cutD_m
  by_cases htm : t ≤ h.cutD.m
  · rw [h.cutD.cutPt_core ht htm, h.cut.cutPt_core (by omega) (by rw [hmc]; rw [hmd] at htm; omega),
      h.cutD_core (by rw [hmd] at htm; omega)]
    congr 1
    omega
  · rw [h.cutD.cutPt_ray1 (by omega), h.cut.cutPt_ray1 (by rw [hmc]; rw [hmd] at htm; omega)]
    have e1 : h.cutD.core.pt h.cutD.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    have e2 : h.cut.core.pt h.cut.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1, e2]
    have hc1 : h.cutD.d1.coefficient = 1 := rfl
    have hc2 : h.cut.d1.coefficient = 1 := rfl
    rw [hc1, hc2, hmc, hmd]
    refine Prod.ext rfl ?_
    show _ + 1 * (t - ((4 * (k - j) : ℕ) : ℤ)) = _ + 1 *
        (t + 4 * ((j : ℤ) - i) - ((4 * (k - i) : ℕ) : ℤ))
    push_cast [Nat.cast_sub hjk, Nat.cast_sub h.lt_ik.le]
    ring

/-- **Row 31a — `D ⊆ C`** (mrw. 1296–1297; G1.11 nesting, mixed tails).  The closed region
`D` (right shore of `d`) is contained in the workspace `C` (right shore of `c`). -/
theorem IsShield.regionD_subset (h : IsShield S P i j k) : h.regionD ⊆ h.workspace := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hv := h.vector_east
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  have VP : ∀ n, n < P.nodes.length → (positionPath P).vertexAt n = pathPos P n :=
    fun n hn => positionPath_vertexAt P hn
  have hmidj : h.cutD.core.pt 0 = (4 * pathPos P j 0 + 2, 4 * pathPos P j 1) := by
    have e : h.cutD.core.pt 0 =
        scale4Midpoint ((positionPath P).vertexAt j) ((positionPath P).vertexAt (j + 1)) :=
      glueCut_start
    rw [e, VP j (by omega), VP (j + 1) (by omega)]
    simp only [scale4Midpoint, hxj, hyj, Prod.mk.injEq]
    constructor <;> ring
  -- the south tail of `d` avoids `c`
  have offRay : ∀ y : ℤ, y < 4 * pathPos P j 1 →
      ¬h.cut.OnCut (4 * pathPos P j 0 + 2, y) := by
    intro y hy hon
    rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr0 | hr1
    · obtain ⟨s, hs, hhit⟩ := microWalk_hits (positionPath P)
        (by rw [positionPath_length]; omega) (t := t) (by rw [positionPath_length]; omega)
      rw [he] at hhit
      exact h.vis_j.2 s (pathObstacles_subset S P hs) _ ((onOpenRay_south_iff _ _).mpr
        ⟨by simp only [scale4Midpoint]; omega, by simp only [scale4Midpoint]; omega⟩) hhit
    · rw [onOpenRay_vert_iff, VP i (by omega), VP (i + 1) (by omega)] at hr0
      obtain ⟨-, hxi, -⟩ := (gluePoints_east_iff P i).mp h.east_i
      have := hr0.1
      simp only [scale4Midpoint] at this
      omega
    · rw [onOpenRay_vert_iff, VP k (by omega), VP (k + 1) hk] at hr1
      have hc : AxisSign.positive.coefficient = 1 := rfl
      rw [hc] at hr1
      obtain ⟨hx1, hx2⟩ := hr1
      simp only [scale4Midpoint] at hx1 hx2
      exact h.vis_j.2 _ (pathObstacles_subset S P (bond_mem P hk)) _
        ((onOpenRay_south_iff _ _).mpr ⟨by simp only [scale4Midpoint]; omega,
          by simp only [scale4Midpoint]; omega⟩) (hits_mid (pathPos_adjacent P hk))
  have rightRay : ∀ y : ℤ, y < 4 * pathPos P j 1 →
      h.cut.StrictRight (4 * pathPos P j 0 + 2, y) := by
    intro y hy
    exact south_strictRight h.cut rfl rfl (by rw [h.cut_X0]; dsimp only; omega)
      (fun r => offRay _ (by dsimp only; omega))
  -- every cut edge of `d` is a right edge of `c`
  have hcurve : h.cut.CurveInClosedRight h.cutD := by
    rintro e ⟨t, he⟩
    by_cases ht : 0 ≤ t
    · left
      refine ⟨t + 4 * ((j : ℤ) - i), ?_⟩
      rw [← h.cutD_cutPt ht, show t + 4 * ((j : ℤ) - i) + 1 = (t + 1) + 4 * ((j : ℤ) - i) by ring,
        ← h.cutD_cutPt (by omega)]
      exact he
    · right
      have hq : h.cutD.cutPt t = (4 * pathPos P j 0 + 2, 4 * pathPos P j 1 + t) := by
        rw [h.cutD.cutPt_ray0 (by omega)]
        unfold TwoEndedCut.X0 TwoEndedCut.y0
        rw [hmidj]
        have hd : h.cutD.d0.coefficient = -1 := rfl
        rw [hd]
        refine Prod.ext rfl ?_
        show 4 * pathPos P j 1 + -1 * -t = 4 * pathPos P j 1 + t
        ring
      have hR := rightRay (4 * pathPos P j 1 + t) (by omega)
      have hswap : e.Traverses (h.cutD.cutPt (t + 1)) (h.cutD.cutPt t) := by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      rw [hq] at hswap
      obtain ⟨f1, f2, -⟩ := h.cut.flank_parity_of_offcut hswap hR.1
      exact ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hR.2,
        by unfold TwoEndedCut.RightCell; rw [f2]; exact hR.2⟩
  -- a cell left of both cuts
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ t ≤ h.cut.m, B ≤ (h.cut.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1|), fun t ht => ?_⟩
    have h1 : |(h.cut.core.pt t).1| ≤ ∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| :=
      Finset.single_le_sum (f := fun t => |(h.cut.core.pt t).1|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have h2 := neg_abs_le (h.cut.core.pt t).1
    linarith
  have hwc : h.cut.LeftCell (B - 1, 0) :=
    (h.cut.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB t ht; dsimp only; omega)
  have hwd : h.cutD.LeftCell (B - 1, 0) := by
    refine (h.cutD.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => ?_)
    have ht' : t ≤ 4 * (k - j) := by rw [h.cutD_m] at ht; exact ht
    rw [h.cutD_core ht']
    have := hB (t + 4 * (j - i)) (by rw [h.cut_m]; omega)
    dsimp only
    omega
  have hmix : h.cut.d0 ≠ h.cut.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have hmixd : h.cutD.d0 ≠ h.cutD.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  exact fun p hp => (h.cut.g1_11 h.cutD hmix hmixd hcurve _ hwc hwd).2.2.1 p hp

end RegionD

end MRW20
end Tile
