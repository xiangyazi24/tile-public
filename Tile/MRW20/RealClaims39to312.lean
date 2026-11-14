/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RealWorkspace
import Tile.MRW20.RealClaims34to38
import Tile.MRW20.RegionD
import Tile.MRW20.Route.Contacts

/-!
# MRW20 Section 3 real-plane transfers

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 40 theorems, axioms propext,
Classical.choice, Quot.sound. repairs by the controller.
The rays `realDomRay`/`realDomRayShift` are those of `RealClaims34to38.lean`.

Coordinates agree with RealWorkspace: a tile position x is represented by
realPoint (scale4Position x). Full real segments and rays are retained.

The separation and nesting input is the existing discrete proof suite.
Edge incidence and floor-cell parity transfer that input to the real plane.
Closed shores include their carriers; only strict shores are complementary
components (MRW20-S28/S30/S32/S33/S34). Shield visibility uses S02/S03;
the route construction uses S20. No original declaration is changed.

The prefix-side theorem deliberately retains the existing normal form
P.nodes.length = k + 2 required by split_minus.
-/

namespace Tile

open Set Topology
open Geometry Geometry.Planar ATAM ATAM.Paths

namespace Geometry.Planar.TwoEndedCut.RealBridge

open RealPlane

/-- The upper-right floor cell of a point of a canonical grid edge is its
upper/right flank, except possibly at the terminal endpoint. -/
theorem floorCell_on_edge
    (e : UnitEdge) {x : RealPlane.Plane}
    (hx : x ∈ segment ℝ (realPoint e.base) (realPoint e.tip)) :
    floorCell x = e.flankHi ∨ x = realPoint e.tip := by
  classical
  cases e with
  | horizontal p =>
      have hs := (mem_horizontal_segment_iff p x).mp hx
      by_cases ht : x.1 = (p.1 : ℝ) + 1
      · right
        apply Prod.ext
        · simpa [realPoint, pointToReal, UnitEdge.tip] using ht
        · exact hs.1
      · left
        have hf : ⌊x.1⌋ = p.1 :=
          Int.floor_eq_iff.mpr ⟨hs.2.1, lt_of_le_of_ne hs.2.2 ht⟩
        apply Prod.ext
        · exact hf
        · change ⌊x.2⌋ = p.2
          simp only [hs.1, Int.floor_intCast]
  | vertical p =>
      have hs := (mem_vertical_segment_iff p x).mp hx
      by_cases ht : x.2 = (p.2 : ℝ) + 1
      · right
        apply Prod.ext
        · exact hs.1
        · simpa [realPoint, pointToReal, UnitEdge.tip] using ht
      · left
        have hf : ⌊x.2⌋ = p.2 :=
          Int.floor_eq_iff.mpr ⟨hs.2.1, lt_of_le_of_ne hs.2.2 ht⟩
        apply Prod.ext
        · change ⌊x.1⌋ = p.1
          simp only [hs.1, Int.floor_intCast]
        · exact hf

/-- Edge-aware transfer, including every nonlattice point of the edge. -/
theorem realEdge_subset_closedRight
    (κ : TwoEndedCut) (e : UnitEdge) (he : κ.RightEdge e) :
    segment ℝ (realPoint e.base) (realPoint e.tip) ⊆ RealClosedRight κ := by
  classical
  intro x hx
  rcases he with he | he
  · exact Or.inl ⟨e, he, hx⟩
  · by_cases hon : x ∈ realCarrier κ
    · exact Or.inl hon
    · refine Or.inr ⟨hon, ?_⟩
      change κ.sideParity (floorCell x) = κ.leftValue + 1
      rcases floorCell_on_edge e hx with hf | ht
      · rw [hf]
        exact he.2
      · have hoff : ¬κ.OnCut e.tip := by
          intro hp
          apply hon
          rw [ht]
          exact (realPoint_mem_realCarrier_iff κ e.tip).mpr hp
        have htr : e.Traverses e.base e.tip := Or.inl ⟨rfl, rfl⟩
        have hp := κ.cells_at_offcut hoff (flank_incident htr).2.2
        rw [ht]
        change κ.sideParity (floorCell (pointToReal e.tip)) =
          κ.leftValue + 1
        rw [floorCell_pointToReal]
        change κ.pointParity e.tip = κ.leftValue + 1
        exact hp.symm.trans he.2

/-- Oriented endpoint version of the edge-aware transfer. -/
theorem realSegment_subset_closedRight_of_rightEdge
    (κ : TwoEndedCut) {p q : Point} (hpq : UnitStep p q)
    (hedge : ∀ e : UnitEdge, e.Traverses p q → κ.RightEdge e) :
    segment ℝ (realPoint p) (realPoint q) ⊆ RealClosedRight κ := by
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses hpq
  simpa only [realPoint, unitEdge_segment_eq_of_traverses e he] using
    realEdge_subset_closedRight κ e (hedge e he)

/-- Transfer the edge-aware containment of one whole cut in another shore. -/
theorem realCarrier_subset_closedRight
    (κ σ : TwoEndedCut) (hcurve : κ.CurveInClosedRight σ) :
    realCarrier σ ⊆ RealClosedRight κ := by
  rintro x ⟨e, he, hx⟩
  exact realEdge_subset_closedRight κ e (hcurve e he) hx


/-- Real carrier incidence forces incidence of the floor lattice point. -/
theorem floorCell_onCut_of_realCarrier
    (κ : TwoEndedCut) {x : RealPlane.Plane}
    (hx : x ∈ realCarrier κ) : κ.OnCut (floorCell x) := by
  rcases hx with ⟨e, he, hx⟩
  rcases floorCell_on_edge e hx with hf | ht
  · have hb : e.flankHi = e.base := by cases e <;> rfl
    rw [hf, hb]
    exact (κ.cutEdge_endpoints he).1
  · rw [ht]
    change κ.OnCut (floorCell (pointToReal e.tip))
    rw [floorCell_pointToReal]
    exact (κ.cutEdge_endpoints he).2

/-- Strict side membership transfers through the floor cell without losing
the nonlattice points of a ray. -/
theorem realStrictRight_of_floor_strictRight
    (κ : TwoEndedCut) {x : RealPlane.Plane}
    (hx : κ.StrictRight (floorCell x)) :
    x ∈ RealStrictRight κ := by
  refine ⟨?_, hx.2⟩
  intro hon
  exact hx.1 (floorCell_onCut_of_realCarrier κ hon)

/-- The real nesting theorem is a transfer of the cell conclusion of G1.11. -/
theorem realClosedRight_subset_of_curveInClosedRight
    (κ σ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    (hmixσ : σ.d0 ≠ σ.d1) (hc : κ.CurveInClosedRight σ)
    (w : Cell) (hwκ : κ.LeftCell w) (hwσ : σ.LeftCell w) :
    RealClosedRight σ ⊆ RealClosedRight κ := by
  classical
  have hcell := (κ.g1_11 σ hmix hmixσ hc w hwκ hwσ).1
  intro x hx
  rcases hx with hon | ⟨hoffσ, hparσ⟩
  · exact realCarrier_subset_closedRight κ σ hc hon
  · by_cases honκ : x ∈ realCarrier κ
    · exact Or.inl honκ
    · refine Or.inr ⟨honκ, ?_⟩
      change κ.sideParity (floorCell x) = κ.leftValue + 1
      change σ.sideParity (floorCell x) = σ.leftValue + 1 at hparσ
      have labels : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
      rcases labels (κ.sideParity (floorCell x)) κ.leftValue with hleft | hright
      · have hleftσ : σ.sideParity (floorCell x) = σ.leftValue :=
          hcell (floorCell x) hleft
        exact (zmod2_not_self_add_one σ.leftValue
          (hleftσ.symm.trans hparσ)).elim
      · exact hright

/-- South-to-north grid cuts have a common far-west left cell. -/
theorem common_real_leftCell
    (κ σ : TwoEndedCut)
    (hκ : κ.d0 = .negative ∧ κ.d1 = .positive)
    (hσ : σ.d0 = .negative ∧ σ.d1 = .positive) :
    ∃ w : Cell, κ.LeftCell w ∧ σ.LeftCell w := by
  let w : Cell := (min (-horizontalRadius κ) (-horizontalRadius σ), 0)
  refine ⟨w, ?_, ?_⟩
  · apply (κ.g1_7.2.2.2.2.2.2.2 hκ).1
    intro t ht
    have hb := (cutPt_x_bounds κ (t : ℤ)).1
    rw [κ.cutPt_nat ht] at hb
    exact (min_le_left _ _).trans_lt hb
  · apply (σ.g1_7.2.2.2.2.2.2.2 hσ).1
    intro t ht
    have hb := (cutPt_x_bounds σ (t : ℤ)).1
    rw [σ.cutPt_nat ht] at hb
    exact (min_le_right _ _).trans_lt hb

/-- A full real unit segment from a strictly left lattice point remains
strictly left until its possible final contact with the cut. -/
theorem realSegment_strictLeft_of_start
    (κ : TwoEndedCut) {a b : Point}
    (hab : UnitStep a b) (ha : κ.StrictLeft a)
    {x : RealPlane.Plane}
    (hx : x ∈ segment ℝ (realPoint a) (realPoint b))
    (hne : x ≠ realPoint b) : x ∈ RealStrictLeft κ := by
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses hab
  have hxe : x ∈ segment ℝ (pointToReal e.base) (pointToReal e.tip) := by
    simpa only [realPoint, unitEdge_segment_eq_of_traverses e he] using hx
  have endpoint : ∀ p : Point, p = e.base ∨ p = e.tip → p = a ∨ p = b := by
    intro p hp
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact Or.symm hp
  have hnot : ¬κ.isCutEdge e := by
    intro hc
    exact ha.1 (κ.onCut_of_cutEdge he hc).1
  have hoff : x ∉ realCarrier κ := by
    rintro ⟨f, hf, hxf⟩
    rcases unitEdge_segment_intersection hxe hxf with hef |
      ⟨p, hxp, hpe, hpf⟩
    · exact hnot (hef.symm ▸ hf)
    · have hp : κ.OnCut p := by
        rcases hpf with rfl | rfl
        · exact (κ.cutEdge_endpoints hf).1
        · exact (κ.cutEdge_endpoints hf).2
      rcases endpoint p hpe with hpa | hpb
      · exact ha.1 (hpa ▸ hp)
      · exact hne (hxp.trans (congrArg pointToReal hpb))
  rcases floorCell_on_edge e hxe with hfloor | htip
  · refine ⟨hoff, ?_⟩
    change κ.sideParity (floorCell x) = κ.leftValue
    rw [hfloor]
    exact (κ.cells_at_offcut ha.1 (flank_incident he).1.2).trans ha.2
  · rcases endpoint e.tip (Or.inr rfl) with hpa | hpb
    · have hxa : x = realPoint a := htip.trans (congrArg realPoint hpa)
      rw [hxa]
      exact (strictLeft_realPoint_iff κ).mp ha
    · exact (hne (htip.trans (congrArg realPoint hpb))).elim

end Geometry.Planar.TwoEndedCut.RealBridge

namespace MRW20

open Geometry.Planar.TwoEndedCut.RealBridge

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k m : ℕ}

/-- Coordinate form of membership in the shifted real dominant ray
(`realDomRayShift`, `RealClaims34to38.lean`). -/
theorem mem_realDomRayShift_iff_le {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i j m : ℕ) (n : ℤ) (x : RealPlane.Plane) :
    x ∈ realDomRayShift P i j m n ↔
      x.1 = ((4 * (pathPos P m 0 + n *
        (pathPos P j 0 - pathPos P i 0)) : ℤ) : ℝ) ∧
      x.2 ≤ ((4 * (pathPos P m 1 + n *
        (pathPos P j 1 - pathPos P i 1)) : ℤ) : ℝ) := by
  change x.1 = ((domRayShiftBase P i j m n).1 : ℝ) ∧
      0 ≤ ((AxisSign.negative.coefficient : ℤ) : ℝ) *
        (x.2 - ((domRayShiftBase P i j m n).2 : ℝ)) ↔ _
  simp only [domRayShiftBase, AxisSign.coefficient, Int.cast_neg, Int.cast_one,
    neg_one_mul, neg_nonneg, sub_nonpos]

/-- The spatial carrier of a path interval, with every real point of every
micro edge included. The clock does not enter any containment assertion. -/
noncomputable def realMicroArc {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (a b : ℕ) : Set RealPlane.Plane :=
  {x | (∃ t, 4 * a ≤ t ∧ t ≤ 4 * b ∧ x = realPoint (embPt P t)) ∨
    ∃ t, 4 * a ≤ t ∧ t < 4 * b ∧
      x ∈ segment ℝ (realPoint (embPt P t)) (realPoint (embPt P (t + 1)))}

noncomputable def IsShield.realDominantCut (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) : Set RealPlane.Plane :=
  realCarrier (h.dominantCut hm)

noncomputable def IsShield.realCPlus (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) : Set RealPlane.Plane :=
  h.realWorkspace ∩ RealClosedRight (h.dominantCut hm)

noncomputable def IsShield.realCMinus (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) : Set RealPlane.Plane :=
  (h.realWorkspace \ h.realCPlus hm) ∪ realDomRay P m

noncomputable def IsShield.realCutD (h : IsShield S P i j k) :
    Set RealPlane.Plane :=
  realCarrier h.cutD

noncomputable def IsShield.realRegionD (h : IsShield S P i j k) :
    Set RealPlane.Plane :=
  RealClosedRight h.cutD

theorem mem_domRay_iff_realDomRay
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (m : ℕ) (p : Point) :
    p ∈ domRay P m ↔ realPoint p ∈ realDomRay P m :=
  (realPoint_mem_realDomRay_iff P m p).symm

theorem IsShield.mem_cPlus_iff_realCPlus (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) (p : Point) :
    p ∈ h.cPlus hm ↔ realPoint p ∈ h.realCPlus hm := by
  exact and_congr (h.mem_workspace_iff_realWorkspace p)
    (closedRight_realPoint_iff (h.dominantCut hm))

theorem IsShield.mem_cMinus_iff_realCMinus (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) (p : Point) :
    p ∈ h.cMinus hm ↔ realPoint p ∈ h.realCMinus hm := by
  exact or_congr
    (and_congr (h.mem_workspace_iff_realWorkspace p)
      (not_congr (h.mem_cPlus_iff_realCPlus hm p)))
    (mem_domRay_iff_realDomRay P m p)

theorem IsShield.mem_regionD_iff_realRegionD (h : IsShield S P i j k)
    (p : Point) :
    p ∈ h.regionD ↔ realPoint p ∈ h.realRegionD := by
  change h.cutD.ClosedRight p ↔ realPoint p ∈ RealClosedRight h.cutD
  exact closedRight_realPoint_iff h.cutD

/-- The corrected B.3 statement applies to the dominant cut. Its components
are the strict shores; C-plus includes the boundary (S28/S30/S32/S33/S34). -/
theorem IsShield.realDominantCut_sides (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) :
    CorrectedBThree (h.dominantCut hm)
      (westAnchor (h.dominantCut hm)) (eastAnchor (h.dominantCut hm)) :=
  theoremBThreeCorrected_canonical (h.dominantCut hm) rfl rfl

/-! ## The dominant closed shore is contained in the workspace -/

theorem IsShield.dominantCut_core_shift (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) {t : ℕ} (ht : t ≤ 4 * (k - m) + 2) :
    (h.dominantCut hm).core.pt t =
      h.cut.core.pt (t + (4 * m - (4 * i + 2))) := by
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  change (h.domCore hm).pt t =
    (glueCore (positionPath P) h.lt_ik.le h.len_pos).pt
      (t + (4 * m - (4 * i + 2)))
  rw [h.domCore_pt hm ht, glueCore_pt _ _ _ (by omega)]
  change embPt P (4 * m + t) =
    embPt P (4 * i + 2 + (t + (4 * m - (4 * i + 2))))
  congr 1
  omega

theorem IsShield.dominantCut_cutPt_shift (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) {z : ℤ} (hz : 0 ≤ z) :
    (h.dominantCut hm).cutPt z =
      h.cut.cutPt (z + ((4 * m - (4 * i + 2) : ℕ) : ℤ)) := by
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  have hmc := h.cut_m
  have hmd : (h.dominantCut hm).m = 4 * (k - m) + 2 := h.domCore_len hm
  by_cases hzm : z ≤ (h.dominantCut hm).m
  · rw [(h.dominantCut hm).cutPt_core hz hzm,
      h.cut.cutPt_core (by omega) (by rw [hmc]; rw [hmd] at hzm; omega),
      h.dominantCut_core_shift hm (by rw [hmd] at hzm; omega)]
    congr 1
    omega
  · have hend : (h.dominantCut hm).core.pt (h.dominantCut hm).m =
        h.cut.core.pt h.cut.m := by
      rw [hmd, h.dominantCut_core_shift hm le_rfl]
      congr 1
      omega
    rw [(h.dominantCut hm).cutPt_ray1 (by omega),
      h.cut.cutPt_ray1 (by rw [hmc]; rw [hmd] at hzm; omega)]
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [hend]
    have hd : (h.dominantCut hm).d1.coefficient = 1 := rfl
    have hc : h.cut.d1.coefficient = 1 := rfl
    rw [hd, hc]
    refine Prod.ext rfl ?_
    change (h.cut.core.pt h.cut.m).2 + 1 * (z - ((h.dominantCut hm).m : ℤ)) =
      (h.cut.core.pt h.cut.m).2 +
        1 * (z + ((4 * m - (4 * i + 2) : ℕ) : ℤ) - (h.cut.m : ℤ))
    rw [hmd, hmc]
    omega

theorem IsShield.dominantCut_curveInClosedRight (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) :
    h.cut.CurveInClosedRight (h.dominantCut hm) := by
  have hk := h.lt_len
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  have hstart : (h.dominantCut hm).core.pt 0 =
      scale4Position (pathPos P m) := by
    change (h.domCore hm).pt 0 = _
    rw [h.domCore_pt hm (Nat.zero_le _), add_zero, embPt_tile P (by omega)]
  rintro e ⟨z, he⟩
  by_cases hz : 0 ≤ z
  · left
    refine ⟨z + ((4 * m - (4 * i + 2) : ℕ) : ℤ), ?_⟩
    rw [← h.dominantCut_cutPt_shift hm hz,
      show z + ((4 * m - (4 * i + 2) : ℕ) : ℤ) + 1 =
        (z + 1) + ((4 * m - (4 * i + 2) : ℕ) : ℤ) by ring,
      ← h.dominantCut_cutPt_shift hm (by omega)]
    exact he
  · right
    have hq : (h.dominantCut hm).cutPt z =
        (4 * pathPos P m 0, 4 * pathPos P m 1 + z) := by
      rw [(h.dominantCut hm).cutPt_ray0 (by omega)]
      unfold TwoEndedCut.X0 TwoEndedCut.y0
      rw [hstart]
      have hd : (h.dominantCut hm).d0.coefficient = -1 := rfl
      rw [hd]
      refine Prod.ext rfl ?_
      change 4 * pathPos P m 1 + -1 * -z = 4 * pathPos P m 1 + z
      ring
    have hR : h.cut.StrictRight
        (4 * pathPos P m 0, 4 * pathPos P m 1 + z) := by
      apply (h.claim37 hm).2
      · exact ⟨rfl, by dsimp only; omega⟩
      · intro heq
        have hy := congrArg Prod.snd heq
        simp only [scale4Position] at hy
        omega
    have hswap : e.Traverses ((h.dominantCut hm).cutPt (z + 1))
        ((h.dominantCut hm).cutPt z) := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    rw [hq] at hswap
    obtain ⟨f1, f2, _⟩ := h.cut.flank_parity_of_offcut hswap hR.1
    exact ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hR.2,
      by unfold TwoEndedCut.RightCell; rw [f2]; exact hR.2⟩

theorem IsShield.realDominantClosedRight_subset_workspace
    (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    RealClosedRight (h.dominantCut hm) ⊆ h.realWorkspace := by
  obtain ⟨w, hwc, hwd⟩ := common_real_leftCell h.cut (h.dominantCut hm)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact realClosedRight_subset_of_curveInClosedRight h.cut (h.dominantCut hm)
    (by show AxisSign.negative ≠ AxisSign.positive; decide)
    (by show AxisSign.negative ≠ AxisSign.positive; decide)
    (h.dominantCut_curveInClosedRight hm) w hwc hwd

theorem IsShield.realCPlus_eq_closedRight (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) :
    h.realCPlus hm = RealClosedRight (h.dominantCut hm) := by
  exact Set.inter_eq_right.mpr (h.realDominantClosedRight_subset_workspace hm)

/-- The continuous splitting ray belongs to both closed regions. -/
theorem IsShield.realDomRay_subset_realCPlus (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) :
    realDomRay P m ⊆ h.realCPlus hm := by
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  have hbase : (h.dominantCut hm).core.pt 0 =
      scale4Position (pathPos P m) := by
    change (h.domCore hm).pt 0 = _
    rw [h.domCore_pt hm (Nat.zero_le _), add_zero, embPt_tile P (by omega)]
  intro x hx
  rw [h.realCPlus_eq_closedRight hm]
  refine Or.inl ?_
  rw [realCarrier_eq_geometricCarrier]
  refine Or.inl (Or.inl ?_)
  change x ∈ RealPlane.closedVerticalRay
    ((h.dominantCut hm).core.pt 0) AxisSign.negative
  rw [hbase]
  exact hx

/-- Section 3.2.2: the union and intersection identities hold at all real points. -/
theorem IsShield.real_split (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) :
    h.realCMinus hm ∪ h.realCPlus hm = h.realWorkspace ∧
    h.realCMinus hm ∩ h.realCPlus hm = realDomRay P m := by
  classical
  have hray := h.realDomRay_subset_realCPlus hm
  constructor
  · ext x
    constructor
    · rintro ((⟨hw, _⟩ | hr) | hp)
      · exact hw
      · exact (hray hr).1
      · exact hp.1
    · intro hw
      by_cases hp : x ∈ h.realCPlus hm
      · exact Or.inr hp
      · exact Or.inl (Or.inl ⟨hw, hp⟩)
  · ext x
    constructor
    · rintro ⟨(⟨_, hn⟩ | hr), hp⟩
      · exact (hn hp).elim
      · exact hr
    · intro hr
      exact ⟨Or.inr hr, hray hr⟩

/-! ## Full real path intervals on the two sides -/

/-- The carrier of every relevant path interval lies on the original cut,
including all segment interiors. -/
theorem IsShield.realMicroArc_subset_realCut (h : IsShield S P i j k)
    {a b : ℕ} (ha : i + 1 ≤ a) (hb : b ≤ k) :
    realMicroArc P a b ⊆ h.realCut := by
  have hk := h.lt_len
  have hcore : ∀ r, r ≤ h.cut.m →
      h.cut.core.pt r = embPt P (4 * i + 2 + r) := by
    intro r hr
    change (glueCore (positionPath P) h.lt_ik.le h.len_pos).pt r = _
    exact glueCore_pt (positionPath P) h.lt_ik.le h.len_pos
      (by rw [h.cut_m] at hr; exact hr)
  intro x hx
  rcases hx with ⟨t, hta, htb, rfl⟩ | ⟨t, hta, htb, hx⟩
  · exact (h.realPoint_mem_realCut_iff _).mpr
      (glueCut_onCut_core (by omega) (by omega))
  · have hr : t - (4 * i + 2) < h.cut.m := by rw [h.cut_m]; omega
    have he : h.cut.core.pt (t - (4 * i + 2)) = embPt P t := by
      rw [hcore _ (by omega)]
      congr 1
      omega
    have he' : h.cut.core.pt (t - (4 * i + 2) + 1) = embPt P (t + 1) := by
      rw [hcore _ (by omega)]
      congr 1
      omega
    rw [h.realCut_eq_geometricCarrier]
    refine Or.inl (Or.inr ?_)
    change x ∈ ⋃ r : Fin h.cut.m,
      segment ℝ (RealPlane.pointToReal (h.cut.core.pt r.1))
        (RealPlane.pointToReal (h.cut.core.pt (r.1 + 1)))
    refine Set.mem_iUnion.mpr ⟨⟨t - (4 * i + 2), hr⟩, ?_⟩
    change x ∈ segment ℝ (realPoint (h.cut.core.pt (t - (4 * i + 2))))
      (realPoint (h.cut.core.pt (t - (4 * i + 2) + 1)))
    rw [he, he']
    exact hx

/-- The entire real suffix P_m,...,P_k lies in C-plus. -/
theorem IsShield.real_suffix_microArc (h : IsShield S P i j k)
    (hm : IsDominant P i j k m) :
    realMicroArc P m k ⊆ h.realCPlus hm := by
  have hhi := hm.eligible.hi
  have hmd : (h.dominantCut hm).m = 4 * (k - m) + 2 := h.domCore_len hm
  have hcore : ∀ r, r ≤ (h.dominantCut hm).m →
      (h.dominantCut hm).core.pt r = embPt P (4 * m + r) := by
    intro r hr
    exact h.domCore_pt hm (by rw [hmd] at hr; exact hr)
  intro x hx
  rw [h.realCPlus_eq_closedRight hm]
  refine Or.inl ?_
  rcases hx with ⟨t, hta, htb, rfl⟩ | ⟨t, hta, htb, hx⟩
  · apply (realPoint_mem_realCarrier_iff (h.dominantCut hm) _).mpr
    refine ⟨((t - 4 * m : ℕ) : ℤ), ?_⟩
    rw [(h.dominantCut hm).cutPt_nat (by rw [hmd]; omega),
      hcore _ (by rw [hmd]; omega)]
    congr 1
    omega
  · have hr : t - 4 * m < (h.dominantCut hm).m := by rw [hmd]; omega
    have he : (h.dominantCut hm).core.pt (t - 4 * m) = embPt P t := by
      rw [hcore _ (by omega)]
      congr 1
      omega
    have he' : (h.dominantCut hm).core.pt (t - 4 * m + 1) = embPt P (t + 1) := by
      rw [hcore _ (by omega)]
      congr 1
      omega
    rw [realCarrier_eq_geometricCarrier]
    refine Or.inl (Or.inr ?_)
    change x ∈ ⋃ r : Fin (h.dominantCut hm).m,
      segment ℝ (RealPlane.pointToReal ((h.dominantCut hm).core.pt r.1))
        (RealPlane.pointToReal ((h.dominantCut hm).core.pt (r.1 + 1)))
    refine Set.mem_iUnion.mpr ⟨⟨t - 4 * m, hr⟩, ?_⟩
    change x ∈ segment ℝ (realPoint ((h.dominantCut hm).core.pt (t - 4 * m)))
      (realPoint ((h.dominantCut hm).core.pt (t - 4 * m + 1)))
    rw [he, he']
    exact hx

/-- The side label comes from split_minus; its existing micro-incidence
argument and pointParity_walk propagate that label to the intervening points. -/
private theorem IsShield.prefix_micro_strictLeft
    (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m)
    {t : ℕ} (htlo : 4 * (i + 1) ≤ t) (hthi : t < 4 * m) :
    (h.dominantCut hm).StrictLeft (embPt P t) := by
  have hk := h.lt_len
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  have havoid := (h.claim36 hm).1
  have hWlen : MicroPath.len (microWalk (positionPath P)) = 4 * (k + 1) := by
    unfold MicroPath.len
    rw [microWalk_length, positionPath_length]
    omega
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) →
      embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega)
      (by rw [positionPath_length]; omega) e
  have hmpt : embPt P (4 * m) = scale4Position (pathPos P m) :=
    embPt_tile P (by omega)
  have offW : ∀ s, 4 * (i + 1) ≤ s → s < 4 * m →
      ¬(h.dominantCut hm).OnCut (embPt P s) := by
    intro s hslo hshi hon
    rcases h.dominantCut_onCut hm hon with ⟨s', hs', he⟩ |
      ⟨hx, hy⟩ | hr
    · have := Winj _ _ (by omega) (by omega) he
      omega
    · have he := havoid s hslo (by omega) ⟨hx, hy.le⟩
      rw [← hmpt] at he
      have := Winj _ _ (by omega) (by omega) he
      omega
    · obtain ⟨u, hu, hhit⟩ := microWalk_hits (positionPath P)
        (by rw [positionPath_length]; omega) (t := s)
        (by rw [positionPath_length]; omega)
      exact h.vis_k.2 u (pathObstacles_subset S P hu) _ hr hhit
  have him : i + 1 < m := by omega
  have hfirst : (h.dominantCut hm).StrictLeft (embPt P (4 * (i + 1))) := by
    rw [embPt_tile P (by omega)]
    exact ((h.split_minus hP hlen hm) (i + 1) le_rfl him.le).2 him
  have hw := (h.dominantCut hm).pointParity_walk
    (fun r => embPt P (4 * (i + 1) + r)) (t - 4 * (i + 1))
    (fun r hr => (microWalk (positionPath P)).pt_unitStep
      (n := 4 * (i + 1) + r) (by rw [hWlen]; omega))
    (fun r hr => offW _ (by omega) (by omega))
    (t - 4 * (i + 1)) le_rfl
  simp only [Nat.add_zero] at hw
  rw [show 4 * (i + 1) + (t - 4 * (i + 1)) = t by omega] at hw
  exact ⟨offW t htlo hthi, hw.trans hfirst.2⟩

/-- Entire real prefix containment, retaining the normal-form premise of
the existing split_minus theorem. -/
theorem IsShield.real_prefix_subset_realCMinus
    (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) :
    realMicroArc P (i + 1) m ⊆ h.realCMinus hm := by
  classical
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  have hWlen : MicroPath.len (microWalk (positionPath P)) = 4 * (k + 1) := by
    unfold MicroPath.len
    rw [microWalk_length, positionPath_length]
    omega
  have hend : realPoint (embPt P (4 * m)) ∈ realDomRay P m := by
    rw [embPt_tile P (by omega)]
    exact (realPoint_mem_realDomRay_iff P m _).mpr ⟨rfl, le_rfl⟩
  have notplus : ∀ {x : RealPlane.Plane},
      x ∈ RealStrictLeft (h.dominantCut hm) → x ∉ h.realCPlus hm := by
    intro x hx hc
    rcases hc.2 with hon | hr
    · rcases hx with ⟨hoff, _⟩
      exact hoff hon
    · exact Set.disjoint_left.mp
        (real_strict_shores_disjoint (h.dominantCut hm)) hx hr
  intro x hx
  have hw : x ∈ h.realWorkspace :=
    h.realCut_subset_realWorkspace
      (h.realMicroArc_subset_realCut le_rfl hm.eligible.hi hx)
  rcases hx with ⟨t, htlo, hthi, rfl⟩ | ⟨t, htlo, hthi, hseg⟩
  · by_cases ht : t = 4 * m
    · subst t
      exact Or.inr hend
    · have hs := h.prefix_micro_strictLeft hP hlen hm htlo (by omega)
      exact Or.inl ⟨hw, notplus ((strictLeft_realPoint_iff _).mp hs)⟩
  · by_cases heq : x = realPoint (embPt P (t + 1))
    · subst x
      by_cases ht : t + 1 = 4 * m
      · rw [ht]
        exact Or.inr hend
      · have hs := h.prefix_micro_strictLeft hP hlen hm (t := t + 1)
          (by omega) (by omega)
        exact Or.inl ⟨hw, notplus ((strictLeft_realPoint_iff _).mp hs)⟩
    · have hs := h.prefix_micro_strictLeft hP hlen hm htlo hthi
      have hstep : UnitStep (embPt P t) (embPt P (t + 1)) :=
        (microWalk (positionPath P)).pt_unitStep (n := t) (by rw [hWlen]; omega)
      have hr := realSegment_strictLeft_of_start (h.dominantCut hm)
        hstep hs hseg heq
      exact Or.inl ⟨hw, notplus hr⟩

/-- All spatial clauses of the normalized split, including both full arcs. -/
theorem IsShield.real_split_full (h : IsShield S P i j k)
    (hP : ProduciblePath S P) (hlen : P.nodes.length = k + 2)
    (hm : IsDominant P i j k m) :
    (h.realCMinus hm ∪ h.realCPlus hm = h.realWorkspace) ∧
    (h.realCMinus hm ∩ h.realCPlus hm = realDomRay P m) ∧
    (realMicroArc P (i + 1) m ⊆ h.realCMinus hm) ∧
    (realMicroArc P m k ⊆ h.realCPlus hm) :=
  ⟨(h.real_split hm).1, (h.real_split hm).2,
    h.real_prefix_subset_realCMinus hP hlen hm,
    h.real_suffix_microArc hm⟩

/-! ## Claim 3.9 -/

/-- The strict conclusion implicit in the compiled claim39 proof.
The no-contact certificates are precisely those already used there. -/
private theorem claim_three_nine_strict
    (h : IsShield S P i j k) (hm : IsDominant P i j k m)
    (n : ℕ) (hn : 0 < n) {x : Point}
    (hx : x ∈ domRayShift P i j m n) :
    h.cut.StrictRight x ∧ (h.dominantCut hm).StrictRight x := by
  have hk := h.lt_len
  have hv := h.vector_east
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have hkc := h.mid_k_col
  have havoid := (h.claim36 hm).2 n hn
  have hnv : 0 < (n : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
    mul_pos (by omega) (by omega)
  have offc : ¬h.cut.OnCut x :=
    h.offCut_column hx.1
      (fun t h1 h2 he => havoid t h1 h2 (by rw [he]; exact hx))
  have offd : ¬(h.dominantCut hm).OnCut x := by
    intro hon
    rcases h.dominantCut_onCut hm hon with ⟨t, ht, he⟩ | ⟨h1, _⟩ | h1
    · by_cases htend : 4 * m + t ≤ 4 * k
      · exact havoid (4 * m + t) (by omega) htend (by rw [he]; exact hx)
      · exact h.embPt_k_col (t := 4 * m + t) (by omega) (by omega) _
          (by rw [he]; exact hx.1)
    · have hc := hx.1
      rw [h1] at hc
      linarith
    · have hc := hx.1
      rw [onOpenRay_north_iff] at h1
      rw [h1.1] at hc
      simp only [scale4Midpoint] at hc
      omega
  have hplus := h.claim39 hm n hn hx
  exact ⟨Or.resolve_left hplus.1 offc, Or.resolve_left hplus.2 offd⟩

/-- Real Claim 3.9, with every positive integer translation parameter:
the entire ray is strictly right of both cuts. -/
theorem IsShield.real_claim_three_nine_strict
    (h : IsShield S P i j k) (hm : IsDominant P i j k m)
    (n : ℤ) (hn : 0 < n) :
    realDomRayShift P i j m n ⊆
      RealStrictRight h.cut ∩ RealStrictRight (h.dominantCut hm) := by
  intro x hx
  rw [mem_realDomRayShift_iff_le] at hx
  have hncast : ((n.toNat : ℕ) : ℤ) = n :=
    Int.toNat_of_nonneg (le_of_lt hn)
  have hnat : 0 < n.toNat := by omega
  have hf : RealPlane.floorCell x ∈ domRayShift P i j m n := by
    constructor
    · change ⌊x.1⌋ = _
      rw [hx.1, Int.floor_intCast]
    · change ⌊x.2⌋ ≤ _
      have hc := (Int.floor_le x.2).trans hx.2
      exact_mod_cast hc
  have hf' : RealPlane.floorCell x ∈ domRayShift P i j m n.toNat := by
    simpa only [hncast] using hf
  have hs := claim_three_nine_strict h hm n.toNat hnat hf'
  exact ⟨realStrictRight_of_floor_strictRight h.cut hs.1,
    realStrictRight_of_floor_strictRight (h.dominantCut hm) hs.2⟩

theorem IsShield.real_claim_three_nine
    (h : IsShield S P i j k) (hm : IsDominant P i j k m)
    (n : ℤ) (hn : 0 < n) :
    realDomRayShift P i j m n ⊆ h.realCPlus hm := by
  intro x hx
  have hs := h.real_claim_three_nine_strict hm n hn hx
  exact ⟨Or.inr hs.1, Or.inr hs.2⟩

/-! ## D is contained in C -/

/-- The edge certificate already constructed inside regionD_subset.
It is exposed here because real nesting also needs the cell conclusion of G1.11. -/
theorem IsShield.cutD_curveInClosedRight (h : IsShield S P i j k) :
    h.cut.CurveInClosedRight h.cutD := by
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
  exact hcurve

theorem IsShield.realRegionD_subset (h : IsShield S P i j k) :
    h.realRegionD ⊆ h.realWorkspace := by
  obtain ⟨w, hwc, hwd⟩ := common_real_leftCell h.cut h.cutD
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  exact realClosedRight_subset_of_curveInClosedRight h.cut h.cutD
    (by show AxisSign.negative ≠ AxisSign.positive; decide)
    (by show AxisSign.negative ≠ AxisSign.positive; decide)
    h.cutD_curveInClosedRight w hwc hwd

/-! ## Claim 3.10: the route's real carrier and contact order -/

theorem real_scaledPosition_injective :
    Function.Injective (fun x : Position 2 => realPoint (scale4Position x)) := by
  intro x y hxy
  exact Route.scale4_inj (RealPlane.pointToReal_injective hxy)

/-- Full real realization of the route curve, including its entry and exit
half bonds. This uses the repaired route family (S20); S52 concerns the
project's selector correction, not an additional printed-paper defect. -/
noncomputable def realRouteCurve
    (P : TypedPath 2 S.glue.interactionLaw) (i k : ℕ)
    (q : List (Position 2)) : Set RealPlane.Plane :=
  (realPoint '' {p | Route.RouteCurve P i k q p}) ∪
    {x | ∃ p q', Route.RouteStep P i k q p q' ∧
      x ∈ segment ℝ (realPoint p) (realPoint q')}

theorem realRoute_step_unit (h : IsShield S P i j k)
    {q : List (Position 2)} (hq : Route.Admissible h q)
    {p q' : Point} (hs : Route.RouteStep P i k q p q') :
    UnitStep p q' := by
  rcases hs with ⟨t, _, _, rfl, rfl⟩ |
    ⟨e, he, t, _, rfl, rfl⟩ | ⟨hs, _, _⟩
  · exact segPt_unitStep
      (pathPos_adjacent P (by have := h.lt_ik; have := h.lt_len; omega)) t
  · obtain ⟨g, hg, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    have hchain : q.tail.IsChain Adjacent :=
      (Route.adm_tail_chain hq).imp fun {_ _} hedge =>
        Route.GraphEdge.adjacent h.lt_len hedge h.lt_ik
    exact segPt_unitStep (List.isChain_iff_getElem.mp hchain g hg) t
  · exact hs

theorem realRouteCurve_subset_realWorkspace (h : IsShield S P i j k)
    {q : List (Position 2)} (hq : Route.Admissible h q) :
    realRouteCurve P i k q ⊆ h.realWorkspace := by
  rintro x (⟨p, hp, rfl⟩ | ⟨p, q', hs, hx⟩)
  · exact (h.mem_workspace_iff_realWorkspace p).mp (hq.curve p hp)
  · exact realSegment_subset_closedRight_of_rightEdge h.cut
      (realRoute_step_unit h hq hs)
      (fun e he => hq.curve_edges p q' hs e he) hx

/-- The real geometric clause immediately preceding Claim 3.10. -/
theorem IsShield.real_claim_three_ten_curve (h : IsShield S P i j k) :
    realRouteCurve P i k (Route.qStar h) ⊆ h.realWorkspace :=
  realRouteCurve_subset_realWorkspace h (Route.qStar_admissible h)

/-- Selector-free real form: contact order for every admissible raw route. -/
theorem real_claim_three_ten_raw (h : IsShield S P i j k)
    {q : List (Position 2)} (hq : Route.Admissible h q)
    {a b d e : ℕ} (hab : a < b) (hb : b < q.tail.length)
    (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : realPoint (scale4Position q.tail[a]) =
      realPoint (scale4Position (pathPos P d)))
    (hb' : realPoint (scale4Position q.tail[b]) =
      realPoint (scale4Position (pathPos P e))) : d < e := by
  exact Route.claim_3_10_raw h hq hab hb hd he
    (real_scaledPosition_injective ha') (real_scaledPosition_injective hb')

/-- Real Claim 3.10 for the selected raw route, with unchanged indices. -/
theorem IsShield.real_claim_three_ten (h : IsShield S P i j k)
    {a b d e : ℕ} (hab : a < b) (hb : b < (Route.route h).length)
    (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : realPoint (scale4Position (Route.route h)[a]) =
      realPoint (scale4Position (pathPos P d)))
    (hb' : realPoint (scale4Position (Route.route h)[b]) =
      realPoint (scale4Position (pathPos P e))) : d < e := by
  exact Route.claim_3_10_route h hab hb hd he
    (real_scaledPosition_injective ha') (real_scaledPosition_injective hb')

/-- The same contact-order statement for the DEG-normalized route. -/
theorem IsShield.real_claim_three_ten_cutRoute (h : IsShield S P i j k)
    {a b d e : ℕ} (hab : a < b) (hb : b < (Route.cutRoute h).length)
    (hd : i + 1 ≤ d ∧ d ≤ k) (he : i + 1 ≤ e ∧ e ≤ k)
    (ha' : realPoint (scale4Position (Route.cutRoute h)[a]) =
      realPoint (scale4Position (pathPos P d)))
    (hb' : realPoint (scale4Position (Route.cutRoute h)[b]) =
      realPoint (scale4Position (pathPos P e))) : d < e := by
  exact Route.claim_3_10_cutRoute h hab hb hd he
    (real_scaledPosition_injective ha') (real_scaledPosition_injective hb')

/-! ## Claim 3.12, with the existing S02/S03 visibility repair -/

/-- Seed and prefix tile positions lie in the strict left component of d. -/
theorem IsShield.real_claim_three_twelve_strictLeft
    (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support,
      realPoint (scale4Position x) ∈ RealStrictLeft h.cutD) ∧
    ∀ n ≤ j,
      realPoint (scale4Position (pathPos P n)) ∈ RealStrictLeft h.cutD := by
  constructor
  · intro x hx
    exact (strictLeft_realPoint_iff h.cutD).mp ((h.claim312 hP).1 x hx)
  · intro n hn
    exact (strictLeft_realPoint_iff h.cutD).mp ((h.claim312 hP).2 n hn)

theorem IsShield.real_claim_three_twelve
    (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support,
      realPoint (scale4Position x) ∉ h.realRegionD) ∧
    ∀ n ≤ j,
      realPoint (scale4Position (pathPos P n)) ∉ h.realRegionD := by
  constructor
  · intro x hx hreal
    exact (h.claim312_not_regionD hP).1 x hx
      ((h.mem_regionD_iff_realRegionD (scale4Position x)).mpr hreal)
  · intro n hn hreal
    exact (h.claim312_not_regionD hP).2 n hn
      ((h.mem_regionD_iff_realRegionD
        (scale4Position (pathPos P n))).mpr hreal)

/-- The printed domain-in-complement formulation, with uniform scale four.
The domain is a set of tile positions, not filled squares. -/
theorem IsShield.real_claim_three_twelve_subset
    (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    ((fun x => realPoint (scale4Position x)) ''
      (S.seed.support ∪ {x | ∃ n ≤ j, pathPos P n = x})) ⊆
        h.realRegionDᶜ := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with hx | ⟨n, hn, rfl⟩
  · exact (h.real_claim_three_twelve hP).1 x hx
  · exact (h.real_claim_three_twelve hP).2 n hn

end MRW20
end Tile
