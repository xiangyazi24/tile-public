/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 166 theorems, axioms propext,
Classical.choice, Quot.sound. one repair by the controller.
Target: Tile/MRW20/RealAuxCurves.lean

Physical-coordinate wrappers for the scale-four auxiliary cuts.
The discrete state and route constructions are reused without modification.
-/

import Tile.MRW20.RealClaim313
import Tile.MRW20.ResetInit
import Tile.MRW20.SideRegion
import Tile.MRW20.Special
import Tile.MRW20.Visibility

namespace Tile.MRW20
namespace RealAuxCurves

open Set Topology
open Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

/-! ## Shared physical-coordinate API -/

noncomputable def physicalPoint (p : Point) : RealPlane.Plane :=
  realUnscaleFour (realPoint p)

noncomputable def physicalCarrier (κ : TwoEndedCut) : Set RealPlane.Plane :=
  realScaleFour ⁻¹' realCarrier κ

noncomputable def physicalClosedRight (κ : TwoEndedCut) : Set RealPlane.Plane :=
  realScaleFour ⁻¹' RealClosedRight κ

noncomputable def physicalStrictRight (κ : TwoEndedCut) : Set RealPlane.Plane :=
  realScaleFour ⁻¹' RealStrictRight κ

noncomputable def physicalStrictLeft (κ : TwoEndedCut) : Set RealPlane.Plane :=
  realScaleFour ⁻¹' RealStrictLeft κ

noncomputable def physicalCurve (κ : TwoEndedCut) (t : ℝ) : RealPlane.Plane :=
  realUnscaleFour (RealPlane.gridInterpolation κ.cutPt t)

@[simp] theorem physicalPoint_scale4Position (p : Position 2) :
    physicalPoint (scale4Position p) = RealPlane.toReal p := by
  unfold physicalPoint
  rw [← realScaleFour_toReal, realUnscaleFour_scale]

theorem physicalCurve_continuous (κ : TwoEndedCut) :
    Continuous (physicalCurve κ) :=
  continuous_realUnscaleFour.comp
    (RealPlane.gridInterpolation_continuous κ.cutPt)

theorem physicalCurve_injective (κ : TwoEndedCut) :
    Function.Injective (physicalCurve κ) :=
  realUnscaleFour_injective.comp
    (RealPlane.gridInterpolation_injective κ.cutPt
      κ.cutPt_unitStep κ.cutPt_injective)

theorem physicalCurve_range (κ : TwoEndedCut) :
    Set.range (physicalCurve κ) = physicalCarrier κ := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change realScaleFour
      (realUnscaleFour (RealPlane.gridInterpolation κ.cutPt t)) ∈ realCarrier κ
    rw [realScaleFour_unscale, ← RealPlane.appendixB_range_gridInterpolation]
    exact ⟨t, rfl⟩
  · intro hx
    change realScaleFour x ∈ realCarrier κ at hx
    rw [← RealPlane.appendixB_range_gridInterpolation] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨t, ?_⟩
    change realUnscaleFour (RealPlane.gridInterpolation κ.cutPt t) = x
    rw [ht, realUnscaleFour_scale]

theorem physicalCarrier_isClosed (κ : TwoEndedCut) :
    IsClosed (physicalCarrier κ) :=
  (realCarrier_isClosed κ).preimage continuous_realScaleFour

/-- The scale-four grid carrier, expressed in the original paper coordinates. -/
theorem physicalCarrier_eq_ray_core_ray (κ : TwoEndedCut) :
    physicalCarrier κ =
      (RealPlane.RealVerticalRay (physicalPoint (κ.core.pt 0)) κ.d0 ∪
        ⋃ i : Fin κ.m,
          segment ℝ (physicalPoint (κ.core.pt i.1))
            (physicalPoint (κ.core.pt (i.1 + 1)))) ∪
      RealPlane.RealVerticalRay (physicalPoint (κ.core.pt κ.m)) κ.d1 := by
  unfold physicalCarrier
  rw [realCarrier_eq_geometricCarrier]
  simp only [geometricCarrier, coreCarrier, Set.preimage_union,
    Set.preimage_iUnion, realScaleFour_preimage_ray,
    realScaleFour_preimage_segment, physicalPoint, realPoint]

theorem physicalPoint_mem_carrier_iff (κ : TwoEndedCut) (p : Point) :
    physicalPoint p ∈ physicalCarrier κ ↔ κ.OnCut p := by
  change realScaleFour (realUnscaleFour (realPoint p)) ∈ realCarrier κ ↔ _
  rw [realScaleFour_unscale, realPoint_mem_realCarrier_iff]

theorem physicalPoint_mem_closedRight_iff (κ : TwoEndedCut) (p : Point) :
    physicalPoint p ∈ physicalClosedRight κ ↔ κ.ClosedRight p := by
  change realScaleFour (realUnscaleFour (realPoint p)) ∈ RealClosedRight κ ↔ _
  rw [realScaleFour_unscale]
  exact (closedRight_realPoint_iff κ).symm

theorem physicalPoint_mem_strictRight_iff (κ : TwoEndedCut) (p : Point) :
    physicalPoint p ∈ physicalStrictRight κ ↔ κ.StrictRight p := by
  change realScaleFour (realUnscaleFour (realPoint p)) ∈ RealStrictRight κ ↔ _
  rw [realScaleFour_unscale]
  exact (strictRight_realPoint_iff κ).symm

theorem physicalPoint_mem_strictLeft_iff (κ : TwoEndedCut) (p : Point) :
    physicalPoint p ∈ physicalStrictLeft κ ↔ κ.StrictLeft p := by
  change realScaleFour (realUnscaleFour (realPoint p)) ∈ RealStrictLeft κ ↔ _
  rw [realScaleFour_unscale]
  exact (strictLeft_realPoint_iff κ).symm

/-- A right-edge certificate controls the entire physical segment. -/
theorem physical_rightEdge_segment (κ : TwoEndedCut) (e : UnitEdge)
    (he : κ.RightEdge e) :
    segment ℝ (physicalPoint e.base) (physicalPoint e.tip) ⊆
      physicalClosedRight κ := by
  intro x hx
  change realScaleFour x ∈ RealClosedRight κ
  apply rightEdge_real_segment κ e he
  change x ∈ realScaleFour ⁻¹'
    segment ℝ (RealPlane.pointToReal e.base) (RealPlane.pointToReal e.tip)
  simpa only [realScaleFour_preimage_segment, physicalPoint, realPoint] using hx

theorem physicalCarrier_subset_closedRight (κ σ : TwoEndedCut)
    (hc : κ.CurveInClosedRight σ) :
    physicalCarrier σ ⊆ physicalClosedRight κ := by
  intro x hx
  exact realCarrier_subset_closedRight κ σ hc hx

/-- Whole-region nesting, using the existing real form of G1.11. -/
theorem physicalClosedRight_subset_of_upward (κ σ : TwoEndedCut)
    (hκ : κ.d0 = .negative ∧ κ.d1 = .positive)
    (hσ : σ.d0 = .negative ∧ σ.d1 = .positive)
    (hc : κ.CurveInClosedRight σ) :
    physicalClosedRight σ ⊆ physicalClosedRight κ := by
  obtain ⟨w, hwκ, hwσ⟩ := common_real_leftCell κ σ hκ hσ
  have hmixκ : κ.d0 ≠ κ.d1 := by rw [hκ.1, hκ.2]; decide
  have hmixσ : σ.d0 ≠ σ.d1 := by rw [hσ.1, hσ.2]; decide
  intro x hx
  exact realClosedRight_subset_of_curveInClosedRight κ σ
    hmixκ hmixσ hc w hwκ hwσ hx


/-- Physical paths avoiding the interpolated curve are exactly the existing
real-complement paths after scaling. -/
theorem physicalCurveJoinedAvoiding_iff (κ : TwoEndedCut)
    (x y : RealPlane.Plane) :
    RealPlane.CurveJoinedAvoiding (physicalCurve κ) x y ↔
      RealJoined κ (realScaleFour x) (realScaleFour y) := by
  unfold RealPlane.CurveJoinedAvoiding RealJoined
  rw [physicalCurve_range]
  change JoinedIn (realScaleFour ⁻¹' (realCarrier κ)ᶜ) x y ↔
    JoinedIn (realCarrier κ)ᶜ (realScaleFour x) (realScaleFour y)
  exact realScaleFour_joinedIn_iff

theorem physicalCurve_strictRight (κ : TwoEndedCut)
    (hd₀ : κ.d0 = .negative) (hd₁ : κ.d1 = .positive) :
    RealPlane.CurveStrictSideFrom (physicalCurve κ)
        (realUnscaleFour (eastAnchor κ)) = physicalStrictRight κ := by
  ext x
  change RealPlane.CurveJoinedAvoiding (physicalCurve κ)
      (realUnscaleFour (eastAnchor κ)) x ↔
    realScaleFour x ∈ RealStrictRight κ
  rw [physicalCurveJoinedAvoiding_iff, realScaleFour_unscale,
    realStrictRight_eq_joinedFrom_eastReference κ hd₀ hd₁
      (eastAnchor_reference κ)]
  change RealJoined κ (eastAnchor κ) (realScaleFour x) ↔
    realScaleFour x ∉ realCarrier κ ∧
      RealJoined κ (eastAnchor κ) (realScaleFour x)
  exact ⟨fun hj => ⟨hj.target_mem, hj⟩, fun hj => hj.2⟩

/-- Corrected Definition 13 for every upward auxiliary cut. -/
theorem physicalClosedRight_eq_curveClosedSideFrom (κ : TwoEndedCut)
    (hd₀ : κ.d0 = .negative) (hd₁ : κ.d1 = .positive) :
    physicalClosedRight κ =
      RealPlane.CurveClosedSideFrom (physicalCurve κ)
        (realUnscaleFour (eastAnchor κ)) := by
  unfold RealPlane.CurveClosedSideFrom
  rw [physicalCurve_range, physicalCurve_strictRight κ hd₀ hd₁]
  rfl


end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

private theorem aux_scale_point (p : Point) :
    realScaleFour (physicalPoint p) = realPoint p := by
  simp [physicalPoint]

private theorem aux_scaled_segment {p q : Point} {x : RealPlane.Plane} :
    x ∈ segment ℝ (physicalPoint p) (physicalPoint q) ↔
      realScaleFour x ∈ segment ℝ (realPoint p) (realPoint q) := by
  have heq := realScaleFour_image_segment (physicalPoint p) (physicalPoint q)
  rw [aux_scale_point, aux_scale_point] at heq
  constructor
  · intro hx
    rw [← heq]
    exact ⟨x, hx, rfl⟩
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, he⟩ := hx
    exact realScaleFour_injective he ▸ hy

private theorem aux_point_injective : Function.Injective physicalPoint := by
  intro p q hpq
  apply RealPlane.pointToReal_injective
  simpa only [aux_scale_point, realPoint] using congrArg realScaleFour hpq

private theorem aux_segment_intersection {p q r s : Point} {x : RealPlane.Plane}
    (hpq : UnitStep p q) (hrs : UnitStep r s)
    (hp : x ∈ segment ℝ (physicalPoint p) (physicalPoint q))
    (hr : x ∈ segment ℝ (physicalPoint r) (physicalPoint s)) :
    ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) ∨
      ∃ v : Point, x = physicalPoint v ∧
        (v = p ∨ v = q) ∧ (v = r ∨ v = s) := by
  rcases RealPlane.unitStep_segment_intersection hpq hrs
      (aux_scaled_segment.mp hp) (aux_scaled_segment.mp hr) with
    he | ⟨v, hv, hvpq, hvrs⟩
  · exact Or.inl he
  · exact Or.inr ⟨v, realScaleFour_injective (by
      simpa only [aux_scale_point, realPoint] using hv), hvpq, hvrs⟩

private theorem aux_cut_segments (κ : TwoEndedCut) (x : RealPlane.Plane) :
    x ∈ physicalCarrier κ ↔
      ∃ z : ℤ, x ∈ segment ℝ
        (physicalPoint (κ.cutPt z)) (physicalPoint (κ.cutPt (z + 1))) := by
  change realScaleFour x ∈ realCarrier κ ↔ _
  rw [realCarrier, RealPlane.twoEndedGridCarrier_eq_segments]
  simp only [Set.mem_iUnion]
  exact exists_congr fun z => aux_scaled_segment.symm

private theorem aux_segment_disjoint {p q r s : Point}
    (hpq : UnitStep p q) (hrs : UnitStep r s)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    Disjoint (segment ℝ (physicalPoint p) (physicalPoint q))
      (segment ℝ (physicalPoint r) (physicalPoint s)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases aux_segment_intersection hpq hrs hx hy with
    (⟨he, _⟩ | ⟨he, _⟩) | ⟨v, _, hv, hw⟩
  · exact hpr he
  · exact hps he
  · rcases hv with rfl | rfl <;> rcases hw with he | he
    · exact hpr he
    · exact hps he
    · exact hqr he
    · exact hqs he

private theorem aux_segment_avoids_carrier (κ : TwoEndedCut) {p q : Point}
    (hpq : UnitStep p q) (hp : ¬κ.OnCut p) (hq : ¬κ.OnCut q) :
    Disjoint (segment ℝ (physicalPoint p) (physicalPoint q))
      (physicalCarrier κ) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨z, hz⟩ := (aux_cut_segments κ x).mp hy
  rcases aux_segment_intersection hpq (κ.cutPt_unitStep z) hx hz with
    (⟨he, _⟩ | ⟨he, _⟩) | ⟨v, _, hv, hw⟩
  · exact hp ⟨z, he.symm⟩
  · exact hp ⟨z + 1, he.symm⟩
  · have hon : κ.OnCut v := by
      rcases hw with he | he
      · exact ⟨z, he.symm⟩
      · exact ⟨z + 1, he.symm⟩
    rcases hv with rfl | rfl
    · exact hp hon
    · exact hq hon

private theorem aux_segment_contact (κ : TwoEndedCut) {p q v : Point}
    (hpq : UnitStep p q)
    (hcontact : ∀ w, (w = p ∨ w = q) → κ.OnCut w → w = v)
    {x : RealPlane.Plane}
    (hx : x ∈ segment ℝ (physicalPoint p) (physicalPoint q))
    (hcut : x ∈ physicalCarrier κ) : x = physicalPoint v := by
  obtain ⟨z, hz⟩ := (aux_cut_segments κ x).mp hcut
  rcases aux_segment_intersection hpq (κ.cutPt_unitStep z) hx hz with
    (⟨he, hf⟩ | ⟨he, hf⟩) | ⟨w, hw, hwpq, hwcut⟩
  · have hp := hcontact p (Or.inl rfl) ⟨z, he.symm⟩
    have hq := hcontact q (Or.inr rfl) ⟨z + 1, hf.symm⟩
    exact (hpq.ne (hp.trans hq.symm)).elim
  · have hp := hcontact p (Or.inl rfl) ⟨z + 1, he.symm⟩
    have hq := hcontact q (Or.inr rfl) ⟨z, hf.symm⟩
    exact (hpq.ne (hp.trans hq.symm)).elim
  · have hon : κ.OnCut w := by
      rcases hwcut with he | he
      · exact ⟨z, he.symm⟩
      · exact ⟨z + 1, he.symm⟩
    exact hw.trans (congrArg physicalPoint (hcontact w hwpq hon))

/-- The physical interpolation of the negative-time state curve f_n. -/
noncomputable def stateFCurve (f : ℤ → Point) (t : ℝ) : RealPlane.Plane :=
  realUnscaleFour (RealPlane.gridInterpolation f t)

/-- Full real segments, including the endpoint at time zero. -/
noncomputable def stateFCarrier (f : ℤ → Point) : Set RealPlane.Plane :=
  {x | ∃ z : ℤ, z < 0 ∧
    x ∈ segment ℝ (physicalPoint (f z)) (physicalPoint (f (z + 1)))}

/-- A finite micro arc with both endpoints; the singleton case is retained. -/
noncomputable def finitePhysicalArc (p : ℕ → Point) (lo hi : ℕ) :
    Set RealPlane.Plane :=
  {x | ∃ n, lo ≤ n ∧ n ≤ hi ∧ x = physicalPoint (p n)} ∪
    {x | ∃ n, lo ≤ n ∧ n < hi ∧
      x ∈ segment ℝ (physicalPoint (p n)) (physicalPoint (p (n + 1)))}

theorem stateFCurve_continuous (f : ℤ → Point) : Continuous (stateFCurve f) :=
  continuous_realUnscaleFour.comp (RealPlane.gridInterpolation_continuous f)

@[simp] theorem stateFCurve_integer (f : ℤ → Point) (z : ℤ) :
    stateFCurve f (z : ℝ) = physicalPoint (f z) := by
  simp [stateFCurve, physicalPoint, realPoint, RealPlane.gridInterpolation]

theorem stateFCurve_image (f : ℤ → Point) :
    stateFCurve f '' Set.Iic (0 : ℝ) = stateFCarrier f := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases he : t = 0
    · subst t
      refine ⟨-1, by norm_num, ?_⟩
      have hzero : stateFCurve f 0 = physicalPoint (f 0) := by
        simpa only [Int.cast_zero] using (stateFCurve_integer f 0)
      rw [hzero]
      simpa using (right_mem_segment ℝ (physicalPoint (f (-1)))
        (physicalPoint (f 0)))
    · have hlt : t < 0 := lt_of_le_of_ne ht he
      refine ⟨⌊t⌋, RealPlane.floor_lt_int (by simpa using hlt), ?_⟩
      apply aux_scaled_segment.mpr
      simpa only [stateFCurve, realScaleFour_unscale, realPoint] using
        RealPlane.gridInterpolation_mem_piece f t
  · rintro ⟨z, hz, hx⟩
    have hx' := aux_scaled_segment.mp hx
    rw [segment_eq_image_lineMap] at hx'
    obtain ⟨u, hu, he⟩ := hx'
    refine ⟨(z : ℝ) + u, ?_, ?_⟩
    · have hz' : (z : ℝ) ≤ -1 := by
        exact_mod_cast (show z ≤ -1 by omega)
      change (z : ℝ) + u ≤ 0
      linarith only [hz', hu.2]
    · apply realScaleFour_injective
      simp only [stateFCurve, realScaleFour_unscale]
      rw [RealPlane.gridInterpolation_eq_piece f z
        (by linarith [hu.1]) (by linarith [hu.2])]
      simpa only [add_sub_cancel_left, realPoint] using he

private theorem aux_point_add (p q : Point) :
    physicalPoint (p + q) = physicalPoint p + physicalPoint q := by
  apply Prod.ext <;>
    simp [physicalPoint, realPoint, RealPlane.pointToReal, realUnscaleFour,
      add_div]

private theorem aux_translated_segment (p q w : Point) :
    segment ℝ (physicalPoint (p + w)) (physicalPoint (q + w)) =
      (fun x : RealPlane.Plane => x + physicalPoint w) ''
        segment ℝ (physicalPoint p) (physicalPoint q) := by
  rw [aux_point_add, aux_point_add]
  ext x
  constructor
  · intro hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨AffineMap.lineMap (physicalPoint p) (physicalPoint q) t,
      lineMap_mem_segment (𝕜 := ℝ) _ _ ht,
      lineMap_add_right _ _ _ t⟩
  · rintro ⟨y, hy, rfl⟩
    rw [segment_eq_image_lineMap] at hy ⊢
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, ht, (lineMap_add_right _ _ _ t).symm⟩

theorem stateFCarrier_translate (f : ℤ → Point) (w : Point) :
    stateFCarrier (fun z => f z + w) =
      (fun x : RealPlane.Plane => x + physicalPoint w) '' stateFCarrier f := by
  ext x
  constructor
  · rintro ⟨z, hz, hx⟩
    rw [aux_translated_segment] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, ⟨z, hz, hy⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, hy⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    rw [aux_translated_segment]
    exact ⟨y, hy, rfl⟩

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths

/-- The micro-grid translation is exactly the paper's physical displacement. -/
theorem physical_shiftPt
    {Label : Type*} [DecidableEq Label]
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i j : ℕ) (q : ℤ) :
    physicalPoint (shiftPt P i j q) =
      (q : ℝ) • (RealPlane.toReal (pathPos P j) - RealPlane.toReal (pathPos P i)) := by
  apply Prod.ext <;>
    simp [physicalPoint, shiftPt, realUnscaleFour,
      Geometry.Planar.TwoEndedCut.RealBridge.realPoint,
      RealPlane.pointToReal, RealPlane.toReal, smul_eq_mul] <;> ring

/-- H1's CurvePiece read on every real subinterval, with its recorded
orientation and translation. This includes the interiors of the micro edges. -/
theorem curvePiece_real_interpolation
    {Label : Type*} [DecidableEq Label]
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i j : ℕ) (f : ℤ → Point) (b : ℤ)
    (p q r : ℕ) (rev : Bool)
    (hp : CurvePiece P i j f b p q r rev)
    {n : ℕ} (hn : n < 4 * (q - p)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    stateFCurve f ((b : ℝ) + (n : ℝ) + t) =
      AffineMap.lineMap
        (physicalPoint
          (embPt P (if rev then 4 * q - n else 4 * p + n) + shiftPt P i j r))
        (physicalPoint
          (embPt P (if rev then 4 * q - (n + 1) else 4 * p + (n + 1)) +
            shiftPt P i j r)) t := by
  unfold stateFCurve
  rw [RealPlane.gridInterpolation_eq_piece f (b + n)
    (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])]
  have hnxt : b + (n : ℤ) + 1 = b + ((n + 1 : ℕ) : ℤ) := by omega
  rw [hp n hn.le, hnxt, hp (n + 1) (by omega)]
  apply realScaleFour_injective
  rw [realScaleFour_unscale, realScaleFour_lineMap, aux_scale_point, aux_scale_point]
  congr 1
  push_cast
  ring

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

theorem finitePhysicalArc_split (p : ℕ → Point) (lo mid hi : ℕ)
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    finitePhysicalArc p lo hi =
      finitePhysicalArc p lo mid ∪ finitePhysicalArc p mid hi := by
  ext x
  constructor
  · rintro (⟨n, hnlo, hnhi, hx⟩ | ⟨n, hnlo, hnhi, hx⟩)
    · by_cases hn : n ≤ mid
      · exact Or.inl (Or.inl ⟨n, hnlo, hn, hx⟩)
      · exact Or.inr (Or.inl ⟨n, by omega, hnhi, hx⟩)
    · by_cases hn : n < mid
      · exact Or.inl (Or.inr ⟨n, hnlo, hn, hx⟩)
      · exact Or.inr (Or.inr ⟨n, by omega, hnhi, hx⟩)
  · rintro ((⟨n, hnlo, hnhi, hx⟩ | ⟨n, hnlo, hnhi, hx⟩) |
      (⟨n, hnlo, hnhi, hx⟩ | ⟨n, hnlo, hnhi, hx⟩))
    · exact Or.inl ⟨n, hnlo, hnhi.trans hmh, hx⟩
    · exact Or.inr ⟨n, hnlo, hnhi.trans_le hmh, hx⟩
    · exact Or.inl ⟨n, hlm.trans hnlo, hnhi, hx⟩
    · exact Or.inr ⟨n, hlm.trans hnlo, hnhi, hx⟩

theorem finitePhysicalArc_congr {p q : ℕ → Point} {lo hi : ℕ}
    (he : ∀ n, lo ≤ n → n ≤ hi → p n = q n) :
    finitePhysicalArc p lo hi = finitePhysicalArc q lo hi := by
  ext x
  constructor <;> rintro (⟨n, hnlo, hnhi, hx⟩ | ⟨n, hnlo, hnhi, hx⟩)
  · exact Or.inl ⟨n, hnlo, hnhi, by simpa only [he n hnlo hnhi] using hx⟩
  · exact Or.inr ⟨n, hnlo, hnhi, by
      simpa only [he n hnlo hnhi.le, he (n + 1) (by omega) (by omega)] using hx⟩
  · exact Or.inl ⟨n, hnlo, hnhi, by simpa only [he n hnlo hnhi] using hx⟩
  · exact Or.inr ⟨n, hnlo, hnhi, by
      simpa only [he n hnlo hnhi.le, he (n + 1) (by omega) (by omega)] using hx⟩

theorem finitePhysicalArc_reindex (p : ℕ → Point) (lo len : ℕ) :
    finitePhysicalArc (fun n => p (lo + n)) 0 len =
      finitePhysicalArc p lo (lo + len) := by
  ext x
  constructor
  · rintro (⟨n, _, hn, hx⟩ | ⟨n, _, hn, hx⟩)
    · exact Or.inl ⟨lo + n, by omega, by omega, hx⟩
    · exact Or.inr ⟨lo + n, by omega, by omega, by simpa [Nat.add_assoc] using hx⟩
  · rintro (⟨n, hnlo, hnhi, hx⟩ | ⟨n, hnlo, hnhi, hx⟩)
    · exact Or.inl ⟨n - lo, by omega, by omega, by simpa [Nat.add_sub_of_le hnlo] using hx⟩
    · refine Or.inr ⟨n - lo, by omega, by omega, ?_⟩
      have hbase : lo + (n - lo) = n := by omega
      have hnext : lo + (n - lo + 1) = n + 1 := by omega
      simpa only [hbase, hnext] using hx

theorem finitePhysicalArc_reverse (p : ℕ → Point) (lo hi : ℕ) (hle : lo ≤ hi) :
    finitePhysicalArc (fun n => p (hi - n)) 0 (hi - lo) =
      finitePhysicalArc p lo hi := by
  ext x
  constructor
  · rintro (⟨n, _, hn, hx⟩ | ⟨n, _, hn, hx⟩)
    · exact Or.inl ⟨hi - n, by omega, by omega, hx⟩
    · refine Or.inr ⟨hi - (n + 1), by omega, by omega, ?_⟩
      have he : hi - (n + 1) + 1 = hi - n := by omega
      simpa only [he, segment_symm] using hx
  · rintro (⟨n, hnlo, hnhi, hx⟩ | ⟨n, hnlo, hnhi, hx⟩)
    · exact Or.inl ⟨hi - n, by omega, by omega, by
        simpa only [Nat.sub_sub_self hnhi] using hx⟩
    · refine Or.inr ⟨hi - (n + 1), by omega, by omega, ?_⟩
      have he : hi - (hi - (n + 1)) = n + 1 := by omega
      have he' : hi - (hi - (n + 1) + 1) = n := by omega
      simpa only [he, he', segment_symm] using hx

theorem finitePhysicalArc_translate (p : ℕ → Point) (lo hi : ℕ) (w : Point) :
    finitePhysicalArc (fun n => p n + w) lo hi =
      (fun x : RealPlane.Plane => x + physicalPoint w) '' finitePhysicalArc p lo hi := by
  ext x
  constructor
  · rintro (⟨n, hnlo, hnhi, rfl⟩ | ⟨n, hnlo, hnhi, hx⟩)
    · exact ⟨physicalPoint (p n), Or.inl ⟨n, hnlo, hnhi, rfl⟩,
        (aux_point_add _ _).symm⟩
    · rw [aux_translated_segment] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, Or.inr ⟨n, hnlo, hnhi, hy⟩, rfl⟩
  · rintro ⟨y, (⟨n, hnlo, hnhi, rfl⟩ | ⟨n, hnlo, hnhi, hy⟩), rfl⟩
    · exact Or.inl ⟨n, hnlo, hnhi, (aux_point_add _ _).symm⟩
    · refine Or.inr ⟨n, hnlo, hnhi, ?_⟩
      rw [aux_translated_segment]
      exact ⟨y, hy, rfl⟩

variable {Label : Type*} [DecidableEq Label]
variable {law : Model.InteractionLaw (GluePort Label)}

/-- The paper's embedded subpath, retaining Printed.E's clock. -/
noncomputable def physicalPathArc (P : TypedPath 2 law) (lo hi : ℕ) :
    Set RealPlane.Plane :=
  RealPlane.Printed.E (pathPos P lo)
    ((List.range (hi - lo)).map (fun n => pathPos P (lo + (n + 1)))) ''
      Set.Icc (0 : ℝ) 1

theorem physicalPathArc_image (P : TypedPath 2 law) (lo hi : ℕ) (hle : lo ≤ hi) :
    physicalPathArc P lo hi =
      {RealPlane.toReal (pathPos P lo)} ∪
        {x | ∃ c, lo ≤ c ∧ c < hi ∧
          x ∈ segment ℝ (RealPlane.toReal (pathPos P c))
            (RealPlane.toReal (pathPos P (c + 1)))} := by
  have he := printedE_indexed_image (fun n => pathPos P (lo + n)) (hi - lo)
  simp only [Nat.add_zero] at he
  rw [physicalPathArc, he]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨lo + n.val, by omega, by have := n.isLt; omega, by
      simpa only [Nat.add_assoc] using hn⟩
  · rintro ⟨c, hc, hchi, hx⟩
    refine ⟨⟨c - lo, by omega⟩, ?_⟩
    have hbase : lo + (c - lo) = c := by omega
    have hnext : lo + (c - lo + 1) = c + 1 := by omega
    simpa only [hbase, hnext] using hx

private theorem aux_micro_vertex (P : TypedPath 2 law) (c r : ℕ)
    (hc : c + 1 < P.nodes.length) (hr : r ≤ 4) :
    physicalPoint (embPt P (4 * c + r)) ∈
      segment ℝ (RealPlane.toReal (pathPos P c))
        (RealPlane.toReal (pathPos P (c + 1))) := by
  have hv := microSubsegment_vertex_mem (pathPos P c) (pathPos P (c + 1))
    (u := 0) (v := 4) (s := r) (by decide) (Nat.zero_le _) hr
  have hs : physicalPoint (embPt P (4 * c + r)) ∈
      segment ℝ (physicalPoint (scale4Position (pathPos P c)))
        (physicalPoint (scale4Position (pathPos P (c + 1)))) := by
    apply aux_scaled_segment.mpr
    rw [aux_scale_point, embPt_bond P hc hr]
    simpa only [realPoint, segPt_zero, segPt_four] using hv
  simpa only [physicalPoint_scale4Position] using hs

/-- The micro arc and printed embedding have the same full real carrier. -/
theorem physicalPathArc_eq_finite (P : TypedPath 2 law) (lo hi : ℕ)
    (hle : lo ≤ hi) (hhi : hi + 1 < P.nodes.length) :
    physicalPathArc P lo hi = finitePhysicalArc (embPt P) (4 * lo) (4 * hi) := by
  rw [physicalPathArc_image P lo hi hle]
  ext x
  constructor
  · rintro (hx | ⟨c, hclo, hchi, hx⟩)
    · left
      refine ⟨4 * lo, le_rfl, by omega, ?_⟩
      rw [embPt_tile P (by omega), physicalPoint_scale4Position]
      exact hx
    · have hc : c + 1 < P.nodes.length := by omega
      have hx' : x ∈ segment ℝ
          (physicalPoint (scale4Position (pathPos P c)))
          (physicalPoint (scale4Position (pathPos P (c + 1)))) := by
        simpa only [physicalPoint_scale4Position] using hx
      have hx'' : realScaleFour x ∈ segment ℝ
          (RealPlane.pointToReal (segPt (pathPos P c) (pathPos P (c + 1)) 0))
          (RealPlane.pointToReal (segPt (pathPos P c) (pathPos P (c + 1)) 4)) := by
        simpa only [realPoint, segPt_zero, segPt_four] using aux_scaled_segment.mp hx'
      obtain ⟨r, _, hr, hxr⟩ := microSubsegment_cover _ _ 0 4 (by decide) hx''
      refine Or.inr ⟨4 * c + r, by omega, by omega, ?_⟩
      apply aux_scaled_segment.mpr
      rw [embPt_bond P hc (by omega),
        show 4 * c + r + 1 = 4 * c + (r + 1) by omega,
        embPt_bond P hc (by omega)]
      simpa only [realPoint] using hxr
  · rintro (⟨n, hnlo, hnhi, rfl⟩ | ⟨n, hnlo, hnhi, hx⟩)
    · by_cases hend : n = 4 * hi
      · rw [hend, embPt_tile P (by omega), physicalPoint_scale4Position]
        by_cases he : lo = hi
        · exact Or.inl (by simp [he])
        · refine Or.inr ⟨hi - 1, by omega, by omega, ?_⟩
          simpa only [show hi - 1 + 1 = hi by omega] using
            right_mem_segment ℝ (RealPlane.toReal (pathPos P (hi - 1)))
              (RealPlane.toReal (pathPos P hi))
      · have hmod := Nat.mod_lt n (by decide : 0 < 4)
        have hdiv := Nat.mod_add_div n 4
        have hn : n = 4 * (n / 4) + n % 4 := by omega
        refine Or.inr ⟨n / 4, by omega, by omega, ?_⟩
        simpa only [← hn] using
          aux_micro_vertex P (n / 4) (n % 4) (by omega) (by omega)
    · have hmod := Nat.mod_lt n (by decide : 0 < 4)
      have hdiv := Nat.mod_add_div n 4
      have hn : n = 4 * (n / 4) + n % 4 := by omega
      refine Or.inr ⟨n / 4, by omega, by omega, ?_⟩
      apply (convex_segment (𝕜 := ℝ) _ _).segment_subset ?_ ?_ hx
      · simpa only [← hn] using
          aux_micro_vertex P (n / 4) (n % 4) (by omega) (by omega)
      · have hn' : n + 1 = 4 * (n / 4) + (n % 4 + 1) := by omega
        simpa only [← hn'] using
          aux_micro_vertex P (n / 4) (n % 4 + 1) (by omega) (by omega)

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ u m v s : ℕ} {a : ℤ} {f : ℤ → Point}

/-- The real g_n: the state cut of H1--H3 in physical tile coordinates. -/
noncomputable def stateGCurve (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) : ℝ → RealPlane.Plane :=
  physicalCurve (h.stateCut hs)

noncomputable def stateGCarrier (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) : Set RealPlane.Plane :=
  physicalCarrier (h.stateCut hs)

noncomputable def stateGRegion (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) : Set RealPlane.Plane :=
  physicalClosedRight (h.stateCut hs)

/-- The real h_n used in restriction, including its south and north tails. -/
noncomputable def sideHCurve (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) : ℝ → RealPlane.Plane :=
  physicalCurve (h.sideCut hs)

noncomputable def sideHCarrier (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) : Set RealPlane.Plane :=
  physicalCarrier (h.sideCut hs)

noncomputable def sideHRegion (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) : Set RealPlane.Plane :=
  physicalClosedRight (h.sideCut hs)

theorem stateGCurve_range (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    Set.range (stateGCurve h hs) = stateGCarrier h hs :=
  physicalCurve_range (h.stateCut hs)

theorem sideHCurve_range (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) :
    Set.range (sideHCurve h hs) = sideHCarrier h hs :=
  physicalCurve_range (h.sideCut hs)

theorem stateGRegion_eq_rightShore (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateGRegion h hs =
      RealPlane.CurveClosedSideFrom (stateGCurve h hs)
        (realUnscaleFour (eastAnchor (h.stateCut hs))) :=
  physicalClosedRight_eq_curveClosedSideFrom (h.stateCut hs) rfl rfl

theorem sideHRegion_eq_rightShore (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) :
    sideHRegion h hs =
      RealPlane.CurveClosedSideFrom (sideHCurve h hs)
        (realUnscaleFour (eastAnchor (h.sideCut hs))) :=
  physicalClosedRight_eq_curveClosedSideFrom (h.sideCut hs) rfl rfl

/-- Parameter-level identification of f_n with the initial part of g_n. -/
theorem stateFCurve_eq_stateGCurve (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) {t : ℝ} (ht : t ≤ 0) :
    stateFCurve f t = stateGCurve h hs (t - (a : ℝ)) := by
  have ha := hs.toNat_cutoff
  by_cases hz : t = 0
  · subst t
    have hzero : stateFCurve f 0 = physicalPoint (f 0) := by
      simpa only [Int.cast_zero] using (stateFCurve_integer f 0)
    rw [hzero]
    have hcut : (h.stateCut hs).cutPt (-a) = f 0 := by
      rw [h.stateCut_cutPt_f hs (by omega)]
      simp
    change physicalPoint (f 0) =
      realUnscaleFour (RealPlane.gridInterpolation (h.stateCut hs).cutPt (0 - (a : ℝ)))
    rw [show (0 : ℝ) - (a : ℝ) = ((-a : ℤ) : ℝ) by simp]
    simp only [physicalPoint, realPoint, RealPlane.gridInterpolation,
      Int.floor_intCast, sub_self, AffineMap.lineMap_apply_zero, hcut]
  · let z : ℤ := ⌊t⌋
    have hzt : z < 0 := RealPlane.floor_lt_int (by
      simpa using (lt_of_le_of_ne ht hz : t < 0))
    have hlo : (z : ℝ) ≤ t := Int.floor_le t
    have hhi : t ≤ (z : ℝ) + 1 := (Int.lt_floor_add_one t).le
    have hleft : (h.stateCut hs).cutPt (z - a) = f z := by
      rw [h.stateCut_cutPt_f hs (by omega)]
      congr 1
      ring
    have hright : (h.stateCut hs).cutPt (z - a + 1) = f (z + 1) := by
      rw [h.stateCut_cutPt_f hs (by omega)]
      congr 1
      ring
    change realUnscaleFour (RealPlane.gridInterpolation f t) =
      realUnscaleFour (RealPlane.gridInterpolation (h.stateCut hs).cutPt (t - (a : ℝ)))
    congr 1
    rw [RealPlane.gridInterpolation_eq_piece f z hlo hhi,
      RealPlane.gridInterpolation_eq_piece (h.stateCut hs).cutPt (z - a)
        (by push_cast; linarith) (by push_cast; linarith),
      hleft, hright]
    congr 1
    push_cast
    ring

theorem stateFCarrier_eq_initialPart (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateFCarrier f = stateGCurve h hs '' Set.Iic (-(a : ℝ)) := by
  rw [← stateFCurve_image]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ≤ 0 := ht
    have hta : t - (a : ℝ) ≤ -(a : ℝ) := by
      linarith only [ht']
    refine ⟨t - (a : ℝ), hta, ?_⟩
    exact (stateFCurve_eq_stateGCurve h hs ht').symm
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ≤ -(a : ℝ) := ht
    have hta : t + (a : ℝ) ≤ 0 := by
      linarith only [ht']
    refine ⟨t + (a : ℝ), hta, ?_⟩
    rw [stateFCurve_eq_stateGCurve h hs hta]
    congr 1
    ring

theorem stateFCurve_injOn (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    Set.InjOn (stateFCurve f) (Set.Iic (0 : ℝ)) := by
  intro t ht t' ht' he
  rw [stateFCurve_eq_stateGCurve h hs ht,
    stateFCurve_eq_stateGCurve h hs ht'] at he
  have he' := physicalCurve_injective (h.stateCut hs) he
  linarith

theorem stateF_endpoint (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateFCurve f 0 = RealPlane.toReal (pathPos P m) := by
  calc
    stateFCurve f 0 = physicalPoint (f 0) := by
      simpa only [Int.cast_zero] using (stateFCurve_integer f 0)
    _ = RealPlane.toReal (pathPos P m) := by
      rw [hs.shape.endpoint, physicalPoint_scale4Position]

theorem stateF_tail_vertices (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) (n : ℕ) :
    stateFCurve f ((a - n : ℤ) : ℝ) =
      physicalPoint (domRayPt P m₀ n + shiftPt P i j s) := by
  rw [stateFCurve_integer, hs.shape.tail]

theorem stateFCarrier_subset_stateG (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateFCarrier f ⊆ stateGCarrier h hs := by
  rw [stateFCarrier_eq_initialPart h hs, ← stateGCurve_range h hs]
  rintro x ⟨t, ht, htx⟩
  exact ⟨t, htx⟩

/-- H2 at every real point of f_n. -/
theorem stateF_subset_workspace (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateFCarrier f ⊆ physicalClosedRight h.cut := by
  intro x hx
  exact physicalCarrier_subset_closedRight h.cut (h.stateCut hs)
    (h.stateCut_inClosedRight hs) (stateFCarrier_subset_stateG h hs hx)

/-- H2's exact single contact with c. -/
theorem stateF_inter_workspace (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateFCarrier f ∩ physicalCarrier h.cut =
      {RealPlane.toReal (pathPos P m)} := by
  have hend : physicalPoint (f 0) = RealPlane.toReal (pathPos P m) := by
    rw [hs.shape.endpoint, physicalPoint_scale4Position]
  ext x
  constructor
  · rintro ⟨⟨z, hz, hx⟩, hc⟩
    have he : x = physicalPoint (f 0) :=
      aux_segment_contact h.cut (hs.shape.step z hz) (by
        intro p hp hon
        rcases hp with rfl | rfl
        · have he := (hs.inC z (by omega)).2.mp hon
          simpa only [he]
        · have he := (hs.inC (z + 1) (by omega)).2.mp hon
          simpa only [he]) hx hc
    exact he.trans hend
  · intro hx
    have he : x = physicalPoint (f 0) := hx.trans hend.symm
    rw [he]
    refine ⟨⟨-1, by norm_num, ?_⟩, ?_⟩
    · simpa using (right_mem_segment ℝ
        (physicalPoint (f (-1))) (physicalPoint (f 0)))
    · exact (physicalPoint_mem_carrier_iff h.cut (f 0)).mpr
        ((hs.inC 0 le_rfl).2.mpr rfl)

/-- H3 for the full real translated curves. -/
theorem stateF_translates_disjoint (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) (q : ℕ) (hq : 1 ≤ q) :
    Disjoint (stateFCarrier (fun z => f z + shiftPt P i j q)) (stateFCarrier f) ∧
      Disjoint (stateFCarrier (fun z => f z + shiftPt P i j q))
        (physicalCarrier h.cut) := by
  have hsep := hs.sep q hq
  constructor
  · rw [Set.disjoint_left]
    rintro x ⟨z, hz, hx⟩ ⟨z', hz', hx'⟩
    exact (Set.disjoint_left.mp
      (aux_segment_disjoint
        (unitStep_add (hs.shape.step z hz) _)
        (hs.shape.step z' hz')
        (hsep.1 z z' (by omega) (by omega))
        (hsep.1 z (z' + 1) (by omega) (by omega))
        (hsep.1 (z + 1) z' (by omega) (by omega))
        (hsep.1 (z + 1) (z' + 1) (by omega) (by omega)))) hx hx'
  · rw [Set.disjoint_left]
    rintro x ⟨z, hz, hx⟩ hc
    exact (Set.disjoint_left.mp
      (aux_segment_avoids_carrier h.cut
        (unitStep_add (hs.shape.step z hz) _)
        (hsep.2 z (by omega)) (hsep.2 (z + 1) (by omega)))) hx hc

private theorem aux_finite_contact (κ : TwoEndedCut)
    (p : ℕ → Point) (lo hi : ℕ) (v : Point)
    (hstep : ∀ n, lo ≤ n → n < hi → UnitStep (p n) (p (n + 1)))
    (hcontact : ∀ n, lo ≤ n → n ≤ hi → κ.OnCut (p n) → p n = v) :
    finitePhysicalArc p lo hi ∩ physicalCarrier κ ⊆ {physicalPoint v} := by
  rintro x ⟨hx, hc⟩
  rcases hx with ⟨n, hlo, hhi, rfl⟩ | ⟨n, hlo, hhi, hx⟩
  · exact congrArg physicalPoint
      (hcontact n hlo hhi ((physicalPoint_mem_carrier_iff κ (p n)).mp hc))
  · exact aux_segment_contact κ (hstep n hlo hhi) (by
      intro w hw hon
      rcases hw with rfl | rfl
      · exact hcontact n hlo hhi.le hon
      · exact hcontact (n + 1) (by omega) (by omega) hon) hx hc

/-- H4 at all real points of the translated source arc, against c and g_n. -/
theorem ordinary_real_contacts (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) :
    (finitePhysicalArc (fun t => embPt P t + shiftPt P i j 1) (4 * u) (4 * m) ∩
        physicalCarrier h.cut ⊆ {RealPlane.toReal (pathPos P v)}) ∧
      (finitePhysicalArc (fun t => embPt P t + shiftPt P i j 1) (4 * u) (4 * m) ∩
        stateGCarrier h hs.toPartialState ⊆ {RealPlane.toReal (pathPos P v)}) := by
  have hk := h.lt_len
  have hmk := hs.contact.mv.trans hs.contact.hi
  have hstep : ∀ t, 4 * u ≤ t → t < 4 * m →
      UnitStep (embPt P t + shiftPt P i j 1)
        (embPt P (t + 1) + shiftPt P i j 1) :=
    fun t _ ht => unitStep_add (embPt_step P (by omega)) _
  constructor
  · simpa only [physicalPoint_scale4Position] using
      aux_finite_contact h.cut _ (4 * u) (4 * m) (scale4Position (pathPos P v))
        hstep (fun t hlo hhi hon =>
          hs.contact.cut_once _ ⟨t, hlo, hhi, rfl⟩ hon)
  · simpa only [physicalPoint_scale4Position, stateGCarrier] using
      aux_finite_contact (h.stateCut hs.toPartialState) _
        (4 * u) (4 * m) (scale4Position (pathPos P v)) hstep
        (fun t hlo hhi hon => hs.contact.bdry_once _ ⟨t, hlo, hhi, rfl⟩
          ((h.stateCut_onCut_iff hs.toPartialState _).mp hon))

theorem stateGRegion_subset_workspace (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateGRegion h hs ⊆ physicalClosedRight h.cut :=
  physicalClosedRight_subset_of_upward h.cut (h.stateCut hs)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (h.stateCut_inClosedRight hs)

theorem sideHRegion_subset_workspace (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hs : OrdinaryState h m₀ u m v s a f) :
    sideHRegion h hs ⊆ physicalClosedRight h.cut :=
  physicalClosedRight_subset_of_upward h.cut (h.sideCut hs)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (h.sideCut_inClosedRight hm hs)

theorem stateGRegion_source_iff (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) (t : ℕ)
    (hlo : 4 * (i + 1) ≤ t) (hhi : t ≤ 4 * k) :
    physicalPoint (embPt P t) ∈ stateGRegion h hs ↔ 4 * m ≤ t := by
  rw [stateGRegion, physicalPoint_mem_closedRight_iff]
  exact (h.stateCut_facts hs).2.2.2 t hlo hhi

theorem sideHRegion_source_iff (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hs : OrdinaryState h m₀ u m v s a f) (t : ℕ)
    (hlo : 4 * (i + 1) ≤ t) (hhi : t ≤ 4 * k) :
    physicalPoint (embPt P t) ∈ sideHRegion h hs ↔ 4 * v ≤ t := by
  rw [sideHRegion, physicalPoint_mem_closedRight_iff]
  exact (h.side_facts hm hs).2 t hlo hhi

/-- S40's corrected Case-B shift, transferred to the real H1--H3 package. -/
theorem caseB_real_state (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hs : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (he : ExtremalContact P i j k u m b t m') (hB : m < m') :
    Continuous (stateFCurve (caseBCurve P i j b m t f)) ∧
      Set.InjOn (stateFCurve (caseBCurve P i j b m t f)) (Set.Iic (0 : ℝ)) ∧
      stateFCarrier (caseBCurve P i j b m t f) ⊆ physicalClosedRight h.cut ∧
      stateFCarrier (caseBCurve P i j b m t f) ∩ physicalCarrier h.cut =
        {RealPlane.toReal (pathPos P m')} ∧
      ∀ q : ℕ, 1 ≤ q →
        Disjoint (stateFCarrier (fun z => caseBCurve P i j b m t f z + shiftPt P i j q))
            (stateFCarrier (caseBCurve P i j b m t f)) ∧
          Disjoint (stateFCarrier
            (fun z => caseBCurve P i j b m t f z + shiftPt P i j q))
            (physicalCarrier h.cut) := by
  let hnew := h.caseB_partialState hm hs he hB
  exact ⟨stateFCurve_continuous _, stateFCurve_injOn h hnew,
    stateF_subset_workspace h hnew, stateF_inter_workspace h hnew,
    fun q hq => stateF_translates_disjoint h hnew q hq⟩

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ m s : ℕ} {a : ℤ} {f : ℤ → Point}

/-- H1's finite pieces, interpreted on every real micro interval. -/
theorem stateFCurve_real_pieces (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    ∃ (N : ℕ) (b : ℕ → ℤ) (p q r : ℕ → ℕ) (rev : ℕ → Bool),
      b 0 = a ∧ b N = 0 ∧
        ∀ l < N, i + 1 ≤ p l ∧ p l ≤ q l ∧ q l ≤ k ∧
          b (l + 1) = b l + 4 * ((q l : ℤ) - p l) ∧
          stateFCurve f (b l : ℝ) =
            physicalPoint (embPt P (if rev l then 4 * q l else 4 * p l) +
              shiftPt P i j (r l)) ∧
          ∀ n : ℕ, n < 4 * (q l - p l) →
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              stateFCurve f ((b l : ℝ) + (n : ℝ) + t) =
                AffineMap.lineMap
                  (physicalPoint
                    (embPt P (if rev l then 4 * q l - n else 4 * p l + n) +
                      shiftPt P i j (r l)))
                  (physicalPoint
                    (embPt P (if rev l then 4 * q l - (n + 1)
                      else 4 * p l + (n + 1)) + shiftPt P i j (r l))) t := by
  obtain ⟨N, b, p, q, r, rev, hb, hbN, hpieces⟩ := hs.shape.pieces
  refine ⟨N, b, p, q, r, rev, hb, hbN, ?_⟩
  intro l hl
  obtain ⟨hlo, hpq, hhi, htime, hpiece⟩ := hpieces l hl
  have hstart : stateFCurve f (b l : ℝ) =
      physicalPoint (embPt P (if rev l then 4 * q l else 4 * p l) +
        shiftPt P i j (r l)) := by
    rw [stateFCurve_integer]
    simpa only [Nat.cast_zero, add_zero, Nat.sub_zero] using
      congrArg physicalPoint (hpiece 0 (Nat.zero_le _))
  exact ⟨hlo, hpq, hhi, htime, hstart, fun n hn t ht =>
    curvePiece_real_interpolation P i j f (b l) (p l) (q l) (r l) (rev l)
      hpiece hn ht⟩

/-- H1's south tail at every real time, with the micro clock's speed made explicit. -/
theorem stateFCurve_south_formula (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) {t : ℝ} (ht : t ≤ (a : ℝ)) :
    stateFCurve f t =
      ((physicalPoint (f a)).1,
        (physicalPoint (f a)).2 + (t - (a : ℝ)) / 4) := by
  have ha : (a : ℝ) ≤ 0 := by exact_mod_cast hs.shape.cutoff_nonpos
  rw [stateFCurve_eq_stateGCurve h hs (ht.trans ha)]
  unfold stateGCurve physicalCurve
  rw [RealPlane.gridInterpolation_cutPt_nonpos
    (h.stateCut hs) (t - (a : ℝ)) (by linarith)]
  have hbase : (h.stateCut hs).core.pt 0 = f a := by
    rw [h.stateCut_pt hs (by unfold stateLen; omega),
      stateFn_R1 (Nat.zero_le _)]
    simp
  have hx : (h.stateCut hs).X0 = (f a).1 := by
    change ((h.stateCut hs).core.pt 0).1 = _
    rw [hbase]
  have hy : (h.stateCut hs).y0 = (f a).2 := by
    change ((h.stateCut hs).core.pt 0).2 = _
    rw [hbase]
  have hcoef : ((h.stateCut hs).d0.coefficient : ℝ) = -1 := by
    have hcoefInt : (h.stateCut hs).d0.coefficient = (-1 : ℤ) := rfl
    exact_mod_cast hcoefInt
  rw [hx, hy, hcoef]
  apply Prod.ext <;>
    dsimp [physicalPoint, realUnscaleFour, realPoint, RealPlane.pointToReal] <;> ring

/-- The tail base is exactly the dominant ray translated by the state level. -/
theorem stateFCurve_tail_base (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    physicalPoint (f a) =
      physicalPoint (domRayPt P m₀ 0) + physicalPoint (shiftPt P i j s) := by
  have he := congrArg physicalPoint (hs.shape.tail 0)
  simpa only [Nat.cast_zero, sub_zero, aux_point_add] using he

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ u m v s : ℕ} {a : ℤ} {f : ℤ → Point}

theorem stateGCurve_continuous (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) : Continuous (stateGCurve h hs) :=
  physicalCurve_continuous (h.stateCut hs)

theorem stateGCurve_injective (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) : Function.Injective (stateGCurve h hs) :=
  physicalCurve_injective (h.stateCut hs)

theorem sideHCurve_continuous (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) : Continuous (sideHCurve h hs) :=
  physicalCurve_continuous (h.sideCut hs)

theorem sideHCurve_injective (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) : Function.Injective (sideHCurve h hs) :=
  physicalCurve_injective (h.sideCut hs)

theorem stateGCarrier_lattice_iff (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) (p : Point) :
    physicalPoint p ∈ stateGCarrier h hs ↔ StateBoundaryPoint P k m f p :=
  (physicalPoint_mem_carrier_iff (h.stateCut hs) p).trans
    (h.stateCut_onCut_iff hs p)

theorem stateGRegion_lattice_iff (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) (p : Point) :
    physicalPoint p ∈ stateGRegion h hs ↔ (h.stateCut hs).ClosedRight p :=
  physicalPoint_mem_closedRight_iff (h.stateCut hs) p

theorem sideHCarrier_lattice_iff (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) (p : Point) :
    physicalPoint p ∈ sideHCarrier h hs ↔ (h.sideCut hs).OnCut p :=
  physicalPoint_mem_carrier_iff (h.sideCut hs) p

/-- Exact identification of the real H_n with the pre-existing sideRegion. -/
theorem sideHRegion_lattice_iff (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) (p : Point) :
    physicalPoint p ∈ sideHRegion h hs ↔ p ∈ h.sideRegion hs :=
  physicalPoint_mem_closedRight_iff (h.sideCut hs) p

theorem stateG_rightEdge_transfer (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) (e : UnitEdge)
    (he : (h.stateCut hs).isCutEdge e) :
    segment ℝ (physicalPoint e.base) (physicalPoint e.tip) ⊆
      physicalClosedRight h.cut :=
  physical_rightEdge_segment h.cut e (h.stateCut_inClosedRight hs e he)

theorem sideH_rightEdge_transfer (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hs : OrdinaryState h m₀ u m v s a f) (e : UnitEdge)
    (he : (h.sideCut hs).isCutEdge e) :
    segment ℝ (physicalPoint e.base) (physicalPoint e.tip) ⊆
      physicalClosedRight h.cut :=
  physical_rightEdge_segment h.cut e (h.sideCut_inClosedRight hm hs e he)

/-- Initialization supplies the same real H1--H3 conclusions. -/
theorem initial_real_state (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀) :
    Set.InjOn (stateFCurve (initialCurve P m₀)) (Set.Iic (0 : ℝ)) ∧
      stateFCarrier (initialCurve P m₀) ⊆ physicalClosedRight h.cut ∧
      stateFCarrier (initialCurve P m₀) ∩ physicalCarrier h.cut =
        {RealPlane.toReal (pathPos P m₀)} ∧
      ∀ q : ℕ, 1 ≤ q →
        Disjoint (stateFCarrier (fun z => initialCurve P m₀ z + shiftPt P i j q))
            (stateFCarrier (initialCurve P m₀)) ∧
          Disjoint (stateFCarrier (fun z => initialCurve P m₀ z + shiftPt P i j q))
            (physicalCarrier h.cut) := by
  let hs := h.initial_partialState hm
  exact ⟨stateFCurve_injOn h hs, stateF_subset_workspace h hs,
    stateF_inter_workspace h hs, fun q hq => stateF_translates_disjoint h hs q hq⟩

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

theorem physicalCarrier_eq_ray_finiteArc_ray (κ : TwoEndedCut) :
    physicalCarrier κ =
      (RealPlane.RealVerticalRay (physicalPoint (κ.core.pt 0)) κ.d0 ∪
        finitePhysicalArc κ.core.pt 0 κ.m) ∪
        RealPlane.RealVerticalRay (physicalPoint (κ.core.pt κ.m)) κ.d1 := by
  ext x
  constructor
  · intro hx
    rw [physicalCarrier_eq_ray_core_ray] at hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Or.inl (Or.inr (Or.inr ⟨n.val, Nat.zero_le _, n.isLt, hn⟩))
    · exact Or.inr hx
  · rintro ((hx | (⟨n, _, hn, rfl⟩ | ⟨n, _, hn, hx⟩)) | hx)
    · rw [physicalCarrier_eq_ray_core_ray]
      exact Or.inl (Or.inl hx)
    · exact (physicalPoint_mem_carrier_iff κ (κ.core.pt n)).mpr
        ⟨n, κ.cutPt_nat hn⟩
    · rw [physicalCarrier_eq_ray_core_ray]
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hx⟩))
    · rw [physicalCarrier_eq_ray_core_ray]
      exact Or.inr hx

theorem physicalCurve_south_image (κ : TwoEndedCut) (hd : κ.d0 = .negative) :
    physicalCurve κ '' Set.Iic (0 : ℝ) =
      RealPlane.RealVerticalRay (physicalPoint (κ.core.pt 0)) .negative := by
  have hnegative : (AxisSign.negative.coefficient : ℝ) = -1 := by
    norm_num [AxisSign.coefficient]
  have hcoef : (κ.d0.coefficient : ℝ) = -1 := by
    rw [hd]
    exact hnegative
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    change t ≤ 0 at ht
    rw [physicalCurve, RealPlane.gridInterpolation_cutPt_nonpos κ t ht]
    change (κ.X0 : ℝ) / 4 = (κ.X0 : ℝ) / 4 ∧
      0 ≤ (AxisSign.negative.coefficient : ℝ) *
        (((κ.y0 : ℝ) - (κ.d0.coefficient : ℝ) * t) / 4 - (κ.y0 : ℝ) / 4)
    refine ⟨rfl, ?_⟩
    rw [hnegative, hcoef]
    linarith only [ht]
  · intro hx
    change x.1 = (κ.X0 : ℝ) / 4 ∧
      0 ≤ (AxisSign.negative.coefficient : ℝ) *
        (x.2 - (κ.y0 : ℝ) / 4) at hx
    rw [hnegative] at hx
    have ht : 4 * x.2 - (κ.y0 : ℝ) ≤ 0 := by
      linarith only [hx.2]
    refine ⟨4 * x.2 - (κ.y0 : ℝ), ht, ?_⟩
    rw [physicalCurve, RealPlane.gridInterpolation_cutPt_nonpos κ _ ht, hcoef]
    apply Prod.ext
    · exact hx.1.symm
    · dsimp [realUnscaleFour]
      ring

theorem physicalCurve_finite_image (κ : TwoEndedCut) (N : ℕ) (hN : N ≤ κ.m) :
    physicalCurve κ '' Set.Icc (0 : ℝ) (N : ℝ) =
      finitePhysicalArc κ.core.pt 0 N := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hend : t = (N : ℝ)
    · subst t
      left
      refine ⟨N, Nat.zero_le _, le_rfl, ?_⟩
      simp [physicalCurve, physicalPoint, realPoint, RealPlane.gridInterpolation,
        κ.cutPt_nat hN]
    · have hzlo : (0 : ℤ) ≤ ⌊t⌋ :=
        Int.le_floor.mpr (by simpa only [Int.cast_zero] using ht.1)
      have hzhi : ⌊t⌋ < (N : ℤ) :=
        RealPlane.floor_lt_int (by exact_mod_cast (lt_of_le_of_ne ht.2 hend))
      let n : ℕ := (⌊t⌋).toNat
      have hn : (n : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg hzlo
      have hnhi : n < N := by omega
      refine Or.inr ⟨n, Nat.zero_le _, hnhi, ?_⟩
      apply aux_scaled_segment.mpr
      simp only [physicalCurve, realScaleFour_unscale]
      have hp := RealPlane.gridInterpolation_mem_piece κ.cutPt t
      rw [← hn, κ.cutPt_nat (by omega),
        show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by simp,
        κ.cutPt_nat (by omega)] at hp
      exact hp
  · rintro (⟨n, _, hn, rfl⟩ | ⟨n, _, hn, hx⟩)
    · refine ⟨(n : ℝ), ⟨by positivity, by exact_mod_cast hn⟩, ?_⟩
      simp [physicalCurve, physicalPoint, realPoint, RealPlane.gridInterpolation,
        κ.cutPt_nat (hn.trans hN)]
    · have hx' := aux_scaled_segment.mp hx
      rw [segment_eq_image_lineMap] at hx'
      obtain ⟨u, hu, he⟩ := hx'
      have hnreal : (n : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (show n + 1 ≤ N by omega)
      refine ⟨(n : ℝ) + u, ⟨?_, by linarith [hu.2]⟩, ?_⟩
      · have hnonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
        linarith [hu.1]
      · apply realScaleFour_injective
        simp only [physicalCurve, realScaleFour_unscale]
        rw [RealPlane.gridInterpolation_eq_piece κ.cutPt (n : ℤ)
          (by
            simpa only [Int.cast_natCast] using
              (le_add_of_nonneg_right hu.1 :
                (n : ℝ) ≤ (n : ℝ) + u))
          (by
            simpa only [Int.cast_natCast, add_comm] using
              (add_le_add_left hu.2 (n : ℝ))),
          κ.cutPt_nat (by omega),
          show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by simp,
          κ.cutPt_nat (by omega)]
        simpa only [Int.cast_natCast, add_sub_cancel_left, realPoint] using he

theorem physicalCurve_initial_image (κ : TwoEndedCut) (N : ℕ)
    (hN : N ≤ κ.m) (hd : κ.d0 = .negative) :
    physicalCurve κ '' Set.Iic (N : ℝ) =
      RealPlane.RealVerticalRay (physicalPoint (κ.core.pt 0)) .negative ∪
        finitePhysicalArc κ.core.pt 0 N := by
  have hi : Set.Iic (N : ℝ) = Set.Iic (0 : ℝ) ∪ Set.Icc (0 : ℝ) (N : ℝ) := by
    ext t
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
    constructor
    · intro ht
      rcases le_or_gt t 0 with hzero | hzero
      · exact Or.inl hzero
      · exact Or.inr ⟨hzero.le, ht⟩
    · rintro (ht | ⟨_, ht⟩)
      · exact ht.trans (by positivity)
      · exact ht
  rw [hi, Set.image_union, physicalCurve_south_image κ hd,
    physicalCurve_finite_image κ N hN]

variable {Label : Type*} [DecidableEq Label]
variable {law : Model.InteractionLaw (GluePort Label)}

/-- Consecutive micro segments of one bond form exactly its real subsegment. -/
theorem physicalBondArc_eq_segment (P : TypedPath 2 law) (c lo hi : ℕ)
    (hc : c + 1 < P.nodes.length) (hlt : lo < hi) (hhi : hi ≤ 4) :
    finitePhysicalArc (embPt P) (4 * c + lo) (4 * c + hi) =
      segment ℝ
        (physicalPoint (segPt (pathPos P c) (pathPos P (c + 1)) lo))
        (physicalPoint (segPt (pathPos P c) (pathPos P (c + 1)) hi)) := by
  ext x
  constructor
  · rintro (⟨n, hnlo, hnhi, rfl⟩ | ⟨n, hnlo, hnhi, hx⟩)
    · apply aux_scaled_segment.mpr
      rw [aux_scale_point, show n = 4 * c + (n - 4 * c) by omega,
        embPt_bond P hc (by omega)]
      exact microSubsegment_vertex_mem _ _ hlt (by omega) (by omega)
    · apply aux_scaled_segment.mpr
      have hx' := aux_scaled_segment.mp hx
      rw [show n = 4 * c + (n - 4 * c) by omega,
        embPt_bond P hc (by omega),
        show 4 * c + (n - 4 * c) + 1 = 4 * c + (n - 4 * c + 1) by omega,
        embPt_bond P hc (by omega)] at hx'
      exact microSubsegment_subset _ _ hlt (by omega) (by omega) hx'
  · intro hx
    obtain ⟨r, hrlo, hrhi, hxr⟩ :=
      microSubsegment_cover _ _ lo hi hlt (aux_scaled_segment.mp hx)
    refine Or.inr ⟨4 * c + r, by omega, by omega, ?_⟩
    apply aux_scaled_segment.mpr
    rw [embPt_bond P hc (by omega),
      show 4 * c + r + 1 = 4 * c + (r + 1) by omega,
      embPt_bond P hc (by omega)]
    exact hxr

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ m s : ℕ} {a : ℤ} {f : ℤ → Point}

theorem stateFCarrier_eq_tail_core (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateFCarrier f =
      RealPlane.RealVerticalRay (physicalPoint (f a)) .negative ∪
        finitePhysicalArc (fun n => f (a + n)) 0 (-a).toNat := by
  have ha := hs.toNat_cutoff
  have hA : (-a).toNat ≤ (h.stateCut hs).m := by
    rw [h.stateCut_m]
    unfold stateLen
    omega
  have htime : (-(a : ℝ)) = (((-a).toNat : ℕ) : ℝ) := by
    exact_mod_cast ha.symm
  rw [stateFCarrier_eq_initialPart h hs, htime]
  change physicalCurve (h.stateCut hs) '' Set.Iic (((-a).toNat : ℕ) : ℝ) = _
  rw [physicalCurve_initial_image (h.stateCut hs) (-a).toNat hA rfl]
  have hbase : (h.stateCut hs).core.pt 0 = f a := by
    rw [h.stateCut_pt hs (by unfold stateLen; omega), stateFn_R1 (Nat.zero_le _)]
    simp
  rw [hbase]
  congr 1
  apply finitePhysicalArc_congr
  intro n _ hn
  rw [h.stateCut_pt hs (by unfold stateLen; omega), stateFn_R1 hn]

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

theorem physicalVerticalRay_translate (p w : Point) (d : AxisSign) :
    RealPlane.RealVerticalRay (physicalPoint (p + w)) d =
      (fun x : RealPlane.Plane => x + physicalPoint w) ''
        RealPlane.RealVerticalRay (physicalPoint p) d := by
  rw [aux_point_add]
  ext x
  constructor
  · intro hx
    refine ⟨x - physicalPoint w, ?_, sub_add_cancel _ _⟩
    rcases hx with ⟨hx, hy⟩
    constructor
    · change x.1 - (physicalPoint w).1 = (physicalPoint p).1
      change x.1 = (physicalPoint p).1 + (physicalPoint w).1 at hx
      linarith
    · change 0 ≤ (d.coefficient : ℝ) *
        (x.2 - (physicalPoint w).2 - (physicalPoint p).2)
      change 0 ≤ (d.coefficient : ℝ) *
        (x.2 - ((physicalPoint p).2 + (physicalPoint w).2)) at hy
      convert hy using 1 <;> ring
  · rintro ⟨y, ⟨hx, hy⟩, rfl⟩
    constructor
    · change y.1 + (physicalPoint w).1 =
        (physicalPoint p).1 + (physicalPoint w).1
      exact congrArg (fun r : ℝ => r + (physicalPoint w).1) hx
    · change 0 ≤ (d.coefficient : ℝ) *
        (y.2 + (physicalPoint w).2 -
          ((physicalPoint p).2 + (physicalPoint w).2))
      convert hy using 1 <;> ring

variable {Label : Type*} [DecidableEq Label]
variable {law : Model.InteractionLaw (GluePort Label)}

noncomputable def physicalExitHalf (P : TypedPath 2 law) (k : ℕ) :
    Set RealPlane.Plane :=
  segment ℝ (RealPlane.toReal (pathPos P k)) (physicalPoint (glueMid P k))

theorem finitePhysicalArc_suffix (P : TypedPath 2 law) (lo k : ℕ)
    (hle : lo ≤ k) (hk : k + 1 < P.nodes.length) :
    finitePhysicalArc (embPt P) (4 * lo) (4 * k + 2) =
      physicalPathArc P lo k ∪ physicalExitHalf P k := by
  rw [finitePhysicalArc_split (embPt P) (4 * lo) (4 * k) (4 * k + 2)
    (by omega) (by omega), ← physicalPathArc_eq_finite P lo k hle hk]
  congr 1
  simpa only [Nat.add_zero, segPt_zero, segPt_two,
    physicalPoint_scale4Position, physicalExitHalf, glueMid] using
      physicalBondArc_eq_segment P k 0 2 hk (by decide) (by decide)

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ u m v s : ℕ} {a : ℤ} {f : ℤ → Point}

theorem stateFCarrier_translate_tail_core (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) (w : Point) :
    stateFCarrier (fun z => f z + w) =
      RealPlane.RealVerticalRay (physicalPoint (f a + w)) .negative ∪
        finitePhysicalArc (fun n => f (a + n) + w) 0 (-a).toNat := by
  rw [stateFCarrier_translate, stateFCarrier_eq_tail_core h hs, Set.image_union,
    ← physicalVerticalRay_translate, ← finitePhysicalArc_translate]

private theorem aux_state_core (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    finitePhysicalArc (stateFn P m a f) 0 (stateLen k m a) =
      finitePhysicalArc (fun n => f (a + n)) 0 (-a).toNat ∪
        finitePhysicalArc (embPt P) (4 * m) (4 * k + 2) := by
  have hmk := hs.shape.m_hi
  rw [finitePhysicalArc_split _ 0 (-a).toNat (stateLen k m a)
    (Nat.zero_le _) (by unfold stateLen; omega)]
  congr 1
  · apply finitePhysicalArc_congr
    intro n _ hn
    exact stateFn_R1 hn
  · have hlen : stateLen k m a = (-a).toNat + (4 * k + 2 - 4 * m) := by
      unfold stateLen
      omega
    rw [hlen, ← finitePhysicalArc_reindex]
    calc
      finitePhysicalArc (fun n => stateFn P m a f ((-a).toNat + n)) 0
          (4 * k + 2 - 4 * m) =
        finitePhysicalArc (fun n => embPt P (4 * m + n)) 0
          (4 * k + 2 - 4 * m) := by
            apply finitePhysicalArc_congr
            intro n _ _
            rw [stateFn_R2 hs (by omega)]
            simp
      _ = finitePhysicalArc (embPt P) (4 * m) (4 * m + (4 * k + 2 - 4 * m)) :=
        finitePhysicalArc_reindex _ _ _
      _ = finitePhysicalArc (embPt P) (4 * m) (4 * k + 2) := by
        congr 1
        omega

/-- The physical concatenation defining g_n: f_n, printed suffix,
exit halfbond, and north visibility ray. -/
theorem stateGCarrier_eq_named_pieces (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    stateGCarrier h hs =
      (stateFCarrier f ∪
        (physicalPathArc P m k ∪ physicalExitHalf P k)) ∪
          RealPlane.RealVerticalRay (physicalPoint (glueMid P k)) .positive := by
  have hmk := hs.shape.m_hi
  have hstart : (h.stateCut hs).core.pt 0 = f a := by
    rw [h.stateCut_pt hs (by unfold stateLen; omega), stateFn_R1 (Nat.zero_le _)]
    simp
  have hend : (h.stateCut hs).core.pt (h.stateCut hs).m = glueMid P k := by
    rw [h.stateCut_end hs, h.glueMid_eq]
  have hcore :
      finitePhysicalArc (h.stateCut hs).core.pt 0 (h.stateCut hs).m =
        finitePhysicalArc (stateFn P m a f) 0 (stateLen k m a) := by
    rw [h.stateCut_m]
    apply finitePhysicalArc_congr
    intro n _ hn
    exact h.stateCut_pt hs hn
  rw [stateGCarrier, physicalCarrier_eq_ray_finiteArc_ray,
    hstart, hend, hcore, aux_state_core h hs,
    finitePhysicalArc_suffix P m k hmk h.lt_len,
    stateFCarrier_eq_tail_core h hs]
  change
    (RealPlane.RealVerticalRay (physicalPoint (f a)) .negative ∪
        (finitePhysicalArc (fun n => f (a + n)) 0 (-a).toNat ∪
          (physicalPathArc P m k ∪ physicalExitHalf P k))) ∪ _ = _
  simp only [Set.union_assoc,
    show (h.stateCut hs).d1 = AxisSign.positive from rfl]

private theorem aux_side_core (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) :
    finitePhysicalArc (sideFn P i j k u m v a f) 0 (sideLen k u m v a) =
      finitePhysicalArc (fun n => f (a + n) + shiftPt P i j 1) 0 (-a).toNat ∪
        (finitePhysicalArc (fun n => embPt P n + shiftPt P i j 1) (4 * u) (4 * m) ∪
          finitePhysicalArc (embPt P) (4 * v) (4 * k + 2)) := by
  have hum := hs.contact.um
  have hvk := hs.contact.hi
  let A := (-a).toNat
  let B := 4 * (m - u)
  have hlen : sideLen k u m v a = A + B + (4 * k + 2 - 4 * v) := by
    dsimp [A, B]
    unfold sideLen
    omega
  rw [finitePhysicalArc_split _ 0 A _ (Nat.zero_le _) (by unfold sideLen; dsimp [A]; omega),
    finitePhysicalArc_split _ A (A + B) _ (by omega) (by rw [hlen]; omega)]
  congr 1
  · apply finitePhysicalArc_congr
    intro n _ hn
    exact sideFn_R1 hn
  · congr 1
    · rw [← finitePhysicalArc_reindex]
      have he :
          finitePhysicalArc (fun n => sideFn P i j k u m v a f (A + n)) 0 B =
            finitePhysicalArc (fun n => embPt P (4 * m - n) + shiftPt P i j 1) 0 B := by
        apply finitePhysicalArc_congr
        intro n _ hn
        rw [sideFn_R2 hs (by dsimp [A]; omega) (by dsimp [A, B] at *; omega)]
        simp [A]
      rw [he, show B = 4 * m - 4 * u by dsimp [B]; omega,
        finitePhysicalArc_reverse (fun n => embPt P n + shiftPt P i j 1)
          (4 * u) (4 * m) (by omega)]
    · rw [hlen, ← finitePhysicalArc_reindex]
      calc
        finitePhysicalArc
            (fun n => sideFn P i j k u m v a f (A + B + n)) 0
            (4 * k + 2 - 4 * v) =
          finitePhysicalArc (fun n => embPt P (4 * v + n)) 0
            (4 * k + 2 - 4 * v) := by
              apply finitePhysicalArc_congr
              intro n _ _
              rw [sideFn_R3 hs (by dsimp [A, B]; omega)]
              congr 1
              dsimp [A, B]
              omega
        _ = finitePhysicalArc (embPt P) (4 * v) (4 * v + (4 * k + 2 - 4 * v)) :=
          finitePhysicalArc_reindex _ _ _
        _ = finitePhysicalArc (embPt P) (4 * v) (4 * k + 2) := by
          congr 1
          omega

/-- The physical h_n carrier: translated f_n, reverse-traversed translated
source arc, source suffix, exit halfbond, and north ray. -/
theorem sideHCarrier_eq_named_pieces (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) :
    sideHCarrier h hs =
      (stateFCarrier (fun z => f z + shiftPt P i j 1) ∪
        ((fun x : RealPlane.Plane => x + physicalPoint (shiftPt P i j 1)) ''
            physicalPathArc P u m ∪
          (physicalPathArc P v k ∪ physicalExitHalf P k))) ∪
        RealPlane.RealVerticalRay (physicalPoint (glueMid P k)) .positive := by
  have hum := hs.contact.um
  have hmk := hs.contact.mv.trans hs.contact.hi
  have hvk := hs.contact.hi
  have hstart : (h.sideCut hs).core.pt 0 = f a + shiftPt P i j 1 := by
    rw [h.sideCut_pt hs (by unfold sideLen; omega), sideFn_R1 (Nat.zero_le _)]
    simp
  have hend : (h.sideCut hs).core.pt (h.sideCut hs).m = glueMid P k := by
    rw [h.sideCut_m, h.sideCut_pt hs le_rfl, sideFn_L hs, h.glueMid_eq]
  have hcore :
      finitePhysicalArc (h.sideCut hs).core.pt 0 (h.sideCut hs).m =
        finitePhysicalArc (sideFn P i j k u m v a f) 0 (sideLen k u m v a) := by
    rw [h.sideCut_m]
    apply finitePhysicalArc_congr
    intro n _ hn
    exact h.sideCut_pt hs hn
  rw [sideHCarrier, physicalCarrier_eq_ray_finiteArc_ray,
    hstart, hend, hcore, aux_side_core h hs,
    finitePhysicalArc_suffix P v k hvk h.lt_len,
    finitePhysicalArc_translate (embPt P) (4 * u) (4 * m) (shiftPt P i j 1),
    ← physicalPathArc_eq_finite P u m hum (by have := h.lt_len; omega),
    stateFCarrier_translate_tail_core h hs.toPartialState]
  change
    (RealPlane.RealVerticalRay (physicalPoint (f a + shiftPt P i j 1)) .negative ∪
      (finitePhysicalArc (fun n => f (a + n) + shiftPt P i j 1) 0 (-a).toNat ∪
        ((fun x : RealPlane.Plane => x + physicalPoint (shiftPt P i j 1)) ''
            physicalPathArc P u m ∪
          (physicalPathArc P v k ∪ physicalExitHalf P k)))) ∪ _ = _
  simp only [Set.union_assoc,
    show (h.sideCut hs).d1 = AxisSign.positive from rfl]

end RealAuxCurves

namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

variable {Label : Type*} [DecidableEq Label]
variable {law : Model.InteractionLaw (GluePort Label)}

/-- The translated printed embedding used in H4, with its original clock. -/
noncomputable def physicalTransArc (P : TypedPath 2 law) (i j lo hi : ℕ) (q : ℤ) :
    Set RealPlane.Plane :=
  (fun x : RealPlane.Plane => x + physicalPoint (shiftPt P i j q)) ''
    physicalPathArc P lo hi

theorem physicalTransArc_eq_finite (P : TypedPath 2 law) (i j lo hi : ℕ) (q : ℤ)
    (hle : lo ≤ hi) (hhi : hi + 1 < P.nodes.length) :
    physicalTransArc P i j lo hi q =
      finitePhysicalArc (fun t => embPt P t + shiftPt P i j q) (4 * lo) (4 * hi) := by
  rw [physicalTransArc, physicalPathArc_eq_finite P lo hi hle hhi,
    ← finitePhysicalArc_translate]

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ u m v s : ℕ} {a : ℤ} {f : ℤ → Point}

/-- H4 in the paper's real language: the translated printed arc meets each
boundary at exactly P_v, with the geometric and typed seams retained. -/
theorem ordinary_printed_contacts (h : IsShield S P i j k)
    (hs : OrdinaryState h m₀ u m v s a f) :
    (physicalTransArc P i j u m 1 ∩ physicalCarrier h.cut =
        {RealPlane.toReal (pathPos P v)}) ∧
      (physicalTransArc P i j u m 1 ∩ stateGCarrier h hs.toPartialState =
        {RealPlane.toReal (pathPos P v)}) ∧
      (RealPlane.toReal (pathPos P u) + physicalPoint (shiftPt P i j 1) =
        RealPlane.toReal (pathPos P v)) ∧
      (pathNode P u).2 = (pathNode P v).2 := by
  have hk := h.lt_len
  have hlo := hs.contact.lo
  have hum := hs.contact.um
  have hmv := hs.contact.mv
  have hvk := hs.contact.hi
  have harc := physicalTransArc_eq_finite P i j u m 1 hum (by omega)
  have hin : RealPlane.toReal (pathPos P v) ∈ physicalTransArc P i j u m 1 := by
    rw [harc]
    left
    refine ⟨4 * u, le_rfl, by omega, ?_⟩
    change RealPlane.toReal (pathPos P v) =
      physicalPoint (embPt P (4 * u) + shiftPt P i j 1)
    rw [embPt_tile P (by omega), hs.uv, physicalPoint_scale4Position]
  have hcut : RealPlane.toReal (pathPos P v) ∈ physicalCarrier h.cut := by
    rw [← physicalPoint_scale4Position]
    apply (physicalPoint_mem_carrier_iff h.cut _).mpr
    rw [← embPt_tile P (by omega)]
    exact h.onCut_embPt (by omega) (by omega)
  have hstate : RealPlane.toReal (pathPos P v) ∈ stateGCarrier h hs.toPartialState := by
    rw [← physicalPoint_scale4Position]
    apply (physicalPoint_mem_carrier_iff (h.stateCut hs.toPartialState) _).mpr
    apply (h.stateCut_onCut_iff hs.toPartialState _).mpr
    exact Or.inr (Or.inl ⟨4 * v, by omega, by omega, embPt_tile P (by omega)⟩)
  have hc := ordinary_real_contacts h hs
  simp only [← harc] at hc
  have hseam := congrArg physicalPoint hs.uv
  rw [aux_point_add, physicalPoint_scale4Position, physicalPoint_scale4Position] at hseam
  refine ⟨Set.Subset.antisymm hc.1 ?_, Set.Subset.antisymm hc.2 ?_,
    hseam, hs.contact.typed⟩
  · intro x hx
    have he : x = RealPlane.toReal (pathPos P v) := hx
    rw [he]
    exact ⟨hin, hcut⟩
  · intro x hx
    have he : x = RealPlane.toReal (pathPos P v) := hx
    rw [he]
    exact ⟨hin, hstate⟩

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

private theorem aux_strictLeft_of_not_closedRight (κ : TwoEndedCut) (p : Point)
    (hn : ¬κ.ClosedRight p) : κ.StrictLeft p := by
  have hoff : ¬κ.OnCut p := fun hp => hn (Or.inl hp)
  have hlabels : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
  rcases hlabels (κ.pointParity p) κ.leftValue with hl | hr
  · exact ⟨hoff, hl⟩
  · exact (hn (Or.inr ⟨hoff, hr⟩)).elim

private theorem aux_real_left_excludes_right (κ : TwoEndedCut)
    {x : RealPlane.Plane}
    (hl : realScaleFour x ∈ RealStrictLeft κ)
    (hr : x ∈ physicalClosedRight κ) : False := by
  change realScaleFour x ∈ RealClosedRight κ at hr
  rcases hr with hon | hright
  · obtain ⟨hoff, _⟩ := hl
    exact hoff hon
  · exact (Set.disjoint_left.mp (real_strict_shores_disjoint κ)) hl hright

/-- A closed-right point on a unit segment starting strictly left can only
be its final endpoint. This is the existing real unit-segment theorem. -/
private theorem aux_left_segment_contact (κ : TwoEndedCut)
    {p q : Point} (hpq : UnitStep p q) (hp : κ.StrictLeft p)
    {x : RealPlane.Plane}
    (hx : x ∈ segment ℝ (physicalPoint p) (physicalPoint q))
    (hr : x ∈ physicalClosedRight κ) : x = physicalPoint q := by
  by_contra hne
  apply aux_real_left_excludes_right κ ?_ hr
  apply realSegment_strictLeft_of_start κ hpq hp (aux_scaled_segment.mp hx)
  intro he
  apply hne
  apply realScaleFour_injective
  simpa only [aux_scale_point] using he

private theorem aux_finite_source_restriction (κ : TwoEndedCut)
    (p : ℕ → Point) (lo mid hi : ℕ)
    (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (hstep : ∀ n, lo ≤ n → n < hi → UnitStep (p n) (p (n + 1)))
    (hleft : ∀ n, lo ≤ n → n < mid → κ.StrictLeft (p n))
    (hright : finitePhysicalArc p mid hi ⊆ physicalClosedRight κ) :
    finitePhysicalArc p lo hi ∩ physicalClosedRight κ =
      finitePhysicalArc p mid hi := by
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    rcases hx with ⟨n, hnlo, hnhi, rfl⟩ | ⟨n, hnlo, hnhi, hx⟩
    · by_cases hn : n < mid
      · exfalso
        apply aux_real_left_excludes_right κ ?_ hr
        rw [aux_scale_point]
        exact (strictLeft_realPoint_iff κ).mp (hleft n hnlo hn)
      · exact Or.inl ⟨n, by omega, hnhi, rfl⟩
    · by_cases hn : n < mid
      · have he : x = physicalPoint (p (n + 1)) :=
          aux_left_segment_contact κ (hstep n hnlo hnhi)
            (hleft n hnlo hn) hx hr
        by_cases hnext : n + 1 < mid
        · exfalso
          rw [he] at hr
          apply aux_real_left_excludes_right κ ?_ hr
          rw [aux_scale_point]
          exact (strictLeft_realPoint_iff κ).mp
            (hleft (n + 1) (by omega) hnext)
        · exact Or.inl ⟨n + 1, by omega, by omega, he⟩
      · exact Or.inr ⟨n, by omega, hnhi, hx⟩
  · intro hx
    refine ⟨?_, hright hx⟩
    rcases hx with ⟨n, hnlo, hnhi, he⟩ | ⟨n, hnlo, hnhi, he⟩
    · exact Or.inl ⟨n, hlm.trans hnlo, hnhi, he⟩
    · exact Or.inr ⟨n, hlm.trans hnlo, hnhi, he⟩

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ u m v s : ℕ} {a : ℤ} {f : ℤ → Point}

/-- Reset, mrw. 2340--2359: the full printed source embedding meets G_n
in precisely its suffix from P_m, including real edge interiors. -/
theorem stateGRegion_source_arc (h : IsShield S P i j k)
    (hs : PartialState h m₀ m s a f) :
    physicalPathArc P (i + 1) k ∩ stateGRegion h hs =
      physicalPathArc P m k := by
  have hk := h.lt_len
  have hlo := hs.shape.m_lo
  have hmk := hs.shape.m_hi
  rw [physicalPathArc_eq_finite P (i + 1) k (by omega) hk,
    physicalPathArc_eq_finite P m k hmk hk]
  change finitePhysicalArc (embPt P) (4 * (i + 1)) (4 * k) ∩
      physicalClosedRight (h.stateCut hs) =
    finitePhysicalArc (embPt P) (4 * m) (4 * k)
  refine aux_finite_source_restriction (h.stateCut hs) (embPt P)
    (4 * (i + 1)) (4 * m) (4 * k) (by omega) (by omega)
    (fun n _ hn => embPt_step P (by omega)) ?_ ?_
  · intro n hnlo hnhi
    exact (h.stateCut_facts hs).2.2.1 n hnlo hnhi
  · intro x hx
    have hxarc : x ∈ physicalPathArc P m k := by
      rw [physicalPathArc_eq_finite P m k hmk hk]
      exact hx
    have hcarrier : x ∈ stateGCarrier h hs := by
      rw [stateGCarrier_eq_named_pieces h hs]
      exact Or.inl (Or.inr (Or.inl hxarc))
    change realScaleFour x ∈ RealClosedRight (h.stateCut hs)
    exact Or.inl hcarrier

/-- Restriction, mrw. 2048--2097: H_n meets the full printed source embedding
in exactly E[P_v,...,P_k], including real edge interiors. -/
theorem sideHRegion_source_arc (h : IsShield S P i j k)
    (hm : IsDominant P i j k m₀)
    (hs : OrdinaryState h m₀ u m v s a f) :
    physicalPathArc P (i + 1) k ∩ sideHRegion h hs =
      physicalPathArc P v k := by
  have hk := h.lt_len
  have hlo := hs.contact.lo
  have hum := hs.contact.um
  have hmv := hs.contact.mv
  have hvk := hs.contact.hi
  rw [physicalPathArc_eq_finite P (i + 1) k (by omega) hk,
    physicalPathArc_eq_finite P v k hvk hk]
  change finitePhysicalArc (embPt P) (4 * (i + 1)) (4 * k) ∩
      physicalClosedRight (h.sideCut hs) =
    finitePhysicalArc (embPt P) (4 * v) (4 * k)
  refine aux_finite_source_restriction (h.sideCut hs) (embPt P)
    (4 * (i + 1)) (4 * v) (4 * k) (by omega) (by omega)
    (fun n _ hn => embPt_step P (by omega)) ?_ ?_
  · intro n hnlo hnhi
    apply aux_strictLeft_of_not_closedRight
    intro hr
    have hvn := ((h.side_facts hm hs).2 n hnlo (by omega)).mp hr
    omega
  · intro x hx
    have hxarc : x ∈ physicalPathArc P v k := by
      rw [physicalPathArc_eq_finite P v k hvk hk]
      exact hx
    have hcarrier : x ∈ sideHCarrier h hs := by
      rw [sideHCarrier_eq_named_pieces h hs]
      exact Or.inl (Or.inr (Or.inr (Or.inl hxarc)))
    change realScaleFour x ∈ RealClosedRight (h.sideCut hs)
    exact Or.inl hcarrier

end RealAuxCurves


/-! ## Full real SC-H4' contact restrictions -/

namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

/-- A convex permitted contact set absorbs complete shared unit edges. -/
private theorem specialContact_finiteArc_convex
    (p : ℕ → Point) (lo hi : ℕ) (κ : TwoEndedCut)
    (C : Set RealPlane.Plane)
    (hstep : ∀ n, lo ≤ n → n < hi → UnitStep (p n) (p (n + 1)))
    (hconv : Convex ℝ C)
    (hcontact : ∀ n, lo ≤ n → n ≤ hi →
      κ.OnCut (p n) → physicalPoint (p n) ∈ C) :
    finitePhysicalArc p lo hi ∩ physicalCarrier κ ⊆ C := by
  rintro x ⟨hx, hxcut⟩
  rcases hx with ⟨n, hnlo, hnhi, rfl⟩ | ⟨n, hnlo, hnhi, hxseg⟩
  · exact hcontact n hnlo hnhi
      ((physicalPoint_mem_carrier_iff κ (p n)).mp hxcut)
  · obtain ⟨z, hz⟩ := (aux_cut_segments κ x).mp hxcut
    rcases aux_segment_intersection
        (hstep n hnlo hnhi) (κ.cutPt_unitStep z) hxseg hz with
      hsame | ⟨v, hxv, hvsource, hvcut⟩
    · rcases hsame with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · have hpC : physicalPoint (p n) ∈ C :=
          hcontact n hnlo hnhi.le (by rw [hp]; exact ⟨z, rfl⟩)
        have hqC : physicalPoint (p (n + 1)) ∈ C :=
          hcontact (n + 1) (by omega) (by omega)
            (by rw [hq]; exact ⟨z + 1, rfl⟩)
        exact hconv.segment_subset hpC hqC hxseg
      · have hpC : physicalPoint (p n) ∈ C :=
          hcontact n hnlo hnhi.le (by rw [hp]; exact ⟨z + 1, rfl⟩)
        have hqC : physicalPoint (p (n + 1)) ∈ C :=
          hcontact (n + 1) (by omega) (by omega)
            (by rw [hq]; exact ⟨z, rfl⟩)
        exact hconv.segment_subset hpC hqC hxseg
    · have hvon : κ.OnCut v := by
        rcases hvcut with hvcut | hvcut
        · rw [hvcut]
          exact ⟨z, rfl⟩
        · rw [hvcut]
          exact ⟨z + 1, rfl⟩
      rw [hxv]
      rcases hvsource with rfl | rfl
      · exact hcontact n hnlo hnhi.le hvon
      · exact hcontact (n + 1) (by omega) (by omega) hvon

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k m₀ u m s : ℕ} {a : ℤ} {f : ℤ → Point}

private theorem specialContact_exitHalf_mem
    (h : IsShield S P i j k) {p : Point} (hp : ExitHalfPoint P k p) :
    physicalPoint p ∈ physicalExitHalf P k := by
  have hhalf :
      finitePhysicalArc (embPt P) (4 * k) (4 * k + 2) =
        physicalExitHalf P k := by
    simpa only [Nat.add_zero, segPt_zero, segPt_two,
      physicalPoint_scale4Position, physicalExitHalf, glueMid] using
      physicalBondArc_eq_segment P k 0 2 h.lt_len (by decide) (by decide)
  rw [← hhalf]
  obtain ⟨t, htlo, hthi, htp⟩ := hp
  exact Or.inl ⟨t, htlo, hthi, congrArg physicalPoint htp.symm⟩

/-- SC-H4' for every real contact with c. -/
theorem specialState_real_cut_half
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    physicalTransArc P i j u m 1 ∩ physicalCarrier h.cut ⊆
      physicalExitHalf P k := by
  have hmk := hsp.m_le_k
  have hk := h.lt_len
  rw [physicalTransArc_eq_finite P i j u m 1 hsp.um (by omega)]
  refine specialContact_finiteArc_convex
    (fun n => embPt P n + shiftPt P i j 1) (4 * u) (4 * m)
    h.cut (physicalExitHalf P k) ?_ ?_ ?_
  · intro n hnlo hnhi
    apply unitStep_add
    exact embPt_step P (by omega)
  · exact convex_segment (𝕜 := ℝ) _ _
  · intro n hnlo hnhi hon
    apply specialContact_exitHalf_mem h
    exact hsp.cut_half _ ⟨n, hnlo, hnhi, rfl⟩ hon

/-- SC-H4' for every real contact with g_n. -/
theorem specialState_real_bdry_half
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    physicalTransArc P i j u m 1 ∩ stateGCarrier h hsp.toPartialState ⊆
      physicalExitHalf P k := by
  have hmk := hsp.m_le_k
  have hk := h.lt_len
  change
    physicalTransArc P i j u m 1 ∩
      physicalCarrier (h.stateCut hsp.toPartialState) ⊆ physicalExitHalf P k
  rw [physicalTransArc_eq_finite P i j u m 1 hsp.um (by omega)]
  refine specialContact_finiteArc_convex
    (fun n => embPt P n + shiftPt P i j 1) (4 * u) (4 * m)
    (h.stateCut hsp.toPartialState) (physicalExitHalf P k) ?_ ?_ ?_
  · intro n hnlo hnhi
    apply unitStep_add
    exact embPt_step P (by omega)
  · exact convex_segment (𝕜 := ℝ) _ _
  · intro n hnlo hnhi hon
    apply specialContact_exitHalf_mem h
    exact hsp.bdry_half _ ⟨n, hnlo, hnhi, rfl⟩
      ((h.stateCut_onCut_iff hsp.toPartialState _).mp hon)

theorem specialState_real_contact_halves
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    (physicalTransArc P i j u m 1 ∩ physicalCarrier h.cut ⊆
      physicalExitHalf P k) ∧
    (physicalTransArc P i j u m 1 ∩ stateGCarrier h hsp.toPartialState ⊆
      physicalExitHalf P k) :=
  ⟨specialState_real_cut_half h hsp, specialState_real_bdry_half h hsp⟩

end RealAuxCurves


/-! ## The special-case auxiliary rho, with S24's corrected final ray -/

namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k m₀ u m s : ℕ} {a : ℤ} {f : ℤ → Point}

noncomputable def specialRhoCurve
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    ℝ → RealPlane.Plane :=
  physicalCurve (h.rhoCut hsp)

noncomputable def specialRhoCarrier
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    Set RealPlane.Plane :=
  physicalCarrier (h.rhoCut hsp)

noncomputable def specialRhoRegion
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    Set RealPlane.Plane :=
  physicalClosedRight (h.rhoCut hsp)

noncomputable def specialRhoShiftedCarrier
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    Set RealPlane.Plane :=
  physicalCarrier ((h.rhoCut hsp).translate (wPos P i j))

noncomputable def specialRhoShiftedRegion
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    Set RealPlane.Plane :=
  physicalClosedRight ((h.rhoCut hsp).translate (wPos P i j))

theorem specialRho_curve_range
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    Set.range (specialRhoCurve h hsp) = specialRhoCarrier h hsp :=
  physicalCurve_range (h.rhoCut hsp)

theorem specialRho_curve_continuous
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    Continuous (specialRhoCurve h hsp) :=
  physicalCurve_continuous (h.rhoCut hsp)

theorem specialRho_curve_injective
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    Function.Injective (specialRhoCurve h hsp) :=
  physicalCurve_injective (h.rhoCut hsp)

theorem specialRho_point_mem_carrier_iff
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) (p : Point) :
    physicalPoint p ∈ specialRhoCarrier h hsp ↔ (h.rhoCut hsp).OnCut p :=
  physicalPoint_mem_carrier_iff (h.rhoCut hsp) p

theorem specialRho_point_mem_region_iff
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) (p : Point) :
    physicalPoint p ∈ specialRhoRegion h hsp ↔ (h.rhoCut hsp).ClosedRight p :=
  physicalPoint_mem_closedRight_iff (h.rhoCut hsp) p

theorem specialRho_core_split
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    finitePhysicalArc (rhoFn P m a f) 0 (rhoLen u m a) =
      finitePhysicalArc (fun n => f (a + n)) 0 (-a).toNat ∪
        finitePhysicalArc (embPt P) (4 * u + 2) (4 * m) := by
  have hum := hsp.u_lt_m
  rw [finitePhysicalArc_split (rhoFn P m a f)
    0 (-a).toNat (rhoLen u m a) (Nat.zero_le _)
      (by unfold rhoLen; omega)]
  congr 1
  · apply finitePhysicalArc_congr
    intro n hnzero hn
    exact rhoFn_R1 hn
  · change
      finitePhysicalArc (rhoFn P m a f) (-a).toNat
        ((-a).toNat + (4 * m - (4 * u + 2))) =
      finitePhysicalArc (embPt P) (4 * u + 2) (4 * m)
    rw [← finitePhysicalArc_reindex (rhoFn P m a f) (-a).toNat
      (4 * m - (4 * u + 2))]
    calc
      finitePhysicalArc
          (fun n => rhoFn P m a f ((-a).toNat + n))
          0 (4 * m - (4 * u + 2)) =
          finitePhysicalArc (fun n => embPt P (4 * m - n))
            0 (4 * m - (4 * u + 2)) := by
              apply finitePhysicalArc_congr
              intro n hnzero hn
              rw [hsp.rhoFn_R2 (by omega)]
              congr 1
              omega
      _ = finitePhysicalArc (embPt P) (4 * u + 2) (4 * m) :=
        finitePhysicalArc_reverse (embPt P) (4 * u + 2) (4 * m) (by omega)

theorem specialRho_carrier_core
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    specialRhoCarrier h hsp =
      (stateFCarrier f ∪ finitePhysicalArc (embPt P) (4 * u + 2) (4 * m)) ∪
        RealPlane.RealVerticalRay
          (physicalPoint (shieldRayPt P i j k 0)) .positive := by
  have hstart : (h.rhoCut hsp).core.pt 0 = f a := by
    rw [h.rhoCut_pt hsp (Nat.zero_le _), rhoFn_R1 (Nat.zero_le _)]
    simp
  have hend :
      (h.rhoCut hsp).core.pt (h.rhoCut hsp).m =
        shieldRayPt P i j k 0 := by
    rw [h.rhoCut_m, h.rhoCut_pt hsp le_rfl, hsp.rho_end]
  have hcore :
      finitePhysicalArc (h.rhoCut hsp).core.pt 0 (h.rhoCut hsp).m =
        finitePhysicalArc (rhoFn P m a f) 0 (rhoLen u m a) := by
    rw [h.rhoCut_m hsp]
    apply finitePhysicalArc_congr
    intro n hnzero hn
    exact h.rhoCut_pt hsp hn
  change physicalCarrier (h.rhoCut hsp) = _
  rw [physicalCarrier_eq_ray_finiteArc_ray, hstart, hend, hcore,
    specialRho_core_split h hsp,
    stateFCarrier_eq_tail_core h hsp.toPartialState]
  change
    (RealPlane.RealVerticalRay (physicalPoint (f a)) .negative ∪
      (finitePhysicalArc (fun n => f (a + n)) 0 (-a).toNat ∪
        finitePhysicalArc (embPt P) (4 * u + 2) (4 * m))) ∪
      RealPlane.RealVerticalRay
        (physicalPoint (shieldRayPt P i j k 0)) .positive =
    ((RealPlane.RealVerticalRay (physicalPoint (f a)) .negative ∪
      finitePhysicalArc (fun n => f (a + n)) 0 (-a).toNat) ∪
        finitePhysicalArc (embPt P) (4 * u + 2) (4 * m)) ∪
      RealPlane.RealVerticalRay
        (physicalPoint (shieldRayPt P i j k 0)) .positive
  simp only [Set.union_assoc]

theorem specialRho_source_arc
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    finitePhysicalArc (embPt P) (4 * u + 2) (4 * m) =
      physicalPathArc P (u + 1) m ∪
        segment ℝ (RealPlane.toReal (pathPos P (u + 1)))
          (physicalPoint (shieldRayPt P i j k 0)) := by
  have hum := hsp.u_lt_m
  have hmk := hsp.m_le_k
  have hk := h.lt_len
  have huk : u + 1 < P.nodes.length := by omega
  have hhalf :
      finitePhysicalArc (embPt P) (4 * u + 2) (4 * (u + 1)) =
        segment ℝ (physicalPoint (embPt P (4 * u + 2)))
          (RealPlane.toReal (pathPos P (u + 1))) := by
    have he := physicalBondArc_eq_segment P u 2 4 huk (by decide) (by decide)
    have hfour : 4 * u + 4 = 4 * (u + 1) := by omega
    have htwo :
        segPt (pathPos P u) (pathPos P (u + 1)) 2 =
          embPt P (4 * u + 2) :=
      (embPt_bond P huk (by decide)).symm
    simpa only [hfour, htwo, segPt_four, physicalPoint_scale4Position] using he
  rw [finitePhysicalArc_split (embPt P) (4 * u + 2) (4 * (u + 1))
    (4 * m) (by omega) (by omega),
    ← physicalPathArc_eq_finite P (u + 1) m (by omega) (by omega),
    hhalf, hsp.base_eq, segment_symm, Set.union_comm]

private theorem specialRho_shiftVector :
    physicalPoint (shiftPt P i j 1) =
      RealPlane.toReal (pathPos P j) - RealPlane.toReal (pathPos P i) := by
  apply Prod.ext <;>
    simp [physicalPoint, realUnscaleFour, realPoint,
      RealPlane.pointToReal, RealPlane.toReal, shiftPt] <;> ring

/-- S24: the north ray is based at l^k(0) - w. -/
theorem specialRho_base
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    physicalPoint (shieldRayPt P i j k 0) =
      physicalPoint (glueMid P k) -
        (RealPlane.toReal (pathPos P j) - RealPlane.toReal (pathPos P i)) := by
  have e := hsp.bond (l := 2) (by decide)
  rw [embPt_glueMid P h.lt_len, hsp.base_eq] at e
  have he := congrArg physicalPoint e
  rw [aux_point_add, specialRho_shiftVector] at he
  exact (eq_sub_iff_add_eq).mpr he

/-- The special-case rho of mrw. 1948, with S24's correction.
The source arc is traversed backwards by rhoFn. -/
theorem specialRho_carrier_fourPieces
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    specialRhoCarrier h hsp =
      ((stateFCarrier f ∪ physicalPathArc P (u + 1) m) ∪
        segment ℝ (RealPlane.toReal (pathPos P (u + 1)))
          (physicalPoint (glueMid P k) -
            (RealPlane.toReal (pathPos P j) - RealPlane.toReal (pathPos P i)))) ∪
        RealPlane.RealVerticalRay
          (physicalPoint (glueMid P k) -
            (RealPlane.toReal (pathPos P j) - RealPlane.toReal (pathPos P i)))
          .positive := by
  rw [specialRho_carrier_core h hsp, specialRho_source_arc h hsp,
    specialRho_base h hsp]
  simp only [Set.union_assoc]

private theorem special_segment_strictRight
    (κ : TwoEndedCut) {p q : Point} (hpq : UnitStep p q)
    (hp : κ.StrictRight p) (hq : κ.StrictRight q) :
    segment ℝ (physicalPoint p) (physicalPoint q) ⊆ physicalStrictRight κ := by
  intro x hx
  have hs := aux_scaled_segment.mp hx
  rw [segment_eq_image_lineMap] at hs
  obtain ⟨t, ht, htx⟩ := hs
  change realScaleFour x ∈ RealStrictRight κ
  rw [← htx]
  by_cases hzero : t = 0
  · subst t
    rw [AffineMap.lineMap_apply_zero]
    exact (strictRight_realPoint_iff κ).mp hp
  · by_cases hone : t = 1
    · subst t
      rw [AffineMap.lineMap_apply_one]
      exact (strictRight_realPoint_iff κ).mp hq
    · obtain ⟨e, he⟩ := UnitEdge.exists_traverses hpq
      have hnc : ¬κ.isCutEdge e := by
        intro hc
        exact hp.1 (κ.onCut_of_cutEdge he hc).1
      have hright : κ.RightEdge e := rightEdge_of_strictRight κ he hq
      have hcell : κ.RightCell e.flankHi := (hright.resolve_left hnc).2
      have htpos : 0 < t := by
        by_contra h
        exact hzero (le_antisymm (le_of_not_gt h) ht.1)
      have htlt : t < 1 := by
        by_contra h
        exact hone (le_antisymm ht.2 (le_of_not_gt h))
      exact RealPlane.appendixB_noncut_traversedEdge_strictRight
        κ e he hnc hcell t htpos htlt

theorem specialRho_shift_strictRight
    (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    specialRhoShiftedCarrier h hsp ⊆ physicalStrictRight (h.rhoCut hsp) := by
  intro x hx
  obtain ⟨z, hz⟩ :=
    (aux_cut_segments ((h.rhoCut hsp).translate (wPos P i j)) x).mp hx
  have hp :
      (h.rhoCut hsp).StrictRight
        (((h.rhoCut hsp).translate (wPos P i j)).cutPt z) := by
    rw [TwoEndedCut.cutPt_translate, tau_wPos]
    exact hsp.shift_strictRight hm z
  have hq :
      (h.rhoCut hsp).StrictRight
        (((h.rhoCut hsp).translate (wPos P i j)).cutPt (z + 1)) := by
    rw [TwoEndedCut.cutPt_translate, tau_wPos]
    exact hsp.shift_strictRight hm (z + 1)
  exact special_segment_strictRight (h.rhoCut hsp)
    (((h.rhoCut hsp).translate (wPos P i j)).cutPt_unitStep z) hp hq hz

theorem specialRho_off_shift
    (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    Disjoint (specialRhoCarrier h hsp) (specialRhoShiftedCarrier h hsp) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨hoff, hpar⟩ := specialRho_shift_strictRight h hm hsp hy
  exact hoff hx

private theorem specialRho_shift_edge_certificate
    (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    (h.rhoCut hsp).CurveInClosedRight
      ((h.rhoCut hsp).translate (wPos P i j)) := by
  have hcut : ∀ z : ℤ,
      ((h.rhoCut hsp).translate (wPos P i j)).cutPt z =
        (h.rhoCut hsp).cutPt z + shiftPt P i j 1 := by
    intro z
    rw [TwoEndedCut.cutPt_translate, tau_wPos]
  rintro e ⟨z, he⟩
  rw [hcut, hcut] at he
  exact rightEdge_of_strictRight (h.rhoCut hsp) he
    (hsp.shift_strictRight hm (z + 1))

/-- Full real-region form of the existing special-case nesting argument. -/
theorem specialRho_nesting
    (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    specialRhoShiftedRegion h hsp ⊆ specialRhoRegion h hsp :=
  physicalClosedRight_subset_of_upward
    (h.rhoCut hsp) ((h.rhoCut hsp).translate (wPos P i j))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (specialRho_shift_edge_certificate h hm hsp)

theorem specialRho_shift_in_workspace
    (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    specialRhoShiftedCarrier h hsp ⊆ physicalClosedRight h.cut :=
  physicalCarrier_subset_closedRight h.cut
    ((h.rhoCut hsp).translate (wPos P i j)) (hsp.shift_in_C hm)

theorem specialRho_shiftedRegion_in_workspace
    (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    specialRhoShiftedRegion h hsp ⊆ physicalClosedRight h.cut :=
  physicalClosedRight_subset_of_upward h.cut
    ((h.rhoCut hsp).translate (wPos P i j))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (hsp.shift_in_C hm)

theorem specialRho_shiftedRegion_excludes_tiles
    (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f)
    {b : ℕ} (hblo : i + 1 ≤ b) (hbhi : b ≤ k) :
    RealPlane.toReal (pathPos P b) ∉ specialRhoShiftedRegion h hsp := by
  intro hx
  have hpoint :
      physicalPoint (scale4Position (pathPos P b)) ∈
        physicalClosedRight ((h.rhoCut hsp).translate (wPos P i j)) := by
    simpa only [physicalPoint_scale4Position, specialRhoShiftedRegion] using hx
  have hlattice :=
    (physicalPoint_mem_closedRight_iff
      ((h.rhoCut hsp).translate (wPos P i j))
      (scale4Position (pathPos P b))).mp hpoint
  have htr := (h.rhoCut hsp).g1_15_translate (wPos P i j)
  rw [tau_wPos] at htr
  have ht := htr.2.2.2.2.2.2.2.2.2
    (scale4Position (pathPos P b) - shiftPt P i j 1)
  rw [sub_add_cancel] at ht
  exact (hsp.R1_facts hm).2 b hblo hbhi (ht.mp hlattice)

theorem specialRho_tiles_right
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    {b : ℕ} (hblo : u + 1 ≤ b) (hbhi : b ≤ k) :
    RealPlane.toReal (pathPos P b) ∈ specialRhoRegion h hsp := by
  have hp :=
    (physicalPoint_mem_closedRight_iff (h.rhoCut hsp)
      (scale4Position (pathPos P b))).mpr (hsp.tiles_right hblo hbhi)
  simpa only [physicalPoint_scale4Position, specialRhoRegion] using hp

theorem specialRhoRegion_eq_rightShore
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    specialRhoRegion h hsp =
      RealPlane.CurveClosedSideFrom (specialRhoCurve h hsp)
        (realUnscaleFour (eastAnchor (h.rhoCut hsp))) :=
  physicalClosedRight_eq_curveClosedSideFrom (h.rhoCut hsp) rfl rfl

end RealAuxCurves


namespace RealAuxCurves

open Set Geometry Geometry.Planar ATAM ATAM.Paths

/-- Translating the discrete cut translates its entire physical carrier. -/
theorem physicalCarrier_translate (κ : TwoEndedCut) (v : Position 2) :
    physicalCarrier (κ.translate v) =
      (fun x : RealPlane.Plane => x + physicalPoint (MicroPath.tau v)) ''
        physicalCarrier κ := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (aux_cut_segments (κ.translate v) x).mp hx
    rw [TwoEndedCut.cutPt_translate, TwoEndedCut.cutPt_translate,
      aux_translated_segment] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, (aux_cut_segments κ y).mpr ⟨z, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := (aux_cut_segments κ y).mp hy
    apply (aux_cut_segments (κ.translate v) _).mpr
    refine ⟨z, ?_⟩
    rw [TwoEndedCut.cutPt_translate, TwoEndedCut.cutPt_translate,
      aux_translated_segment]
    exact ⟨y, hz, rfl⟩

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
  {i j k m₀ u m s : ℕ} {a : ℤ} {f : ℤ → Point}

/-- Identification with the already-exported real workspace, in paper coordinates. -/
theorem physical_workspace_eq (h : IsShield S P i j k) :
    physicalClosedRight h.cut = realScaleFour ⁻¹' h.realWorkspace := rfl

theorem specialRhoShiftedCarrier_eq_image
    (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    specialRhoShiftedCarrier h hsp =
      (fun x : RealPlane.Plane =>
        x + (RealPlane.toReal (pathPos P j) - RealPlane.toReal (pathPos P i))) ''
          specialRhoCarrier h hsp := by
  unfold specialRhoShiftedCarrier specialRhoCarrier
  rw [physicalCarrier_translate, tau_wPos, physical_shiftPt]
  simp only [Int.cast_one, one_smul]

end RealAuxCurves

namespace Route

open RealAuxCurves
open Geometry.RealPlane
open Geometry.Planar.TwoEndedCut.RealBridge
open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}

/-- The actual printed finite curve of a nonempty lattice path. -/
noncomputable def rcMiddle (W : LatticePath 2) : ℝ → Plane :=
  Printed.E (W.vertexAt 0) W.vertices.tail

private theorem rc_indexed_tail (W : LatticePath 2) :
    (List.range (W.vertices.length - 1)).map (fun n => W.vertexAt (n + 1)) =
      W.vertices.tail := by
  apply List.ext_getElem
  · simp
  · intro n hn hn'
    have hnlen : n + 1 < W.vertices.length := by
      simp only [List.length_map, List.length_range] at hn
      have hpos := List.length_pos_iff.mpr W.ne_nil
      omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_tail]
    exact LatticePath.vertexAt_eq W hnlen

theorem rcMiddle_image (W : LatticePath 2) :
    realScaleFour '' (rcMiddle W '' Set.Icc (0 : ℝ) 1) =
      {realPoint (scale4Position (W.vertexAt 0))} ∪
        ⋃ g : Fin (W.vertices.length - 1),
          segment ℝ (realPoint (scale4Position (W.vertexAt g.val)))
            (realPoint (scale4Position (W.vertexAt (g.val + 1)))) := by
  unfold rcMiddle
  rw [← rc_indexed_tail W]
  exact scaled_printedE_indexed_image W.vertexAt (W.vertices.length - 1)

theorem rcMiddle_selected (h : IsShield S P i j k) :
    rcMiddle (rW h) = h.paperRouteEmbedding := by
  unfold rcMiddle IsShield.paperRouteEmbedding
  rw [(qStar_contact h).head, rW_vertices]

section ContactCurve

variable {h : IsShield S P i j k} {W : LatticePath 2}
variable (hW : ContactWalk h W)

private theorem rcCore_entry {u : ℕ} (hu : u ≤ 2) :
    (rcCut hW).core.pt u =
      segPt (pathPos P i) (pathPos P (i + 1)) (2 + u) := by
  rw [rcCut_pt hW (by unfold rcM; omega), rcF_A hW hu, rc_Ppt_entry hW hu]

private theorem rcCore_bond {g σ : ℕ}
    (hg : g + 1 < W.vertices.length) (hσ : σ ≤ 4) :
    (rcCut hW).core.pt (2 + 4 * g + σ) =
      segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ := by
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  rw [← TwoEndedCut.cutPt_nat (κ := rcCut hW) (x := 2 + 4 * g + σ)
    (by rw [rcCut_m]; omega)]
  exact rcCut_bond hW hg hσ

private theorem rcCore_terminal {u : ℕ} (hu : u ≤ 2) :
    (rcCut hW).core.pt (rcM W + u) =
      segPt (lastV W) (tstar P k W) u := by
  rw [rcCut_pt hW (by omega), rcF_T hW (by omega),
    show rcM W + u - rcM W = u by omega]

private theorem rcCore_start :
    (rcCut hW).core.pt 0 = glueMid P i := by
  rw [rcCore_entry hW (Nat.zero_le _), Nat.add_zero, segPt_two]
  rfl

private theorem rcCore_end :
    (rcCut hW).core.pt (rcCut hW).m = ((glueMid P k).1, 4 * lastV W 1) := by
  rw [rcCut_m, rcCore_terminal hW (u := 2) (by decide), segPt_tstar_two hW]

private theorem rc_subsegment_subset
    (κ : TwoEndedCut) (A B : Position 2) (u v base : ℕ)
    (huv : u < v) (hbound : base + (v - u) ≤ κ.m)
    (hpoint : ∀ s, u ≤ s → s ≤ v →
      κ.core.pt (base + (s - u)) = segPt A B s) :
    segment ℝ (realPoint (segPt A B u)) (realPoint (segPt A B v)) ⊆
      coreCarrier κ := by
  intro x hx
  obtain ⟨s, hus, hsv, hxs⟩ := microSubsegment_cover A B u v huv hx
  have hindex : base + (s - u) < κ.m := by omega
  change x ∈ ⋃ a : Fin κ.m,
    segment ℝ (pointToReal (κ.core.pt a.val))
      (pointToReal (κ.core.pt (a.val + 1)))
  refine Set.mem_iUnion.mpr ⟨⟨base + (s - u), hindex⟩, ?_⟩
  rw [hpoint s hus hsv.le,
    show base + (s - u) + 1 = base + (s + 1 - u) by omega,
    hpoint (s + 1) (by omega) (by omega)]
  exact hxs

/-- The route cut's finite core is exactly its two half connectors and Printed.E[W]. -/
theorem rcCore_threePieces :
    coreCarrier (rcCut hW) =
      segment ℝ (realPoint (glueMid P i))
        (realPoint (scale4Position (pathPos P (i + 1)))) ∪
      (realScaleFour '' (rcMiddle W '' Set.Icc (0 : ℝ) 1) ∪
        segment ℝ (realPoint (scale4Position (lastV W)))
          (realPoint ((glueMid P k).1, 4 * lastV W 1))) := by
  have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
  have hN := rc_len_pos hW
  have hentry :
      segment ℝ (realPoint (glueMid P i))
        (realPoint (scale4Position (pathPos P (i + 1)))) ⊆
          coreCarrier (rcCut hW) := by
    have hh := rc_subsegment_subset (rcCut hW)
      (pathPos P i) (pathPos P (i + 1)) 2 4 0 (by decide)
      (by rw [rcCut_m]; omega)
      (by
        intro s hs hs'
        simp only [Nat.zero_add]
        rw [rcCore_entry hW (by omega), show 2 + (s - 2) = s by omega])
    simpa only [segPt_two, segPt_four, glueMid] using hh
  have hterminal :
      segment ℝ (realPoint (scale4Position (lastV W)))
        (realPoint ((glueMid P k).1, 4 * lastV W 1)) ⊆
          coreCarrier (rcCut hW) := by
    have hh := rc_subsegment_subset (rcCut hW) (lastV W) (tstar P k W) 0 2 (rcM W)
      (by decide) (by rw [rcCut_m])
      (by
        intro s hs hs'
        simpa only [Nat.sub_zero] using rcCore_terminal hW hs')
    simpa only [segPt_zero, segPt_tstar_two hW] using hh
  ext x
  constructor
  · intro hx
    change x ∈ ⋃ a : Fin (rcCut hW).m,
      segment ℝ (pointToReal ((rcCut hW).core.pt a.val))
        (pointToReal ((rcCut hW).core.pt (a.val + 1))) at hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    have hat : a.val < rcM W + 2 := by simpa only [rcCut_m] using a.isLt
    by_cases he : a.val < 2
    · left
      rw [rcCore_entry hW (u := a.val) (by omega),
        rcCore_entry hW (u := a.val + 1) (by omega),
        show 2 + (a.val + 1) = (2 + a.val) + 1 by omega] at ha
      have hh := microSubsegment_subset (pathPos P i) (pathPos P (i + 1))
        (u := 2) (v := 4) (s := 2 + a.val) (by decide) (by omega) (by omega) ha
      simpa only [segPt_two, segPt_four, glueMid, realPoint] using hh
    · by_cases hm : a.val < rcM W
      · right
        left
        let g := (a.val - 2) / 4
        let s := (a.val - 2) % 4
        have hs : s < 4 := by dsimp [s]; omega
        have hg : g + 1 < W.vertices.length := by dsimp [g]; omega
        have heq : a.val = 2 + 4 * g + s := by dsimp [g, s]; omega
        have heqNext : a.val + 1 = 2 + 4 * g + (s + 1) := by omega
        have hcur : (rcCut hW).core.pt a.val =
            segPt (W.vertexAt g) (W.vertexAt (g + 1)) s := by
          rw [heq]
          exact rcCore_bond hW hg hs.le
        have hnext : (rcCut hW).core.pt (a.val + 1) =
            segPt (W.vertexAt g) (W.vertexAt (g + 1)) (s + 1) := by
          rw [heqNext]
          exact rcCore_bond hW hg (by omega)
        rw [hcur, hnext] at ha
        rw [rcMiddle_image]
        right
        refine Set.mem_iUnion.mpr ⟨⟨g, by omega⟩, ?_⟩
        have hh := microSubsegment_subset (W.vertexAt g) (W.vertexAt (g + 1))
          (u := 0) (v := 4) (s := s) (by decide) (Nat.zero_le _) (by omega) ha
        simpa only [segPt_zero, segPt_four, realPoint] using hh
      · right
        right
        let s := a.val - rcM W
        have heq : a.val = rcM W + s := by dsimp [s]; omega
        have heqNext : a.val + 1 = rcM W + (s + 1) := by omega
        have hcur : (rcCut hW).core.pt a.val =
            segPt (lastV W) (tstar P k W) s := by
          rw [heq]
          exact rcCore_terminal hW (by omega)
        have hnext : (rcCut hW).core.pt (a.val + 1) =
            segPt (lastV W) (tstar P k W) (s + 1) := by
          rw [heqNext]
          exact rcCore_terminal hW (by omega)
        rw [hcur, hnext] at ha
        have hh := microSubsegment_subset (lastV W) (tstar P k W)
          (u := 0) (v := 2) (s := s) (by decide) (Nat.zero_le _) (by omega) ha
        simpa only [segPt_zero, segPt_tstar_two hW, realPoint] using hh
  · rintro (hx | hx | hx)
    · exact hentry hx
    · rw [rcMiddle_image] at hx
      rcases hx with hx | hx
      · have heq : x = realPoint (scale4Position (W.vertexAt 0)) :=
          Set.mem_singleton_iff.mp hx
        rw [heq, hW.head]
        exact hentry (right_mem_segment ℝ _ _)
      · obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hx
        have hgg : g.val + 1 < W.vertices.length := by have := g.isLt; omega
        have hh := rc_subsegment_subset (rcCut hW) (W.vertexAt g.val)
          (W.vertexAt (g.val + 1)) 0 4 (2 + 4 * g.val) (by decide)
          (by rw [rcCut_m]; have := g.isLt; omega)
          (by
            intro s hs hs'
            simpa only [Nat.sub_zero] using rcCore_bond hW hgg hs')
        exact hh (by simpa only [segPt_zero, segPt_four] using hg)
    · exact hterminal hx

/-- The five physical pieces of the route cut, including its shifted-height north ray. -/
theorem rcCut_physical_fivePieces :
    physicalCarrier (rcCut hW) =
      (RealVerticalRay (physicalPoint (glueMid P i)) .negative ∪
        (segment ℝ (physicalPoint (glueMid P i))
          (toReal (pathPos P (i + 1))) ∪
          ((rcMiddle W '' Set.Icc (0 : ℝ) 1) ∪
            segment ℝ (toReal (lastV W))
              (physicalPoint ((glueMid P k).1, 4 * lastV W 1))))) ∪
        RealVerticalRay
          (physicalPoint ((glueMid P k).1, 4 * lastV W 1)) .positive := by
  unfold physicalCarrier
  rw [realCarrier_eq_geometricCarrier]
  change realScaleFour ⁻¹'
    ((closedVerticalRay ((rcCut hW).core.pt 0) .negative ∪
      coreCarrier (rcCut hW)) ∪
        closedVerticalRay ((rcCut hW).core.pt (rcCut hW).m) .positive) = _
  rw [rcCore_start hW, rcCore_end hW, rcCore_threePieces hW]
  simp only [Set.preimage_union, realScaleFour_preimage_ray,
    realScaleFour_preimage_segment, realScaleFour_preimage_image,
    ← realScaleFour_toReal, realUnscaleFour_scale, physicalPoint]

/-- The real route carrier lies in the original real workspace. -/
theorem rcCut_physicalCarrier_subset :
    physicalCarrier (rcCut hW) ⊆ physicalClosedRight h.cut :=
  physicalCarrier_subset_closedRight h.cut (rcCut hW) (rcCut_inClosedRight hW)

/-- The complete real right region, including its boundary, is nested in the workspace. -/
theorem rcCut_physicalRegion_subset :
    physicalClosedRight (rcCut hW) ⊆ physicalClosedRight h.cut :=
  physicalClosedRight_subset_of_upward h.cut (rcCut hW)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (rcCut_inClosedRight hW)

/-- The discrete strict-side and contact invariants in physical coordinates. -/
theorem rcCut_physicalPoint_nest :
    (∀ p, physicalPoint p ∈ physicalStrictLeft h.cut →
      physicalPoint p ∈ physicalStrictLeft (rcCut hW)) ∧
    (∀ p, physicalPoint p ∈ physicalStrictRight (rcCut hW) →
      physicalPoint p ∈ physicalStrictRight h.cut) ∧
    (∀ p, physicalPoint p ∈ physicalCarrier h.cut →
      physicalPoint p ∉ physicalCarrier (rcCut hW) →
      physicalPoint p ∈ physicalStrictLeft (rcCut hW)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact (physicalPoint_mem_strictLeft_iff (rcCut hW) p).mpr
      ((rcCut_nest hW).2.1 p ((physicalPoint_mem_strictLeft_iff h.cut p).mp hp))
  · intro p hp
    exact (physicalPoint_mem_strictRight_iff h.cut p).mpr
      ((rcCut_nest hW).2.2.2.1 p
        ((physicalPoint_mem_strictRight_iff (rcCut hW) p).mp hp))
  · intro p hp hnot
    exact (physicalPoint_mem_strictLeft_iff (rcCut hW) p).mpr
      ((rcCut_nest hW).2.2.2.2 p
        ((physicalPoint_mem_carrier_iff h.cut p).mp hp)
        (fun hon => hnot ((physicalPoint_mem_carrier_iff (rcCut hW) p).mpr hon)))

/-- Every route-cut micro edge carries the original workspace's right-edge certificate. -/
theorem rcCut_physicalEdge_subset (E : UnitEdge) (hE : (rcCut hW).isCutEdge E) :
    segment ℝ (physicalPoint E.base) (physicalPoint E.tip) ⊆
      physicalClosedRight h.cut :=
  physical_rightEdge_segment h.cut E ((rcCut_inClosedRight hW) E hE)

/-- The insertion-edge invariant transferred to its full physical segment. -/
theorem rcCut_inserted_physicalSegment {E : UnitEdge} {p q : Point}
    (hE : E.Traverses p q)
    (hq : physicalPoint q ∈ physicalStrictRight (rcCut hW)) :
    segment ℝ (physicalPoint E.base) (physicalPoint E.tip) ⊆
      physicalClosedRight h.cut :=
  physical_rightEdge_segment h.cut E
    (rightEdge_of_rcStrictRight hW hE
      ((physicalPoint_mem_strictRight_iff (rcCut hW) q).mp hq))

end ContactCurve

/-- The selected route's dedicated physical five-piece identity (mrw. 1349–1355). -/
theorem rho_physical_fivePieces (h : IsShield S P i j k) :
    physicalCarrier (rho h) =
      (RealVerticalRay (physicalPoint (glueMid P i)) .negative ∪
        (segment ℝ (physicalPoint (glueMid P i))
          (toReal (pathPos P (i + 1))) ∪
          ((h.paperRouteEmbedding '' Set.Icc (0 : ℝ) 1) ∪
            segment ℝ (toReal (lastV (rW h)))
              (physicalPoint ((glueMid P k).1, 4 * lastV (rW h) 1))))) ∪
        RealVerticalRay
          (physicalPoint ((glueMid P k).1, 4 * lastV (rW h) 1)) .positive := by
  have hh := rcCut_physical_fivePieces (qStar_contact h)
  rw [← rcMiddle_selected h]
  exact hh

noncomputable def physicalRho (h : IsShield S P i j k) : ℝ → Plane :=
  physicalCurve (rho h)

noncomputable def physicalRhoRegion (h : IsShield S P i j k) : Set Plane :=
  physicalClosedRight (rho h)

theorem physicalRho_range (h : IsShield S P i j k) :
    Set.range (physicalRho h) = physicalCarrier (rho h) :=
  physicalCurve_range (rho h)

theorem physicalRho_continuous (h : IsShield S P i j k) :
    Continuous (physicalRho h) :=
  physicalCurve_continuous (rho h)

theorem physicalRho_injective (h : IsShield S P i j k) :
    Function.Injective (physicalRho h) :=
  physicalCurve_injective (rho h)

theorem physicalRhoRegion_lattice_iff (h : IsShield S P i j k) (p : Point) :
    physicalPoint p ∈ physicalRhoRegion h ↔ (rho h).ClosedRight p :=
  physicalPoint_mem_closedRight_iff (rho h) p

theorem physicalRhoRegion_subset (h : IsShield S P i j k) :
    physicalRhoRegion h ⊆ physicalClosedRight h.cut :=
  rcCut_physicalRegion_subset (qStar_contact h)

theorem physicalRhoCarrier_subset (h : IsShield S P i j k) :
    physicalCarrier (rho h) ⊆ physicalClosedRight h.cut :=
  rcCut_physicalCarrier_subset (qStar_contact h)

theorem physicalRhoRegion_eq_curveClosedSideFrom (h : IsShield S P i j k) :
    physicalRhoRegion h =
      CurveClosedSideFrom (physicalRho h)
        (realUnscaleFour (eastAnchor (rho h))) :=
  physicalClosedRight_eq_curveClosedSideFrom (rho h) rfl rfl

end Route


/-! ## Section 2.5.4: the two-south-tail curve e -/

open RealAuxCurves
open Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

/-- Two distinct south-visible glues of a simple position path. -/
structure TwoSouthVisibility where
  path : LatticePath 2
  first : ℕ
  last : ℕ
  ordered : first < last
  bounded : last + 1 < path.vertices.length
  start_visible :
    VisibleFrom (pathObstacles path) south
      (path.vertexAt first) (path.vertexAt (first + 1))
  end_visible :
    VisibleFrom (pathObstacles path) south
      (path.vertexAt last) (path.vertexAt (last + 1))

namespace TwoSouthVisibility

variable (d : TwoSouthVisibility)

/-- The existing discrete cut used by the visibility escape argument. -/
def cut : TwoEndedCut :=
  glueCut d.path d.ordered.le d.bounded .negative .negative
    d.start_visible d.end_visible (fun h => absurd h d.ordered.ne)

/-- The third of the five curves, with Printed.E's actual clock. -/
noncomputable def middle : ℝ → RealPlane.Plane :=
  RealPlane.Printed.E (d.path.vertexAt (d.first + 1))
    ((List.range (d.last - (d.first + 1))).map
      (fun n => d.path.vertexAt (d.first + 1 + (n + 1))))

noncomputable def curve : ℝ → RealPlane.Plane :=
  physicalCurve d.cut

noncomputable def carrier : Set RealPlane.Plane :=
  physicalCarrier d.cut

theorem curve_range : Set.range d.curve = d.carrier :=
  physicalCurve_range d.cut

theorem curve_continuous : Continuous d.curve :=
  physicalCurve_continuous d.cut

theorem curve_injective : Function.Injective d.curve :=
  physicalCurve_injective d.cut

theorem carrier_isClosed : IsClosed d.carrier :=
  physicalCarrier_isClosed d.cut

theorem physicalPoint_mem_carrier_iff (p : Point) :
    physicalPoint p ∈ d.carrier ↔ d.cut.OnCut p :=
  RealAuxCurves.physicalPoint_mem_carrier_iff d.cut p

theorem cut_m : d.cut.m = 4 * (d.last - d.first) :=
  glueCut_m

theorem cut_start :
    d.cut.core.pt 0 =
      scale4Midpoint (d.path.vertexAt d.first)
        (d.path.vertexAt (d.first + 1)) :=
  glueCut_start

theorem cut_end :
    d.cut.core.pt d.cut.m =
      scale4Midpoint (d.path.vertexAt d.last)
        (d.path.vertexAt (d.last + 1)) :=
  glueCut_end

theorem middle_image :
    realScaleFour '' (d.middle '' Set.Icc (0 : ℝ) 1) =
      {realPoint (scale4Position (d.path.vertexAt (d.first + 1)))} ∪
        ⋃ n : Fin (d.last - (d.first + 1)),
          segment ℝ
            (realPoint
              (scale4Position (d.path.vertexAt (d.first + 1 + n.val))))
            (realPoint
              (scale4Position (d.path.vertexAt (d.first + 1 + (n.val + 1))))) := by
  simpa only [middle, Nat.add_zero] using
    scaled_printedE_indexed_image
      (fun n => d.path.vertexAt (d.first + 1 + n))
      (d.last - (d.first + 1))

theorem core_point {t c s : ℕ}
    (ht : t ≤ 4 * (d.last - d.first)) (hc : c ≤ d.last) (hs : s ≤ 4)
    (he : 4 * d.first + 2 + t = 4 * c + s) :
    d.cut.core.pt t =
      segPt (d.path.vertexAt c) (d.path.vertexAt (c + 1)) s := by
  change MicroPath.pt
    (glueCore d.path d.ordered.le d.bounded) t = _
  rw [glueCore_pt d.path d.ordered.le d.bounded ht, he]
  exact microWalk_glue d.path (by have hb := d.bounded; omega) hs

theorem subsegment_subset (c u v : ℕ) (hc : c ≤ d.last)
    (huv : u < v) (hv : v ≤ 4)
    (hlo : 4 * d.first + 2 ≤ 4 * c + u)
    (hhi : 4 * c + v ≤ 4 * d.last + 2) :
    segment ℝ
        (realPoint (segPt (d.path.vertexAt c) (d.path.vertexAt (c + 1)) u))
        (realPoint (segPt (d.path.vertexAt c) (d.path.vertexAt (c + 1)) v)) ⊆
      coreCarrier d.cut := by
  intro x hx
  obtain ⟨s, hus, hsv, hxs⟩ :=
    microSubsegment_cover (d.path.vertexAt c) (d.path.vertexAt (c + 1))
      u v huv hx
  let t := 4 * c + s - (4 * d.first + 2)
  have hab := d.ordered
  have ht : t < 4 * (d.last - d.first) := by dsimp [t]; omega
  have he : 4 * d.first + 2 + t = 4 * c + s := by dsimp [t]; omega
  change x ∈ ⋃ n : Fin d.cut.m,
    segment ℝ (RealPlane.pointToReal (d.cut.core.pt n.val))
      (RealPlane.pointToReal (d.cut.core.pt (n.val + 1)))
  refine Set.mem_iUnion.mpr ⟨⟨t, by rw [d.cut_m]; exact ht⟩, ?_⟩
  rw [d.core_point (t := t) (c := c) (s := s)
      ht.le hc (by omega) he,
    d.core_point (t := t + 1) (c := c) (s := s + 1)
      (by omega) hc (by omega) (by omega)]
  exact hxs

/-- The middle three pieces of e, before changing physical scale. -/
theorem core_eq_threePieces :
    coreCarrier d.cut =
      segment ℝ
        (realPoint
          (scale4Midpoint (d.path.vertexAt d.first)
            (d.path.vertexAt (d.first + 1))))
        (realPoint (scale4Position (d.path.vertexAt (d.first + 1)))) ∪
      (realScaleFour '' (d.middle '' Set.Icc (0 : ℝ) 1) ∪
        segment ℝ
          (realPoint (scale4Position (d.path.vertexAt d.last)))
          (realPoint
            (scale4Midpoint (d.path.vertexAt d.last)
              (d.path.vertexAt (d.last + 1))))) := by
  have hab := d.ordered
  have hstart :
      segment ℝ
        (realPoint
          (scale4Midpoint (d.path.vertexAt d.first)
            (d.path.vertexAt (d.first + 1))))
        (realPoint (scale4Position (d.path.vertexAt (d.first + 1)))) ⊆
      coreCarrier d.cut := by
    intro x hx
    apply d.subsegment_subset d.first 2 4 hab.le
      (by decide) le_rfl le_rfl (by omega)
    simpa only [segPt_two, segPt_four] using hx
  have hend :
      segment ℝ
        (realPoint (scale4Position (d.path.vertexAt d.last)))
        (realPoint
          (scale4Midpoint (d.path.vertexAt d.last)
            (d.path.vertexAt (d.last + 1)))) ⊆
      coreCarrier d.cut := by
    intro x hx
    apply d.subsegment_subset d.last 0 2 le_rfl
      (by decide) (by decide) (by omega) le_rfl
    simpa only [segPt_zero, segPt_two] using hx
  ext x
  constructor
  · intro hx
    change x ∈ ⋃ n : Fin d.cut.m,
      segment ℝ (RealPlane.pointToReal (d.cut.core.pt n.val))
        (RealPlane.pointToReal (d.cut.core.pt (n.val + 1))) at hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have hnt : n.val < 4 * (d.last - d.first) := by
      simpa only [d.cut_m] using n.isLt
    let c := (4 * d.first + 2 + n.val) / 4
    let s := (4 * d.first + 2 + n.val) % 4
    have hs : s < 4 := by dsimp [s]; omega
    have hcLo : d.first ≤ c := by dsimp [c]; omega
    have hcHi : c ≤ d.last := by dsimp [c]; omega
    have he : 4 * d.first + 2 + n.val = 4 * c + s := by dsimp [c, s]; omega
    rw [d.core_point (t := n.val) (c := c) (s := s)
        hnt.le hcHi hs.le he,
      d.core_point (t := n.val + 1) (c := c) (s := s + 1)
        (by omega) hcHi (by omega) (by omega)] at hn
    by_cases hcf : c = d.first
    · have hslow : 2 ≤ s := by omega
      left
      have hx' :=
        microSubsegment_subset (d.path.vertexAt c) (d.path.vertexAt (c + 1))
          (u := 2) (v := 4) (s := s) (by decide) hslow (by omega) hn
      simpa only [hcf, segPt_two, segPt_four, realPoint] using hx'
    · by_cases hcl : c = d.last
      · right
        right
        have hshigh : s + 1 ≤ 2 := by omega
        have hx' :=
          microSubsegment_subset (d.path.vertexAt c) (d.path.vertexAt (c + 1))
            (u := 0) (v := 2) (s := s) (by decide) (Nat.zero_le _) hshigh hn
        simpa only [hcl, segPt_zero, segPt_two, realPoint] using hx'
      · right
        left
        rw [d.middle_image]
        right
        have hcMid : d.first + 1 ≤ c ∧ c < d.last := by omega
        refine Set.mem_iUnion.mpr ⟨⟨c - (d.first + 1), by omega⟩, ?_⟩
        have heq : d.first + 1 + (c - (d.first + 1)) = c := by omega
        have heqNext :
            d.first + 1 + (c - (d.first + 1) + 1) = c + 1 := by omega
        have hx' :=
          microSubsegment_subset (d.path.vertexAt c) (d.path.vertexAt (c + 1))
            (u := 0) (v := 4) (s := s) (by decide) (Nat.zero_le _) (by omega) hn
        simpa only [heq, heqNext, segPt_zero, segPt_four, realPoint] using hx'
  · rintro (hx | hx | hx)
    · exact hstart hx
    · rw [d.middle_image] at hx
      rcases hx with hx | hx
      · have heq :
            x = realPoint (scale4Position (d.path.vertexAt (d.first + 1))) :=
          Set.mem_singleton_iff.mp hx
        subst x
        exact hstart (right_mem_segment ℝ _ _)
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        have hc : d.first + 1 + n.val < d.last := by have := n.isLt; omega
        apply d.subsegment_subset (d.first + 1 + n.val) 0 4 hc.le
          (by decide) le_rfl (by omega) (by omega)
        have heqNext :
            d.first + 1 + (n.val + 1) = (d.first + 1 + n.val) + 1 := by omega
        simpa only [segPt_zero, segPt_four, heqNext] using hn
    · exact hend hx

/-- The five-piece carrier in the paper's physical coordinates.
Reversal of the initial ray affects traversal, not its carrier. -/
theorem carrier_eq_fivePieces :
    d.carrier =
      (RealPlane.RealVerticalRay
          (physicalPoint
            (scale4Midpoint (d.path.vertexAt d.first)
              (d.path.vertexAt (d.first + 1)))) .negative ∪
        (segment ℝ
          (physicalPoint
            (scale4Midpoint (d.path.vertexAt d.first)
              (d.path.vertexAt (d.first + 1))))
          (RealPlane.toReal (d.path.vertexAt (d.first + 1))) ∪
          ((d.middle '' Set.Icc (0 : ℝ) 1) ∪
            segment ℝ
              (RealPlane.toReal (d.path.vertexAt d.last))
              (physicalPoint
                (scale4Midpoint (d.path.vertexAt d.last)
                  (d.path.vertexAt (d.last + 1))))))) ∪
        RealPlane.RealVerticalRay
          (physicalPoint
            (scale4Midpoint (d.path.vertexAt d.last)
              (d.path.vertexAt (d.last + 1)))) .negative := by
  change realScaleFour ⁻¹' realCarrier d.cut = _
  rw [realCarrier_eq_geometricCarrier]
  change realScaleFour ⁻¹'
      ((RealPlane.closedVerticalRay (d.cut.core.pt 0) .negative ∪
        coreCarrier d.cut) ∪
        RealPlane.closedVerticalRay (d.cut.core.pt d.cut.m) .negative) = _
  rw [d.cut_start, d.cut_end, d.core_eq_threePieces]
  simp only [Set.preimage_union, realScaleFour_preimage_segment,
    realScaleFour_preimage_image, realScaleFour_preimage_ray,
    ← realScaleFour_toReal, realUnscaleFour_scale, physicalPoint]

theorem curve_range_fivePieces :
    Set.range d.curve =
      (RealPlane.RealVerticalRay
          (physicalPoint
            (scale4Midpoint (d.path.vertexAt d.first)
              (d.path.vertexAt (d.first + 1)))) .negative ∪
        (segment ℝ
          (physicalPoint
            (scale4Midpoint (d.path.vertexAt d.first)
              (d.path.vertexAt (d.first + 1))))
          (RealPlane.toReal (d.path.vertexAt (d.first + 1))) ∪
          ((d.middle '' Set.Icc (0 : ℝ) 1) ∪
            segment ℝ
              (RealPlane.toReal (d.path.vertexAt d.last))
              (physicalPoint
                (scale4Midpoint (d.path.vertexAt d.last)
                  (d.path.vertexAt (d.last + 1))))))) ∪
        RealPlane.RealVerticalRay
          (physicalPoint
            (scale4Midpoint (d.path.vertexAt d.last)
              (d.path.vertexAt (d.last + 1)))) .negative :=
  d.curve_range.trans d.carrier_eq_fivePieces

end TwoSouthVisibility

/-! ### PAPER-GAP: e is not an instance of Definition 12

Errata MRW20-S54 (docs/errata/mrw20.md).
The proof uses the actual existential reparameterization in Definition 12.
-/

namespace TwoSouthExample

def path : LatticePath 2 where
  vertices :=
    [Point.toPosition (0, 0), Point.toPosition (1, 0), Point.toPosition (2, 0)]
  ne_nil := by decide
  chain :=
    List.IsChain.cons_cons (adjacent_toPosition (by decide))
      (List.IsChain.cons_cons (adjacent_toPosition (by decide))
        (List.IsChain.singleton _))
  nodup := by decide

/-- Every obstacle is at height zero, and both open south rays are strictly below it. -/
theorem south_visible {n : ℕ} (hn : n < 2) :
    VisibleFrom (pathObstacles path) south
      (path.vertexAt n) (path.vertexAt (n + 1)) := by
  intro s hs x hx hxseg
  have hsRows : s.1 1 = 0 ∧ s.2 1 = 0 := by
    change s ∈
      [(Point.toPosition (0, 0), Point.toPosition (1, 0)),
        (Point.toPosition (1, 0), Point.toPosition (2, 0))] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  have hmid :
      (scale4Midpoint (path.vertexAt n) (path.vertexAt (n + 1))).2 = 0 := by
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl <;> rfl
  obtain ⟨z, hz, _, hxy⟩ := hx
  have hy : x.2 = -z := by
    simpa only [stepVector_south, hmid, zero_add, mul_neg_one] using hxy
  have hseg := hxseg.2
  change
    ((4 * s.1 1 ≤ x.2 ∧ x.2 ≤ 4 * s.2 1) ∨
      (4 * s.2 1 ≤ x.2 ∧ x.2 ≤ 4 * s.1 1)) at hseg
  rw [hsRows.1, hsRows.2] at hseg
  omega

def source : TwoSouthVisibility where
  path := path
  first := 0
  last := 1
  ordered := by decide
  bounded := by decide
  start_visible := south_visible (by decide)
  end_visible := south_visible (by decide)

theorem middle_constant (t : ℝ) :
    source.middle t = ((1, 0) : RealPlane.Plane) := by
  change RealPlane.Printed.E (Point.toPosition (1, 0)) [] t = _
  rw [RealPlane.Printed.E_singleton]
  norm_num [RealPlane.toReal, Point.toPosition]

theorem carrier_explicit :
    source.carrier =
      (RealPlane.RealVerticalRay ((1 / 2, 0) : RealPlane.Plane) .negative ∪
        (segment ℝ ((1 / 2, 0) : RealPlane.Plane) (1, 0) ∪
          ({((1, 0) : RealPlane.Plane)} ∪
            segment ℝ ((1, 0) : RealPlane.Plane) (3 / 2, 0)))) ∪
        RealPlane.RealVerticalRay ((3 / 2, 0) : RealPlane.Plane) .negative := by
  have hm :
      source.middle '' Set.Icc (0 : ℝ) 1 = {((1, 0) : RealPlane.Plane)} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Set.mem_singleton_iff.mpr (middle_constant t)
    · intro hx
      have heq := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨0, by norm_num, middle_constant 0⟩
  rw [source.carrier_eq_fivePieces, hm]
  norm_num [source, path, LatticePath.vertexAt, Point.toPosition,
    physicalPoint, realUnscaleFour, realPoint,
    RealPlane.pointToReal, RealPlane.toReal, scale4Midpoint]

private theorem segment_snd_zero
    {a b x : RealPlane.Plane} (ha : a.2 = 0) (hb : b.2 = 0)
    (hx : x ∈ segment ℝ a b) : x.2 = 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  simp [AffineMap.lineMap_apply_module, ha, hb]

theorem carrier_nonpositive {x : RealPlane.Plane}
    (hx : x ∈ source.carrier) : x.2 ≤ 0 := by
  rw [carrier_explicit] at hx
  rcases hx with (hx | hx | hx | hx) | hx
  · have hy := hx.2
    have hy' : 0 ≤ (-1 : ℝ) * x.2 := by
      simpa [AxisSign.coefficient] using hy
    linarith
  · exact (segment_snd_zero rfl rfl hx).le
  · have heq := Set.mem_singleton_iff.mp hx
    subst x
    norm_num
  · exact (segment_snd_zero rfl rfl hx).le
  · have hy := hx.2
    have hy' : 0 ≤ (-1 : ℝ) * x.2 := by
      simpa [AxisSign.coefficient] using hy
    linarith

/-- Definition 12's north tail excludes every global upper bound on height. -/
theorem north_tail_obstruction
    (c : ℝ → RealPlane.Plane) (M : ℝ)
    (hM : ∀ t, (c t).2 ≤ M) :
    ¬RealPlane.SimpleInfiniteAlmostVertical c := by
  rintro ⟨_, _, e, m, v, _, _, _, hnorth⟩
  let r : ℝ := max 0 (M - (v m).2) + 1
  have hr : 0 ≤ r := by
    dsimp [r]
    have hzero := le_max_left (0 : ℝ) (M - (v m).2)
    linarith
  have ht : (m : ℝ) ≤ (m : ℝ) + r := by linarith
  have hy := hM (e ((m : ℝ) + r))
  rw [hnorth ((m : ℝ) + r) ht] at hy
  dsimp only at hy
  have hmax := le_max_right (0 : ℝ) (M - (v m).2)
  dsimp [r] at hy
  linarith

/-- No parameterization of this exact carrier can satisfy Definition 12. -/
theorem no_definitionTwelve_realization :
    ¬∃ c : ℝ → RealPlane.Plane,
      RealPlane.SimpleInfiniteAlmostVertical c ∧
        Set.range c = source.carrier := by
  rintro ⟨c, hc, hrange⟩
  have hb : ∀ t, (c t).2 ≤ 0 := by
    intro t
    apply carrier_nonpositive
    rw [← hrange]
    exact ⟨t, rfl⟩
  exact north_tail_obstruction c 0 hb hc

theorem curve_not_definitionTwelve :
    ¬RealPlane.SimpleInfiniteAlmostVertical source.curve := by
  intro h
  exact no_definitionTwelve_realization
    ⟨source.curve, h, source.curve_range⟩

theorem continuous_simple_counterexample :
    Continuous source.curve ∧ Function.Injective source.curve ∧
      Set.range source.curve = source.carrier ∧
      ¬RealPlane.SimpleInfiniteAlmostVertical source.curve :=
  ⟨source.curve_continuous, source.curve_injective,
    source.curve_range, curve_not_definitionTwelve⟩

end TwoSouthExample


end Tile.MRW20
