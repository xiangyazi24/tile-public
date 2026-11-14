/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 87 theorems, axioms propext,
Classical.choice, Quot.sound. seven elaboration repairs and the
reuse of `realCutD`/`realRegionD` from `RealClaims39to312.lean` by the controller.
-/

import Tile.MRW20.RealWorkspace
import Tile.MRW20.RealClaims39to312
import Tile.MRW20.RouteRegionDeparture
import Tile.Geometry.RealPlane.AppendixB
import Tile.Geometry.RealPlane.PrintedCurves

/-!
Real Definition 9 and repaired Claim 3.13.

The existing discrete proofs use the scale-four microgrid. Printed.E uses
original tile coordinates. The coordinate homeomorphism is explicit below.

The route is the existing repaired, DEG-normalized cutRoute (S20).
The finite-suffix and reverse-tracking conclusions retain the S50 repair.
The strict component and boundary-inclusive region are kept distinct.
-/

namespace Tile
namespace MRW20

open Set Topology
open Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge



/-! ## The explicit change from tile coordinates to the scale-four grid -/

noncomputable def realScaleFour (x : RealPlane.Plane) : RealPlane.Plane :=
  (4 * x.1, 4 * x.2)

noncomputable def realUnscaleFour (x : RealPlane.Plane) : RealPlane.Plane :=
  (x.1 / 4, x.2 / 4)

@[simp] theorem realScaleFour_unscale (x : RealPlane.Plane) :
    realScaleFour (realUnscaleFour x) = x := by
  apply Prod.ext <;> dsimp [realScaleFour, realUnscaleFour] <;> ring

@[simp] theorem realUnscaleFour_scale (x : RealPlane.Plane) :
    realUnscaleFour (realScaleFour x) = x := by
  apply Prod.ext <;> dsimp [realScaleFour, realUnscaleFour] <;> ring

theorem realScaleFour_injective : Function.Injective realScaleFour := by
  intro x y hxy
  have h := congrArg realUnscaleFour hxy
  simpa only [realUnscaleFour_scale] using h

theorem realUnscaleFour_injective : Function.Injective realUnscaleFour := by
  intro x y hxy
  have h := congrArg realScaleFour hxy
  simpa only [realScaleFour_unscale] using h

theorem continuous_realScaleFour : Continuous realScaleFour := by
  exact (continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul continuous_snd)

theorem continuous_realUnscaleFour : Continuous realUnscaleFour := by
  exact (continuous_fst.div_const 4).prodMk
    (continuous_snd.div_const 4)

noncomputable def realScaleFourHomeomorph :
    RealPlane.Plane ≃ₜ RealPlane.Plane where
  toFun := realScaleFour
  invFun := realUnscaleFour
  left_inv := realUnscaleFour_scale
  right_inv := realScaleFour_unscale
  continuous_toFun := continuous_realScaleFour
  continuous_invFun := continuous_realUnscaleFour

theorem realScaleFour_add (x y : RealPlane.Plane) :
    realScaleFour (x + y) = realScaleFour x + realScaleFour y := by
  apply Prod.ext <;> dsimp [realScaleFour] <;> ring

theorem realScaleFour_toReal (p : Position 2) :
    realScaleFour (RealPlane.toReal p) = realPoint (scale4Position p) := by
  apply Prod.ext <;>
    simp [realScaleFour, RealPlane.toReal, realPoint,
      RealPlane.pointToReal, scale4Position]

theorem toReal_translate (v p : Position 2) :
    RealPlane.toReal (Position.translate v p) =
      RealPlane.toReal p + RealPlane.toReal v := by
  apply Prod.ext <;>
    simp [RealPlane.toReal, Position.translate, add_comm]

theorem realScaleFour_lineMap (a b : RealPlane.Plane) (t : ℝ) :
    realScaleFour (AffineMap.lineMap a b t) =
      AffineMap.lineMap (realScaleFour a) (realScaleFour b) t := by
  apply Prod.ext <;>
    simp [realScaleFour, AffineMap.lineMap_apply_module, smul_eq_mul] <;> ring

theorem realScaleFour_image_segment (a b : RealPlane.Plane) :
    realScaleFour '' segment ℝ a b =
      segment ℝ (realScaleFour a) (realScaleFour b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [segment_eq_image_lineMap] at hy ⊢
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, ht, (realScaleFour_lineMap a b t).symm⟩
  · intro hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    refine ⟨AffineMap.lineMap a b t, ?_, realScaleFour_lineMap a b t⟩
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩

/-- Joining in the physical region is exactly joining in its scaled image. -/
theorem realScaleFour_joinedIn_iff
    {F : Set RealPlane.Plane} {x y : RealPlane.Plane} :
    JoinedIn (realScaleFour ⁻¹' F) x y ↔
      JoinedIn F (realScaleFour x) (realScaleFour y) := by
  constructor
  · intro h
    exact (h.map continuous_realScaleFour).mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact hz)
  · intro h
    have hm := h.map continuous_realUnscaleFour
    have hs : realUnscaleFour '' F ⊆ realScaleFour ⁻¹' F := by
      rintro _ ⟨z, hz, rfl⟩
      change realScaleFour (realUnscaleFour z) ∈ F
      simpa only [realScaleFour_unscale] using hz
    have hh := hm.mono hs
    simpa only [realUnscaleFour_scale] using hh

theorem realScaleFour_preimage_image (A : Set RealPlane.Plane) :
    realScaleFour ⁻¹' (realScaleFour '' A) = A := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have heq : y = x := realScaleFour_injective hxy
    simpa only [heq] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem realScaleFour_preimage_segment (a b : RealPlane.Plane) :
    realScaleFour ⁻¹' segment ℝ a b =
      segment ℝ (realUnscaleFour a) (realUnscaleFour b) := by
  have heq := realScaleFour_image_segment (realUnscaleFour a) (realUnscaleFour b)
  simp only [realScaleFour_unscale] at heq
  rw [← heq, realScaleFour_preimage_image]

theorem realScaleFour_preimage_ray (p : Point) (d : AxisSign) :
    realScaleFour ⁻¹' RealPlane.closedVerticalRay p d =
      RealPlane.RealVerticalRay (realUnscaleFour (realPoint p)) d := by
  ext x
  change
    (4 * x.1 = (p.1 : ℝ) ∧
      0 ≤ (d.coefficient : ℝ) * (4 * x.2 - (p.2 : ℝ))) ↔
    (x.1 = (p.1 : ℝ) / 4 ∧
      0 ≤ (d.coefficient : ℝ) * (x.2 - (p.2 : ℝ) / 4))
  have hbase : 4 * x.1 = (p.1 : ℝ) ↔ x.1 = (p.1 : ℝ) / 4 := by
    constructor <;> intro hh <;> linarith
  have heq :
      (d.coefficient : ℝ) * (4 * x.2 - (p.2 : ℝ)) =
        4 * ((d.coefficient : ℝ) * (x.2 - (p.2 : ℝ) / 4)) := by ring
  rw [hbase, heq]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, by linarith⟩


/-! ## Real carriers of edge-aware embedded words -/

theorem lineMap_add_right (a b v : RealPlane.Plane) (t : ℝ) :
    AffineMap.lineMap a b t + v =
      AffineMap.lineMap (a + v) (b + v) t := by
  apply Prod.ext <;> simp [AffineMap.lineMap_apply_module, smul_eq_mul] <;> ring

/-- A closed real unit edge is right whenever its discrete edge is right. -/
theorem rightEdge_real_segment (κ : TwoEndedCut) (e : UnitEdge)
    (he : κ.RightEdge e) :
    segment ℝ (RealPlane.pointToReal e.base) (RealPlane.pointToReal e.tip) ⊆
      RealClosedRight κ := by
  intro x hx
  by_cases hcut : κ.isCutEdge e
  · exact Or.inl ⟨e, hcut, hx⟩
  · have hright := he.resolve_left hcut
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    by_cases hzero : t = 0
    · subst t
      rw [AffineMap.lineMap_apply_zero]
      exact (closedRight_realPoint_iff κ).mp
        (Route.rightStep_closedRight κ
          ⟨e, Or.inr ⟨rfl, rfl⟩, he⟩)
    · by_cases hone : t = 1
      · subst t
        rw [AffineMap.lineMap_apply_one]
        exact (closedRight_realPoint_iff κ).mp
          (Route.rightStep_closedRight κ
            ⟨e, Or.inl ⟨rfl, rfl⟩, he⟩)
      · exact Or.inr
          (RealPlane.appendixB_noncut_unitEdge_strictRight κ e hcut
            hright.2 t (lt_of_le_of_ne ht.1 (Ne.symm hzero))
              (lt_of_le_of_ne ht.2 hone))

/-- Affine subdivision of a scale-four bond, independent of its direction. -/
theorem microSegment_lineMap (A B : Position 2) (u v s : ℕ) (t : ℝ) :
    AffineMap.lineMap
        (RealPlane.pointToReal (segPt A B u))
        (RealPlane.pointToReal (segPt A B v)) t =
      AffineMap.lineMap
        (RealPlane.pointToReal (segPt A B s))
        (RealPlane.pointToReal (segPt A B (s + 1)))
        ((u : ℝ) + ((v : ℝ) - (u : ℝ)) * t - (s : ℝ)) := by
  apply Prod.ext <;>
    simp [RealPlane.pointToReal, segPt, AffineMap.lineMap_apply_module, smul_eq_mul] <;> ring

private theorem exists_microInterval
    (u v : ℕ) (huv : u < v) (w : ℝ)
    (hlo : (u : ℝ) ≤ w) (hhi : w ≤ (v : ℝ)) :
    ∃ s : ℕ, u ≤ s ∧ s < v ∧ (s : ℝ) ≤ w ∧ w ≤ (s : ℝ) + 1 := by
  by_cases hw : w = (v : ℝ)
  · refine ⟨v - 1, by omega, by omega, ?_, ?_⟩
    · rw [hw]
      exact_mod_cast (show v - 1 ≤ v by omega)
    · have hs : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        exact_mod_cast (show v - 1 + 1 = v by omega)
      rw [hw, hs]
  · have hlt : w < (v : ℝ) := lt_of_le_of_ne hhi hw
    have huFloor : (u : ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by simpa using hlo)
    have hFloorNonneg : 0 ≤ ⌊w⌋ := by omega
    let s : ℕ := ⌊w⌋.toNat
    have hsInt : (s : ℤ) = ⌊w⌋ := by dsimp [s]; omega
    have hsReal : (s : ℝ) = (⌊w⌋ : ℝ) := by exact_mod_cast hsInt
    have hus : u ≤ s := by omega
    have hsv : s < v := by
      have hh : (s : ℝ) < (v : ℝ) := by
        rw [hsReal]
        exact (Int.floor_le w).trans_lt hlt
      exact_mod_cast hh
    refine ⟨s, hus, hsv, ?_, ?_⟩
    · rw [hsReal]
      exact Int.floor_le w
    · rw [hsReal]
      exact (Int.lt_floor_add_one w).le

/-- A micro-subsegment is covered by its constituent closed unit edges. -/
theorem microSubsegment_cover (A B : Position 2) (u v : ℕ) (huv : u < v)
    {x : RealPlane.Plane}
    (hx : x ∈ segment ℝ
      (RealPlane.pointToReal (segPt A B u))
      (RealPlane.pointToReal (segPt A B v))) :
    ∃ s : ℕ, u ≤ s ∧ s < v ∧
      x ∈ segment ℝ
        (RealPlane.pointToReal (segPt A B s))
        (RealPlane.pointToReal (segPt A B (s + 1))) := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  let w : ℝ := (u : ℝ) + ((v : ℝ) - (u : ℝ)) * t
  have huvReal : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
  have hwlo : (u : ℝ) ≤ w := by
    dsimp [w]
    nlinarith [mul_nonneg (sub_nonneg.mpr huvReal.le) ht.1]
  have hwhi : w ≤ (v : ℝ) := by
    dsimp [w]
    nlinarith [mul_nonneg (sub_nonneg.mpr huvReal.le) (sub_nonneg.mpr ht.2)]
  obtain ⟨s, hus, hsv, hslo, hshi⟩ := exists_microInterval u v huv w hwlo hwhi
  refine ⟨s, hus, hsv, ?_⟩
  rw [microSegment_lineMap A B u v s t, segment_eq_image_lineMap]
  exact ⟨w - (s : ℝ), ⟨by linarith, by linarith⟩, rfl⟩

/-- Intermediate subdivision vertices lie on the original segment. -/
theorem microSubsegment_vertex_mem (A B : Position 2)
    {u v s : ℕ} (huv : u < v) (hus : u ≤ s) (hsv : s ≤ v) :
    RealPlane.pointToReal (segPt A B s) ∈ segment ℝ
      (RealPlane.pointToReal (segPt A B u))
      (RealPlane.pointToReal (segPt A B v)) := by
  have hden : (0 : ℝ) < (v : ℝ) - (u : ℝ) := by
    have h : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
    linarith
  have hlo : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hus
  have hhi : (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast hsv
  rw [segment_eq_image_lineMap]
  refine ⟨((s : ℝ) - (u : ℝ)) / ((v : ℝ) - (u : ℝ)), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith) hden.le
  · apply (div_le_one hden).mpr
    linarith
  · rw [microSegment_lineMap A B u v s]
    have heq : (u : ℝ) + ((v : ℝ) - (u : ℝ)) *
        (((s : ℝ) - (u : ℝ)) / ((v : ℝ) - (u : ℝ))) - (s : ℝ) = 0 := by
      field_simp [ne_of_gt hden]
      <;> ring
    rw [heq, AffineMap.lineMap_apply_zero]

theorem microSubsegment_subset (A B : Position 2)
    {u v s : ℕ} (huv : u < v) (hus : u ≤ s) (hsv : s + 1 ≤ v) :
    segment ℝ (RealPlane.pointToReal (segPt A B s))
        (RealPlane.pointToReal (segPt A B (s + 1))) ⊆
      segment ℝ (RealPlane.pointToReal (segPt A B u))
        (RealPlane.pointToReal (segPt A B v)) :=
  (convex_segment (𝕜 := ℝ) _ _).segment_subset
    (microSubsegment_vertex_mem A B huv hus (by omega))
    (microSubsegment_vertex_mem A B huv (by omega) hsv)

theorem Route.EmbeddedInClosedRight.real_bond
    {κ : TwoEndedCut} {r : List (Position 2)}
    (h : Route.EmbeddedInClosedRight κ r)
    {A B : Position 2} (hpair : (A, B) ∈ r.zip r.tail) (hadj : Adjacent A B) :
    segment ℝ
        (RealPlane.pointToReal (scale4Position A))
        (RealPlane.pointToReal (scale4Position B)) ⊆ RealClosedRight κ := by
  intro x hx
  have hx' : x ∈ segment ℝ
      (RealPlane.pointToReal (segPt A B 0))
      (RealPlane.pointToReal (segPt A B 4)) := by
    simpa only [segPt_zero, segPt_four] using hx
  obtain ⟨s, _, hs, hxs⟩ := microSubsegment_cover A B 0 4 (by decide) hx'
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses (segPt_unitStep hadj s)
  have hright : κ.RightEdge e :=
    h.steps _ _ ⟨(A, B), hpair, s, hs, rfl, rfl⟩ e he
  apply rightEdge_real_segment κ e hright
  simpa only [RealPlane.unitEdge_segment_eq_of_traverses e he] using hxs

/-- Translating and scaling a segment gives the expected endpoints. -/
theorem translatedScaled_mem_segment
    (A B v : Position 2) {x : RealPlane.Plane}
    (hx : x ∈ segment ℝ (RealPlane.toReal A) (RealPlane.toReal B)) :
    realScaleFour (x + RealPlane.toReal v) ∈ segment ℝ
      (RealPlane.pointToReal (scale4Position (Position.translate v A)))
      (RealPlane.pointToReal (scale4Position (Position.translate v B))) := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [lineMap_add_right, realScaleFour_lineMap,
    ← toReal_translate v A, ← toReal_translate v B,
    realScaleFour_toReal, realScaleFour_toReal]
  exact lineMap_mem_segment (𝕜 := ℝ) _ _ ht

/-- Vertices and complete consecutive segments determine a polygonal image. -/
theorem polyCarrier_toReal_image_subset
    (F : RealPlane.Plane → RealPlane.Plane) (T : Set RealPlane.Plane) :
    ∀ (a : Position 2) (rest : List (Position 2)),
      (∀ p ∈ a :: rest, F (RealPlane.toReal p) ∈ T) →
      (∀ p q, (p, q) ∈ (a :: rest).zip rest →
        ∀ x ∈ segment ℝ (RealPlane.toReal p) (RealPlane.toReal q), F x ∈ T) →
      ∀ x ∈ RealPlane.polyCarrier (RealPlane.toReal a) (rest.map RealPlane.toReal),
        F x ∈ T
  | a, [], hV, _, x, hx => by
      have hx' : x = RealPlane.toReal a := hx
      subst x
      exact hV a (by simp)
  | a, [b], _, hE, x, hx => by
      exact hE a b (by simp) x hx
  | a, b :: c :: rest, hV, hE, x, hx => by
      change x ∈ segment ℝ (RealPlane.toReal a) (RealPlane.toReal b) ∪
        RealPlane.polyCarrier (RealPlane.toReal b)
          ((c :: rest).map RealPlane.toReal) at hx
      rcases hx with hx | hx
      · exact hE a b (by simp) x hx
      · apply polyCarrier_toReal_image_subset F T b (c :: rest) ?_ ?_ x hx
        · intro p hp
          exact hV p (List.mem_cons_of_mem a hp)
        · intro p q hpq y hy
          exact hE p q (List.mem_cons_of_mem (a, b) hpq) y hy

/-- The printed E clock has exactly the polygonal image. -/
theorem Route.EmbeddedInClosedRight.real_printed_translate
    {κ : TwoEndedCut} {a : Position 2} {rest : List (Position 2)} {v : Position 2}
    (h : Route.EmbeddedInClosedRight κ
      ((a :: rest).map (Position.translate v)))
    (hchain : (a :: rest).IsChain Adjacent)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    realScaleFour (RealPlane.Printed.E a rest t + RealPlane.toReal v) ∈
      RealClosedRight κ := by
  refine polyCarrier_toReal_image_subset
    (fun x => realScaleFour (x + RealPlane.toReal v))
    (RealClosedRight κ) a rest ?_ ?_ (RealPlane.Printed.E a rest t) ?_
  · intro p hp
    change realScaleFour (RealPlane.toReal p + RealPlane.toReal v) ∈ _
    rw [← toReal_translate v p, realScaleFour_toReal]
    exact (closedRight_realPoint_iff κ).mp
      (h.vertex (List.mem_map_of_mem hp))
  · intro p q hpq x hx
    have hpq' : (p, q) ∈ (a :: rest).zip (a :: rest).tail := hpq
    obtain ⟨n, hn, hpqEq⟩ := Geometry.mem_zip_tail_iff.mp hpq'
    rcases Prod.mk.inj hpqEq with ⟨rfl, rfl⟩
    have hpair :
        (Position.translate v ((a :: rest)[n]),
          Position.translate v ((a :: rest)[n + 1])) ∈
        ((a :: rest).map (Position.translate v)).zip
          ((a :: rest).map (Position.translate v)).tail := by
      apply Geometry.mem_zip_tail_iff.mpr
      refine ⟨n, by simpa using hn, ?_⟩
      simp
      cases n <;> simp
    apply h.real_bond hpair ((hchain.getElem n hn).translate v)
    exact translatedScaled_mem_segment _ _ v hx
  · rw [← RealPlane.range_canonicalEmbedding, ← RealPlane.Printed.E_image]
    exact ⟨t, ht, rfl⟩


/-! ## Definition 9 on the existing scale-four cut -/

section DefinitionNine

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}


/-- A real parametrization of the existing ordered glue cut. -/
noncomputable def IsShield.realParamD (h : IsShield S P i j k) :
    ℝ → RealPlane.Plane :=
  RealPlane.gridInterpolation h.cutD.cutPt

theorem IsShield.realParamD_range (h : IsShield S P i j k) :
    Set.range h.realParamD = h.realCutD :=
  RealPlane.appendixB_range_gridInterpolation h.cutD

theorem IsShield.realParamD_incoming (h : IsShield S P i j k)
    (t : ℝ) (ht : t ≤ 0) :
    h.realParamD t = ((h.cutD.X0 : ℝ), (h.cutD.y0 : ℝ) + t) := by
  change RealPlane.gridInterpolation h.cutD.cutPt t = _
  rw [RealPlane.gridInterpolation_cutPt_nonpos h.cutD t ht]
  have hd : h.cutD.d0 = AxisSign.negative := rfl
  simp only [hd, AxisSign.coefficient, Int.cast_neg, Int.cast_one,
    neg_one_mul, sub_neg_eq_add]

theorem IsShield.realParamD_outgoing (h : IsShield S P i j k)
    (t : ℝ) (ht : (h.cutD.m : ℝ) ≤ t) :
    h.realParamD t =
      ((h.cutD.X1 : ℝ), (h.cutD.y1 : ℝ) + (t - (h.cutD.m : ℝ))) := by
  change RealPlane.gridInterpolation h.cutD.cutPt t = _
  rw [RealPlane.gridInterpolation_cutPt_ge h.cutD t ht]
  have hd : h.cutD.d1 = AxisSign.positive := rfl
  simp only [hd, AxisSign.coefficient, Int.cast_one, one_mul]

theorem IsShield.realParamD_isDefinitionTwelve (h : IsShield S P i j k) :
    RealPlane.SimpleInfiniteAlmostVertical h.realParamD :=
  RealPlane.gridInterpolation_simpleInfiniteAlmostVertical h.cutD rfl rfl

theorem IsShield.realParamD_isProperMap (h : IsShield S P i j k) :
    IsProperMap h.realParamD :=
  RealPlane.twoEndedPolyline_isProperMap h.cutD

theorem IsShield.realRegionD_eq_cut_union_strictRight (h : IsShield S P i j k) :
    h.realRegionD = h.realCutD ∪ RealStrictRight h.cutD := rfl

theorem IsShield.realCutD_subset_realRegionD (h : IsShield S P i j k) :
    h.realCutD ⊆ h.realRegionD :=
  fun _ hx => Or.inl hx


/-- Corrected B.3 with the actual upward orientation and boundary convention. -/
theorem IsShield.realD_correctedBThree (h : IsShield S P i j k) :
    CorrectedBThree h.cutD (westAnchor h.cutD) (eastAnchor h.cutD) :=
  theoremBThreeCorrected_canonical h.cutD rfl rfl

theorem IsShield.realRegionD_eq_compl_realStrictLeft (h : IsShield S P i j k) :
    h.realRegionD = (RealStrictLeft h.cutD)ᶜ := by
  classical
  have hb := h.realD_correctedBThree
  ext x
  change (x ∈ realCarrier h.cutD ∨ x ∈ RealStrictRight h.cutD) ↔
    x ∉ RealStrictLeft h.cutD
  constructor
  · rintro (hon | hr) hl
    · exact hl.1 hon
    · exact Set.disjoint_left.mp hb.strict_shores_disjoint hl hr
  · intro hn
    by_cases hon : x ∈ realCarrier h.cutD
    · exact Or.inl hon
    · have hs : x ∈ RealStrictLeft h.cutD ∪ RealStrictRight h.cutD := by
        rw [← hb.complement_partition]
        exact hon
      rcases hs with hl | hr
      · exact False.elim (hn hl)
      · exact Or.inr hr

theorem IsShield.realRegionD_isClosed (h : IsShield S P i j k) :
    IsClosed h.realRegionD := by
  rw [h.realRegionD_eq_compl_realStrictLeft]
  exact (realStrictLeft_isOpen h.cutD).isClosed_compl

theorem IsShield.realRegionD_eq_curveClosedSide (h : IsShield S P i j k) :
    h.realRegionD =
      RealPlane.CurveClosedSideFrom h.realParamD (eastAnchor h.cutD) :=
  (RealPlane.curveClosedSideFrom_eq_realClosedRight h.cutD h.realParamD
    h.realParamD_range rfl rfl (eastAnchor_reference h.cutD)).symm

/-! ### Exact finite middle from the printed embedding -/

private theorem lastPoint_append_last (a b : RealPlane.Plane) :
    ∀ rest : List RealPlane.Plane,
      RealPlane.lastPoint a (rest ++ [b]) = b
  | [] => rfl
  | c :: rest => lastPoint_append_last c b rest

private theorem polyCarrier_append_last (a b : RealPlane.Plane) :
    ∀ rest : List RealPlane.Plane,
      RealPlane.polyCarrier a (rest ++ [b]) =
        RealPlane.polyCarrier a rest ∪
          segment ℝ (RealPlane.lastPoint a rest) b
  | [] => by
      change segment ℝ a b = {a} ∪ segment ℝ a b
      ext x
      constructor
      · intro hx
        exact Or.inr hx
      · rintro (hx | hx)
        · have hxa : x = a := Set.mem_singleton_iff.mp hx
          subst x
          exact left_mem_segment ℝ a b
        · exact hx
  | [c] => rfl
  | c :: d :: rest => by
      change segment ℝ a c ∪ RealPlane.polyCarrier c ((d :: rest) ++ [b]) =
        (segment ℝ a c ∪ RealPlane.polyCarrier c (d :: rest)) ∪
          segment ℝ (RealPlane.lastPoint c (d :: rest)) b
      rw [polyCarrier_append_last c b (d :: rest), Set.union_assoc]

private theorem lastPoint_indexed (f : ℕ → RealPlane.Plane) (n : ℕ) :
    RealPlane.lastPoint (f 0) ((List.range n).map (fun a => f (a + 1))) = f n := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [List.range_succ, List.map_append]
      change RealPlane.lastPoint (f 0)
        (((List.range n).map (fun a => f (a + 1))) ++ [f (n + 1)]) = f (n + 1)
      exact lastPoint_append_last _ _ _

private theorem polyCarrier_indexed (f : ℕ → RealPlane.Plane) (n : ℕ) :
    RealPlane.polyCarrier (f 0) ((List.range n).map (fun a => f (a + 1))) =
      {f 0} ∪ ⋃ a : Fin n, segment ℝ (f a.val) (f (a.val + 1)) := by
  induction n with
  | zero => simp [RealPlane.polyCarrier]
  | succ n ih =>
      rw [List.range_succ, List.map_append]
      change RealPlane.polyCarrier (f 0)
        (((List.range n).map (fun a => f (a + 1))) ++ [f (n + 1)]) = _
      rw [polyCarrier_append_last, lastPoint_indexed, ih]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ((hx | ⟨a, ha⟩) | hx)
        · exact Or.inl hx
        · exact Or.inr ⟨⟨a.val, Nat.lt_succ_of_lt a.isLt⟩, ha⟩
        · exact Or.inr ⟨⟨n, Nat.lt_succ_self n⟩, hx⟩
      · rintro (hx | ⟨a, ha⟩)
        · exact Or.inl (Or.inl hx)
        · by_cases han : a.val < n
          · exact Or.inl (Or.inr ⟨⟨a.val, han⟩, ha⟩)
          · have heq : a.val = n := by omega
            exact Or.inr (by simpa only [heq] using ha)

/-- The printed clock traverses exactly the indexed list's consecutive segments. -/
theorem printedE_indexed_image (f : ℕ → Position 2) (n : ℕ) :
    RealPlane.Printed.E (f 0) ((List.range n).map (fun a => f (a + 1))) ''
        Set.Icc (0 : ℝ) 1 =
      {RealPlane.toReal (f 0)} ∪
        ⋃ a : Fin n, segment ℝ (RealPlane.toReal (f a.val))
          (RealPlane.toReal (f (a.val + 1))) := by
  rw [RealPlane.Printed.E_image, RealPlane.range_canonicalEmbedding]
  simpa only [List.map_map, Function.comp_def] using
    polyCarrier_indexed (fun a => RealPlane.toReal (f a)) n

theorem scaled_printedE_indexed_image (f : ℕ → Position 2) (n : ℕ) :
    realScaleFour ''
      (RealPlane.Printed.E (f 0) ((List.range n).map (fun a => f (a + 1))) ''
        Set.Icc (0 : ℝ) 1) =
      {realPoint (scale4Position (f 0))} ∪
        ⋃ a : Fin n, segment ℝ (realPoint (scale4Position (f a.val)))
          (realPoint (scale4Position (f (a.val + 1)))) := by
  rw [printedE_indexed_image]
  simp only [Set.image_union, Set.image_iUnion, Set.image_singleton,
    realScaleFour_image_segment, realScaleFour_toReal]

/-- The third curve of Definition 9, in tile coordinates and the printed clock. -/
noncomputable def IsShield.realDMiddle (h : IsShield S P i j k) :
    ℝ → RealPlane.Plane :=
  RealPlane.Printed.E (pathPos P (j + 1))
    ((List.range (k - (j + 1))).map (fun a => pathPos P (j + 1 + (a + 1))))

theorem IsShield.realDMiddle_image (h : IsShield S P i j k) :
    realScaleFour '' (h.realDMiddle '' Set.Icc (0 : ℝ) 1) =
      {realPoint (scale4Position (pathPos P (j + 1)))} ∪
        ⋃ a : Fin (k - (j + 1)),
          segment ℝ
            (realPoint (scale4Position (pathPos P (j + 1 + a.val))))
            (realPoint (scale4Position (pathPos P (j + 1 + (a.val + 1))))) := by
  simpa only [IsShield.realDMiddle, Nat.add_zero] using
    scaled_printedE_indexed_image (fun a => pathPos P (j + 1 + a)) (k - (j + 1))

/-- A core micro point reads the corresponding original source bond. -/
theorem IsShield.realD_core_point (h : IsShield S P i j k)
    {t c s : ℕ} (ht : t ≤ 4 * (k - j)) (hc : c ≤ k) (hs : s ≤ 4)
    (he : 4 * j + 2 + t = 4 * c + s) :
    h.cutD.core.pt t = segPt (pathPos P c) (pathPos P (c + 1)) s := by
  change MicroPath.pt (glueCore (positionPath P) h.le_jk h.len_pos) t = _
  rw [glueCore_pt _ _ _ ht]
  change embPt P (4 * j + 2 + t) = _
  rw [he]
  exact embPt_bond P (by have hlen := h.lt_len; omega) hs

/-- Source subsegments between the glue midpoints belong to the real core. -/
theorem IsShield.realD_subsegment_subset (h : IsShield S P i j k)
    (c u v : ℕ) (hc : c ≤ k) (huv : u < v) (hv : v ≤ 4)
    (hlo : 4 * j + 2 ≤ 4 * c + u)
    (hhi : 4 * c + v ≤ 4 * k + 2) :
    segment ℝ
        (realPoint (segPt (pathPos P c) (pathPos P (c + 1)) u))
        (realPoint (segPt (pathPos P c) (pathPos P (c + 1)) v)) ⊆
      coreCarrier h.cutD := by
  intro x hx
  obtain ⟨s, hus, hsv, hxs⟩ :=
    microSubsegment_cover (pathPos P c) (pathPos P (c + 1)) u v huv hx
  let t := 4 * c + s - (4 * j + 2)
  have hle := h.le_jk
  have ht : t < 4 * (k - j) := by dsimp [t]; omega
  have he : 4 * j + 2 + t = 4 * c + s := by dsimp [t]; omega
  change x ∈ ⋃ a : Fin h.cutD.m,
    segment ℝ (RealPlane.pointToReal (h.cutD.core.pt a.val))
      (RealPlane.pointToReal (h.cutD.core.pt (a.val + 1)))
  refine Set.mem_iUnion.mpr ⟨⟨t, by rw [h.cutD_m]; exact ht⟩, ?_⟩
  rw [h.realD_core_point (t := t) (c := c) (s := s) ht.le hc (by omega) he,
    h.realD_core_point (t := t + 1) (c := c) (s := s + 1)
      (by omega) hc (by omega) (by omega)]
  exact hxs

/-- The finite core is the first half bond, the printed suffix, and the last half bond. -/
theorem IsShield.realD_core_eq_threePieces (h : IsShield S P i j k) (hjk : j < k) :
    coreCarrier h.cutD =
      segment ℝ (realPoint (glueMid P j))
        (realPoint (scale4Position (pathPos P (j + 1)))) ∪
      (realScaleFour '' (h.realDMiddle '' Set.Icc (0 : ℝ) 1) ∪
        segment ℝ (realPoint (scale4Position (pathPos P k)))
          (realPoint (glueMid P k))) := by
  have hstart :
      segment ℝ (realPoint (glueMid P j))
        (realPoint (scale4Position (pathPos P (j + 1)))) ⊆ coreCarrier h.cutD := by
    intro x hx
    apply h.realD_subsegment_subset j 2 4 h.le_jk (by decide) le_rfl le_rfl (by omega)
    simpa only [segPt_two, segPt_four, glueMid] using hx
  have hend :
      segment ℝ (realPoint (scale4Position (pathPos P k)))
        (realPoint (glueMid P k)) ⊆ coreCarrier h.cutD := by
    intro x hx
    apply h.realD_subsegment_subset k 0 2 le_rfl (by decide) (by decide) (by omega) le_rfl
    simpa only [segPt_zero, segPt_two, glueMid] using hx
  ext x
  constructor
  · intro hx
    change x ∈ ⋃ a : Fin h.cutD.m,
      segment ℝ (RealPlane.pointToReal (h.cutD.core.pt a.val))
        (RealPlane.pointToReal (h.cutD.core.pt (a.val + 1))) at hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    have hat : a.val < 4 * (k - j) := by simpa only [h.cutD_m] using a.isLt
    let c := (4 * j + 2 + a.val) / 4
    let s := (4 * j + 2 + a.val) % 4
    have hs : s < 4 := by dsimp [s]; omega
    have hcLo : j ≤ c := by dsimp [c]; omega
    have hcHi : c ≤ k := by dsimp [c]; omega
    have he : 4 * j + 2 + a.val = 4 * c + s := by dsimp [c, s]; omega
    rw [h.realD_core_point (t := a.val) (c := c) (s := s) hat.le hcHi hs.le he,
      h.realD_core_point (t := a.val + 1) (c := c) (s := s + 1)
        (by omega) hcHi (by omega) (by omega)] at ha
    by_cases hcj : c = j
    · have hslow : 2 ≤ s := by omega
      left
      have hx' := microSubsegment_subset (pathPos P c) (pathPos P (c + 1))
        (u := 2) (v := 4) (s := s) (by decide) hslow (by omega) ha
      simpa only [hcj, segPt_two, segPt_four, glueMid, realPoint] using hx'
    · by_cases hck : c = k
      · right
        right
        have hshigh : s + 1 ≤ 2 := by omega
        have hx' := microSubsegment_subset (pathPos P c) (pathPos P (c + 1))
          (u := 0) (v := 2) (s := s) (by decide) (Nat.zero_le _) hshigh ha
        simpa only [hck, segPt_zero, segPt_two, glueMid, realPoint] using hx'
      · right
        left
        rw [h.realDMiddle_image]
        right
        have hcMid : j + 1 ≤ c ∧ c < k := by omega
        refine Set.mem_iUnion.mpr ⟨⟨c - (j + 1), by omega⟩, ?_⟩
        have heq : j + 1 + (c - (j + 1)) = c := by omega
        have heqNext : j + 1 + (c - (j + 1) + 1) = c + 1 := by omega
        have hx' := microSubsegment_subset (pathPos P c) (pathPos P (c + 1))
          (u := 0) (v := 4) (s := s) (by decide) (Nat.zero_le _) (by omega) ha
        simpa only [heq, heqNext, segPt_zero, segPt_four, realPoint] using hx'
  · rintro (hx | hx | hx)
    · exact hstart hx
    · rw [h.realDMiddle_image] at hx
      rcases hx with hx | hx
      · have heq : x = realPoint (scale4Position (pathPos P (j + 1))) :=
          Set.mem_singleton_iff.mp hx
        subst x
        exact hstart (right_mem_segment ℝ _ _)
      · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        have hc : j + 1 + a.val < k := by have := a.isLt; omega
        apply h.realD_subsegment_subset (j + 1 + a.val) 0 4 hc.le
          (by decide) le_rfl (by omega) (by omega)
        have heqNext : j + 1 + (a.val + 1) = (j + 1 + a.val) + 1 := by omega
        simpa only [segPt_zero, segPt_four, heqNext] using ha
    · exact hend hx

theorem IsShield.realD_start (h : IsShield S P i j k) :
    h.cutD.core.pt 0 = glueMid P j := by
  calc
    h.cutD.core.pt 0 =
        scale4Midpoint ((positionPath P).vertexAt j)
          ((positionPath P).vertexAt (j + 1)) := glueCut_start
    _ = glueMid P j := by
      have hlen := h.lt_len
      have hjk := h.le_jk
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)]
      rfl

theorem IsShield.realD_end (h : IsShield S P i j k) :
    h.cutD.core.pt h.cutD.m = glueMid P k := by
  calc
    h.cutD.core.pt h.cutD.m =
        scale4Midpoint ((positionPath P).vertexAt k)
          ((positionPath P).vertexAt (k + 1)) := glueCut_end
    _ = glueMid P k := by
      have hlen := h.lt_len
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hlen]
      rfl

/-- Definition 9's five carriers, with the finite middle using Printed.E. -/
theorem IsShield.realCutD_eq_fivePieces (h : IsShield S P i j k) (hjk : j < k) :
    h.realCutD =
      (RealPlane.closedVerticalRay (glueMid P j) .negative ∪
        (segment ℝ (realPoint (glueMid P j))
          (realPoint (scale4Position (pathPos P (j + 1)))) ∪
          (realScaleFour '' (h.realDMiddle '' Set.Icc (0 : ℝ) 1) ∪
            segment ℝ (realPoint (scale4Position (pathPos P k)))
              (realPoint (glueMid P k))))) ∪
        RealPlane.closedVerticalRay (glueMid P k) .positive := by
  change realCarrier h.cutD = _
  rw [realCarrier_eq_geometricCarrier]
  change
    (RealPlane.closedVerticalRay (h.cutD.core.pt 0) .negative ∪
      coreCarrier h.cutD) ∪
        RealPlane.closedVerticalRay (h.cutD.core.pt h.cutD.m) .positive = _
  rw [h.realD_start, h.realD_end, h.realD_core_eq_threePieces hjk]

theorem IsShield.realParamD_fivePieces (h : IsShield S P i j k) (hjk : j < k) :
    Set.range h.realParamD =
      (RealPlane.closedVerticalRay (glueMid P j) .negative ∪
        (segment ℝ (realPoint (glueMid P j))
          (realPoint (scale4Position (pathPos P (j + 1)))) ∪
          (realScaleFour '' (h.realDMiddle '' Set.Icc (0 : ℝ) 1) ∪
            segment ℝ (realPoint (scale4Position (pathPos P k)))
              (realPoint (glueMid P k))))) ∪
        RealPlane.closedVerticalRay (glueMid P k) .positive :=
  h.realParamD_range.trans (h.realCutD_eq_fivePieces hjk)

end DefinitionNine


/-! ## Definition 9 in the paper's tile coordinates -/

section PaperCoordinates

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}

/-- The physical carrier: tile positions have their original, unscaled coordinates. -/
noncomputable def IsShield.paperCutD (h : IsShield S P i j k) :
    Set RealPlane.Plane :=
  realScaleFour ⁻¹' h.realCutD

/-- The closed right region in the same coordinates as Printed.E. -/
noncomputable def IsShield.paperRegionD (h : IsShield S P i j k) :
    Set RealPlane.Plane :=
  realScaleFour ⁻¹' h.realRegionD

/-- A parametrization of d in physical tile coordinates. -/
noncomputable def IsShield.paperParamD (h : IsShield S P i j k) :
    ℝ → RealPlane.Plane :=
  fun t => realUnscaleFour (h.realParamD t)

theorem IsShield.paperParamD_range (h : IsShield S P i j k) :
    Set.range h.paperParamD = h.paperCutD := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change realScaleFour (realUnscaleFour (h.realParamD t)) ∈ h.realCutD
    rw [realScaleFour_unscale, ← h.realParamD_range]
    exact ⟨t, rfl⟩
  · intro hx
    have hr : realScaleFour x ∈ Set.range h.realParamD := by
      rw [h.realParamD_range]
      exact hx
    obtain ⟨t, ht⟩ := hr
    refine ⟨t, ?_⟩
    change realUnscaleFour (h.realParamD t) = x
    rw [ht, realUnscaleFour_scale]

theorem IsShield.paperParamD_continuous (h : IsShield S P i j k) :
    Continuous h.paperParamD :=
  continuous_realUnscaleFour.comp
    (RealPlane.gridInterpolation_continuous h.cutD.cutPt)

theorem IsShield.paperParamD_injective (h : IsShield S P i j k) :
    Function.Injective h.paperParamD :=
  realUnscaleFour_injective.comp
    (RealPlane.gridInterpolation_injective h.cutD.cutPt
      h.cutD.cutPt_unitStep h.cutD.cutPt_injective)


/-- The same five-piece carrier in the physical coordinates of Printed.E.
The two rays are based at the physical glue midpoints. -/
theorem IsShield.paperCutD_eq_fivePieces (h : IsShield S P i j k) (hjk : j < k) :
    h.paperCutD =
      (RealPlane.RealVerticalRay
          (realUnscaleFour (realPoint (glueMid P j))) .negative ∪
        (segment ℝ (realUnscaleFour (realPoint (glueMid P j)))
          (RealPlane.toReal (pathPos P (j + 1))) ∪
          ((h.realDMiddle '' Set.Icc (0 : ℝ) 1) ∪
            segment ℝ (RealPlane.toReal (pathPos P k))
              (realUnscaleFour (realPoint (glueMid P k)))))) ∪
        RealPlane.RealVerticalRay
          (realUnscaleFour (realPoint (glueMid P k))) .positive := by
  unfold IsShield.paperCutD
  rw [h.realCutD_eq_fivePieces hjk]
  simp only [Set.preimage_union, realScaleFour_preimage_segment,
    realScaleFour_preimage_image, realScaleFour_preimage_ray,
    ← realScaleFour_toReal,
    realUnscaleFour_scale]

/-- Physical-coordinate joining is exactly the existing real-cut joining. -/
theorem IsShield.paperCurveJoinedAvoiding_iff
    (h : IsShield S P i j k) (x y : RealPlane.Plane) :
    RealPlane.CurveJoinedAvoiding h.paperParamD x y ↔
      RealJoined h.cutD (realScaleFour x) (realScaleFour y) := by
  unfold RealPlane.CurveJoinedAvoiding RealJoined
  rw [h.paperParamD_range]
  change JoinedIn (realScaleFour ⁻¹' (realCarrier h.cutD)ᶜ) x y ↔
    JoinedIn (realCarrier h.cutD)ᶜ (realScaleFour x) (realScaleFour y)
  exact realScaleFour_joinedIn_iff

/-- Corrected Definition 13, transported through a positive change of scale. -/
theorem IsShield.paperStrictRight_eq_preimage (h : IsShield S P i j k) :
    RealPlane.CurveStrictSideFrom h.paperParamD
        (realUnscaleFour (eastAnchor h.cutD)) =
      realScaleFour ⁻¹' RealStrictRight h.cutD := by
  ext x
  change RealPlane.CurveJoinedAvoiding h.paperParamD
      (realUnscaleFour (eastAnchor h.cutD)) x ↔
    realScaleFour x ∈ RealStrictRight h.cutD
  rw [h.paperCurveJoinedAvoiding_iff, realScaleFour_unscale,
    realStrictRight_eq_joinedFrom_eastReference h.cutD rfl rfl
      (eastAnchor_reference h.cutD)]
  change RealJoined h.cutD (eastAnchor h.cutD) (realScaleFour x) ↔
    realScaleFour x ∉ realCarrier h.cutD ∧
      RealJoined h.cutD (eastAnchor h.cutD) (realScaleFour x)
  exact ⟨fun hj => ⟨hj.target_mem, hj⟩, fun hj => hj.2⟩

/-- The physical D is the right component together with d, using an off-curve anchor.
This is the boundary-inclusive convention repaired by S28/S30/S33/S34. -/
theorem IsShield.paperRegionD_eq_curveClosedSideFrom
    (h : IsShield S P i j k) :
    h.paperRegionD =
      RealPlane.CurveClosedSideFrom h.paperParamD
        (realUnscaleFour (eastAnchor h.cutD)) := by
  unfold RealPlane.CurveClosedSideFrom
  rw [h.paperParamD_range, h.paperStrictRight_eq_preimage]
  rfl

theorem IsShield.paperRegionD_isClosed (h : IsShield S P i j k) :
    IsClosed h.paperRegionD :=
  h.realRegionD_isClosed.preimage continuous_realScaleFour

/-- Exact original-lattice correspondence for D. -/
theorem IsShield.toReal_mem_paperRegionD_iff
    (h : IsShield S P i j k) (p : Position 2) :
    RealPlane.toReal p ∈ h.paperRegionD ↔ scale4Position p ∈ h.regionD := by
  change realScaleFour (RealPlane.toReal p) ∈ h.realRegionD ↔
    scale4Position p ∈ h.regionD
  rw [realScaleFour_toReal]
  exact (h.mem_regionD_iff_realRegionD (scale4Position p)).symm

/-- Claim 3.12 in physical coordinates; the same visibility repair S02 as RealWorkspace. -/
theorem IsShield.real_claim312
    (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (RealPlane.toReal ''
      (S.seed.support ∪ {x | ∃ n ≤ j, pathPos P n = x})) ⊆
        (h.paperRegionD)ᶜ := by
  rintro _ ⟨x, hx, rfl⟩ hmem
  have hd := (h.toReal_mem_paperRegionD_iff x).mp hmem
  rcases hx with hx | ⟨n, hn, rfl⟩
  · exact (h.claim312_not_regionD hP).1 x hx hd
  · exact (h.claim312_not_regionD hP).2 n hn hd

/-- The physical carrier remains closed under the coordinate homeomorphism. -/
theorem IsShield.paperCutD_isClosed (h : IsShield S P i j k) :
    IsClosed h.paperCutD :=
  (realCarrier_isClosed h.cutD).preimage continuous_realScaleFour

/-- The strict physical right side is path-connected. -/
theorem IsShield.paperStrictRight_isPathConnected (h : IsShield S P i j k) :
    IsPathConnected
      (RealPlane.CurveStrictSideFrom h.paperParamD
        (realUnscaleFour (eastAnchor h.cutD))) := by
  rw [h.paperStrictRight_eq_preimage]
  exact realScaleFourHomeomorph.isPathConnected_preimage.mpr
    h.realD_correctedBThree.right_pathConnected

/-- The strict side is the actual connected component of an off-curve east anchor. -/
theorem IsShield.paper_right_component (h : IsShield S P i j k) :
    connectedComponentIn (h.paperCutD)ᶜ
        (realUnscaleFour (eastAnchor h.cutD)) =
      RealPlane.CurveStrictSideFrom h.paperParamD
        (realUnscaleFour (eastAnchor h.cutD)) := by
  have haoff : realUnscaleFour (eastAnchor h.cutD) ∈ (h.paperCutD)ᶜ := by
    intro hmem
    apply (eastAnchor_reference h.cutD).1
    change realScaleFour (realUnscaleFour (eastAnchor h.cutD)) ∈
      realCarrier h.cutD at hmem
    simpa only [realScaleFour_unscale] using hmem
  rw [connectedComponentIn_eq_pathComponentIn_of_isOpen
    h.paperCutD_isClosed.isOpen_compl haoff]
  ext x
  change JoinedIn (h.paperCutD)ᶜ (realUnscaleFour (eastAnchor h.cutD)) x ↔
    JoinedIn (Set.range h.paperParamD)ᶜ
      (realUnscaleFour (eastAnchor h.cutD)) x
  rw [h.paperParamD_range]

/-- Definition 9's D is the eastern component with its boundary included. -/
theorem IsShield.paperRegionD_eq_cut_union_component (h : IsShield S P i j k) :
    h.paperRegionD = h.paperCutD ∪
      connectedComponentIn (h.paperCutD)ᶜ
        (realUnscaleFour (eastAnchor h.cutD)) := by
  rw [h.paperRegionD_eq_curveClosedSideFrom]
  unfold RealPlane.CurveClosedSideFrom
  rw [h.paperParamD_range, h.paper_right_component]

end PaperCoordinates


/-! ## Claim 3.13 in the paper's tile coordinates -/

section Claim313Real

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}

/-- Repaired real Claim 3.13, for the height-first, DEG-normalized cutRoute.
S20 repairs the route selector; S50 repairs the finite-suffix Case-2 argument. -/
theorem IsShield.real_claim313
    (h : IsShield S P i j k)
    (hT : S.TemperatureOne)
    (parent : Node 2 (GluePort Label))
    (hP : SeedAnchored S parent P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k)
    {a : Position 2} {rest : List (Position 2)}
    (hr : Route.cutRoute h = a :: rest) :
    (fun t : ℝ =>
      RealPlane.Printed.E a rest t +
        RealPlane.toReal (Route.fwdShift P i j)) '' Set.Icc (0 : ℝ) 1 ⊆
      h.paperRegionD := by
  have hD := Route.translatedRouteInD_rows S hT parent P hP i j k h hlen hjk
  change Route.EmbeddedInClosedRight h.cutD
    ((Route.cutRoute h).map (Position.translate (Route.fwdShift P i j))) at hD
  rw [hr] at hD
  have hchain : (Route.cutRoute h).IsChain Adjacent :=
    Route.rhat_chain (Route.qStar_admissible h)
  rw [hr] at hchain
  rintro _ ⟨t, ht, rfl⟩
  change realScaleFour
    (RealPlane.Printed.E a rest t + RealPlane.toReal (Route.fwdShift P i j)) ∈
      RealClosedRight h.cutD
  exact hD.real_printed_translate hchain t ht

/-- The actual normalized route, with the printed clock and original tile coordinates. -/
noncomputable def IsShield.paperRouteEmbedding (h : IsShield S P i j k) :
    ℝ → RealPlane.Plane :=
  RealPlane.Printed.E (pathPos P (i + 1)) (Route.cutRoute h).tail

/-- Claim 3.13 without an explicit head/tail decomposition argument. -/
theorem IsShield.real_claim313_canonical
    (h : IsShield S P i j k)
    (hT : S.TemperatureOne)
    (parent : Node 2 (GluePort Label))
    (hP : SeedAnchored S parent P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) :
    (fun t : ℝ =>
      h.paperRouteEmbedding t + RealPlane.toReal (Route.fwdShift P i j)) ''
        Set.Icc (0 : ℝ) 1 ⊆ h.paperRegionD := by
  obtain ⟨rest, hr⟩ := Route.cutRoute_head h
  have hmain := h.real_claim313 hT parent hP hlen hjk hr
  simpa only [IsShield.paperRouteEmbedding, hr, List.tail_cons] using hmain

end Claim313Real


/-! ## The finite moved-back suffix in the actual printed E image -/

theorem scaled_translate_image_segment (A B v : Position 2) :
    (fun x : RealPlane.Plane => realScaleFour (x + RealPlane.toReal v)) ''
        segment ℝ (RealPlane.toReal A) (RealPlane.toReal B) =
      segment ℝ
        (RealPlane.pointToReal (scale4Position (Position.translate v A)))
        (RealPlane.pointToReal (scale4Position (Position.translate v B))) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact translatedScaled_mem_segment A B v hy
  · intro hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    refine ⟨AffineMap.lineMap (RealPlane.toReal A) (RealPlane.toReal B) t,
      lineMap_mem_segment (𝕜 := ℝ) _ _ ht, ?_⟩
    beta_reduce
    rw [lineMap_add_right, realScaleFour_lineMap,
      ← toReal_translate v A, ← toReal_translate v B,
      realScaleFour_toReal, realScaleFour_toReal]
    rfl

namespace Route

section FiniteSuffix

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}

/-- A strict-right micro point on an interior source bond is a point of the
finite translated suffix itself. S50 requires this finite-suffix conclusion. -/
theorem real_caseTwo_suffix_enters
    (h : IsShield S P i j k) {a : ℕ}
    (ha : j + 1 ≤ a) (hak : a < k)
    (hR : RealPlane.pointToReal (Bpt P i j (4 * a + 1)) ∈
      RealStrictRight (rho h)) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      realScaleFour (h.realDMiddle t + RealPlane.toReal (backShift P i j)) ∈
        RealStrictRight (rho h) := by
  have hlen := h.lt_len
  have hb :
      Bpt P i j (4 * a + 1) =
        segPt (bv P i j a) (bv P i j (a + 1)) 1 :=
    Bpt_seg (by omega) (by norm_num)
  have hseg :
      RealPlane.pointToReal (Bpt P i j (4 * a + 1)) ∈
        segment ℝ
          (RealPlane.pointToReal (scale4Position (bv P i j a)))
          (RealPlane.pointToReal (scale4Position (bv P i j (a + 1)))) := by
    rw [hb]
    simpa only [segPt_zero, segPt_four] using
      microSubsegment_vertex_mem (bv P i j a) (bv P i j (a + 1))
        (u := 0) (v := 4) (s := 1) (by decide) (by decide) (by decide)
  have hpre :
      RealPlane.pointToReal (Bpt P i j (4 * a + 1)) ∈
        (fun x : RealPlane.Plane =>
          realScaleFour (x + RealPlane.toReal (backShift P i j))) ''
          segment ℝ (RealPlane.toReal (pathPos P a))
            (RealPlane.toReal (pathPos P (a + 1))) := by
    rw [scaled_translate_image_segment]
    exact hseg
  obtain ⟨x, hx, hxeq⟩ := hpre
  have hxE : x ∈ h.realDMiddle '' Set.Icc (0 : ℝ) 1 := by
    change x ∈
      RealPlane.Printed.E ((fun n => pathPos P (j + 1 + n)) 0)
        ((List.range (k - (j + 1))).map
          (fun n => (fun m => pathPos P (j + 1 + m)) (n + 1))) ''
        Set.Icc (0 : ℝ) 1
    rw [printedE_indexed_image (fun m => pathPos P (j + 1 + m)) (k - (j + 1))]
    right
    refine Set.mem_iUnion.mpr ⟨⟨a - (j + 1), by omega⟩, ?_⟩
    have heq : j + 1 + (a - (j + 1)) = a := by omega
    have hnext : j + 1 + (a - (j + 1) + 1) = a + 1 := by omega
    simpa only [heq, hnext] using hx
  obtain ⟨t, ht, hxt⟩ := hxE
  refine ⟨t, ht, ?_⟩
  beta_reduce at hxeq ⊢
  rw [hxt, hxeq]
  exact hR

end FiniteSuffix
end Route


/-! ## Claim 3.13 Case 2: real germs and repaired exclusions

This section uses the scale-four coordinates of RealWorkspace and the route cuts.
S20 repairs the route selector. S50 repairs the finite-suffix inference.
-/

namespace Route

open Geometry.RealPlane

private theorem realCase_grid_at_int
    (f : ℤ → Point) (z : ℤ) :
    gridInterpolation f (z : ℝ) = pointToReal (f z) := by
  rw [gridInterpolation_eq_piece f z le_rfl (by linarith),
    sub_self, AffineMap.lineMap_apply_zero]


/-- Edge-aware right steps contain their whole real interpolated prefix. -/
theorem real_prefix_of_rightSteps
    (κ : TwoEndedCut) (f : ℤ → Point) (n : ℕ)
    (hlast : pointToReal (f (n : ℤ)) ∈ RealClosedRight κ)
    (hsteps : ∀ u, u < n →
      κ.RightStep (f (u : ℤ)) (f ((u + 1 : ℕ) : ℤ))) :
    gridInterpolation f '' Set.Icc (0 : ℝ) (n : ℝ) ⊆ RealClosedRight κ := by
  rintro _ ⟨t, ht, rfl⟩
  by_cases htn : t = (n : ℝ)
  · rw [htn]
    have heval : gridInterpolation f (n : ℝ) = pointToReal (f (n : ℤ)) := by
      simpa only [Int.cast_natCast] using realCase_grid_at_int f (n : ℤ)
    rw [heval]
    exact hlast
  · have htlt : t < (n : ℝ) := lt_of_le_of_ne ht.2 htn
    have hfloor : 0 ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa using ht.1)
    let u : ℕ := ⌊t⌋.toNat
    have hu : (u : ℤ) = ⌊t⌋ := by dsimp [u]; omega
    have huReal : (u : ℝ) = (⌊t⌋ : ℝ) := by exact_mod_cast hu
    have hun : u < n := by
      have hlt : (u : ℝ) < (n : ℝ) := by
        rw [huReal]
        exact (Int.floor_le t).trans_lt htlt
      exact_mod_cast hlt
    obtain ⟨e, he, hR⟩ := hsteps u hun
    have he' : e.Traverses (f ⌊t⌋) (f (⌊t⌋ + 1)) := by
      simpa only [Nat.cast_add, Nat.cast_one, hu] using he
    apply rightEdge_real_segment κ e hR
    have hp := gridInterpolation_mem_piece f t
    rwa [unitEdge_segment_eq_of_traverses e he'] at hp

/-- A strict-right endpoint of a unit edge gives a whole strict-right real germ. -/
theorem real_unitStep_strictRight_germ
    (κ : TwoEndedCut) {p q : Point}
    (hpq : UnitStep p q)
    (hq : pointToReal q ∈ RealStrictRight κ) :
    ∀ t : ℝ, 0 < t → t < 1 →
      AffineMap.lineMap (pointToReal p) (pointToReal q) t ∈
        RealStrictRight κ := by
  have hqr : κ.StrictRight q :=
    (strictRight_realPoint_iff κ).mpr hq
  obtain ⟨E, hE⟩ := UnitEdge.exists_traverses hpq
  have hnc : ¬κ.isCutEdge E := by
    intro hc
    exact hqr.1 (κ.onCut_of_cutEdge hE hc).2
  have hR : κ.RightCell E.flankHi := by
    unfold TwoEndedCut.RightCell
    rw [(κ.flank_parity_of_offcut hE hqr.1).2.1]
    exact hqr.2
  exact appendixB_noncut_traversedEdge_strictRight κ E hE hnc hR

/-- The real reading of corner_right, including the full open segment and
the Definition-14 turn into the strict right shore. -/
theorem real_corner_right
    (κ σ : TwoEndedCut) {U V : ℤ}
    (hX : pointToReal (κ.cutPt U) = pointToReal (σ.cutPt V))
    (hoff : pointToReal (κ.cutPt (U + 1)) ∉ realCarrier σ)
    (hcase :
      (pointToReal (σ.cutPt (V + 1)) ∈ RealStrictLeft κ ∧
        (pointToReal (σ.cutPt (V - 1)) =
            pointToReal (κ.cutPt (U - 1)) ∨
          pointToReal (σ.cutPt (V - 1)) ∈ RealStrictRight κ)) ∨
      (pointToReal (σ.cutPt (V + 1)) =
          pointToReal (κ.cutPt (U - 1)) ∧
        pointToReal (σ.cutPt (V - 1)) ∈ RealStrictRight κ)) :
    pointToReal (κ.cutPt (U + 1)) ∈ RealStrictRight σ ∧
      (∀ t : ℝ, 0 < t → t < 1 →
        AffineMap.lineMap
          (pointToReal (κ.cutPt U))
          (pointToReal (κ.cutPt (U + 1))) t ∈
            RealStrictRight σ) ∧
      TurnsFromInto
        (gridInterpolation σ.cutPt) (gridInterpolation κ.cutPt)
        (RealStrictRight σ) (U : ℝ) (V : ℝ) := by
  have hX' : κ.cutPt U = σ.cutPt V := pointToReal_injective hX
  have hoff' : ¬σ.OnCut (κ.cutPt (U + 1)) := by
    intro hon
    exact hoff ((realPoint_mem_realCarrier_iff σ _).mpr hon)
  have hcase' :
      (κ.StrictLeft (σ.cutPt (V + 1)) ∧
        (σ.cutPt (V - 1) = κ.cutPt (U - 1) ∨
          κ.StrictRight (σ.cutPt (V - 1)))) ∨
      (σ.cutPt (V + 1) = κ.cutPt (U - 1) ∧
        κ.StrictRight (σ.cutPt (V - 1))) := by
    rcases hcase with ⟨hL, hin⟩ | ⟨hback, hR⟩
    · refine Or.inl ⟨(strictLeft_realPoint_iff κ).mpr hL, ?_⟩
      rcases hin with he | hR
      · exact Or.inl (pointToReal_injective he)
      · exact Or.inr ((strictRight_realPoint_iff κ).mpr hR)
    · exact Or.inr ⟨pointToReal_injective hback,
        (strictRight_realPoint_iff κ).mpr hR⟩
  have hright := corner_right κ σ hX' hoff' hcase'
  have hreal : pointToReal (κ.cutPt (U + 1)) ∈ RealStrictRight σ :=
    (strictRight_realPoint_iff σ).mp hright
  have hgerm :=
    real_unitStep_strictRight_germ σ (κ.cutPt_unitStep U) hreal
  refine ⟨hreal, hgerm, ?_⟩
  apply gridInterpolation_turnsFromInto_of_germ κ.cutPt U (V : ℝ)
  · rw [realCase_grid_at_int]
    exact hX.symm
  · exact hgerm
  · intro x hx
    rcases hx with ⟨hoffx, _⟩
    rw [appendixB_range_gridInterpolation]
    exact hoffx

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label}
variable {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}

/-- The real first-left-turn setup at supplied route/source indices a,b.
It gives the entire earlier real closed-right arc, a strict-left germ, and the turn.
It does not require the far endpoint of the departing edge to be off the cut. -/
theorem real_caseTwo_setup_at_contact
    (h : IsShield S P i j k) {a b s : ℕ}
    (hb : b + 1 < (cutRoute h).length)
    (ha : j + 1 ≤ a) (hak : a ≤ k)
    (hs : s = 2 + 4 * b)
    (hcontact :
      pointToReal
          (scale4Position
            ((route h)[b]'(by have := rl h; omega))) =
        pointToReal (scale4Position (bv P i j a)))
    (hearly : ∀ u, u < s →
      (dlt h).RightStep
        ((rho h).cutPt (u : ℤ))
        ((rho h).cutPt ((u + 1 : ℕ) : ℤ)))
    (hbad : ¬(dlt h).RightStep
      ((rho h).cutPt (s : ℤ))
      ((rho h).cutPt ((s + 1 : ℕ) : ℤ))) :
    (∀ u, u ≤ s →
      pointToReal ((rho h).cutPt (u : ℤ)) ∈
        RealClosedRight (dlt h)) ∧
      (gridInterpolation (rho h).cutPt '' Set.Icc (0 : ℝ) (s : ℝ) ⊆
        RealClosedRight (dlt h)) ∧
      (∀ t : ℝ, 0 < t → t < 1 →
        AffineMap.lineMap
          (pointToReal ((rho h).cutPt (s : ℤ)))
          (pointToReal ((rho h).cutPt ((s + 1 : ℕ) : ℤ))) t ∈
            RealStrictLeft (dlt h)) ∧
      TurnsFromInto
        (gridInterpolation (dlt h).cutPt)
        (gridInterpolation (rho h).cutPt)
        (RealStrictLeft (dlt h)) (s : ℝ)
        (((4 * a - 4 * j - 2 : ℕ) : ℤ) : ℝ) := by
  have hga :
      (route h)[b]'(by have := rl h; omega) = bv P i j a :=
    scale4_inj (pointToReal_injective hcontact)
  have hzero :
      (dlt h).OnCut ((rho h).cutPt ((0 : ℕ) : ℤ)) := by
    refine ⟨((0 : ℕ) : ℤ), ?_⟩
    rw [rho_cutPt_entry h (Nat.zero_le _),
      dlt_cutPt_core h (Nat.zero_le _)]
  have hstep :
      ∀ u < s + 1,
        UnitStep
          ((rho h).cutPt (u : ℤ))
          ((rho h).cutPt ((u + 1 : ℕ) : ℤ)) := by
    intro u _
    have hu := (rho h).cutPt_unitStep (u : ℤ)
    simpa only [Nat.cast_add, Nat.cast_one] using hu
  obtain ⟨t, ht, htbad, _, hon, hprops, hcl, _⟩ :=
    (dlt h).g1_16'
      (fun u : ℕ => (rho h).cutPt (u : ℤ)) (s + 1)
      hstep hzero ⟨s, Nat.lt_succ_self s, hbad⟩
  have hts : t = s := by
    by_contra hne
    have hlt : t < s := by omega
    exact htbad (hearly t hlt)
  subst t
  obtain ⟨E, hE⟩ := UnitEdge.exists_traverses
    (hstep s (Nat.lt_succ_self s))
  obtain ⟨hnc, _, hleft⟩ := hprops E hE
  have hgerm :
      ∀ t : ℝ, 0 < t → t < 1 →
        AffineMap.lineMap
          (pointToReal ((rho h).cutPt (s : ℤ)))
          (pointToReal ((rho h).cutPt ((s + 1 : ℕ) : ℤ))) t ∈
            RealStrictLeft (dlt h) :=
    appendixB_noncut_traversedEdge_strictLeft
      (dlt h) E hE hnc hleft
  have hrho :
      (rho h).cutPt (s : ℤ) = scale4Position (bv P i j a) := by
    rw [hs]
    have he := rho_bond h hb (σ := 0) (by norm_num)
    simpa only [Nat.add_zero, segPt_zero, hga] using he
  have hdlt := (dlt_cutPt_vertex h ha hak).1
  have hcurveContact :
      gridInterpolation (dlt h).cutPt
          ((((4 * a - 4 * j - 2 : ℕ) : ℤ) : ℝ)) =
        pointToReal ((rho h).cutPt (s : ℤ)) := by
    rw [realCase_grid_at_int, hdlt, hrho]
  refine ⟨fun u hu =>
    (closedRight_realPoint_iff (dlt h)).mp (hcl u hu),
    real_prefix_of_rightSteps (dlt h) (rho h).cutPt s
      ((closedRight_realPoint_iff (dlt h)).mp (hcl s le_rfl)) hearly,
    hgerm, ?_⟩
  have hturn :=
    gridInterpolation_turnsFromInto_of_germ
      (rho h).cutPt (s : ℤ)
      ((((4 * a - 4 * j - 2 : ℕ) : ℤ) : ℝ))
      hcurveContact
      (fun t ht htone => by
        simpa only [Nat.cast_add, Nat.cast_one] using hgerm t ht htone)
      (by
        intro x hx
        rcases hx with ⟨hoff, _⟩
        rw [appendixB_range_gridInterpolation]
        exact hoff)
  simpa only [Int.cast_natCast] using hturn

/-- The real contact/side version of the lattice first-departure exclusion. -/
theorem real_caseTwo_setup_impossible
    (h : IsShield S P i j k) (hjk : j < k) {b a : ℕ}
    (hb : b + 1 < (cutRoute h).length)
    (ha : j + 1 ≤ a) (hak : a ≤ k)
    (hcontact :
      pointToReal
          (scale4Position
            ((route h)[b]'(by have := rl h; omega))) =
        pointToReal (scale4Position (bv P i j a)))
    (hnotcut : ∀ K : ℤ,
      pointToReal ((rho h).cutPt ((2 + 4 * b : ℕ) : ℤ)) =
          pointToReal ((dlt h).cutPt K) →
      (pointToReal ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) + 1)) =
          pointToReal ((dlt h).cutPt (K + 1)) ∨
        pointToReal ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) + 1)) =
          pointToReal ((dlt h).cutPt (K - 1))) → False)
    (hclosed : ∀ u ≤ 2 + 4 * b,
      pointToReal ((rho h).cutPt (u : ℤ)) ∈
        RealClosedRight (dlt h))
    (hleft :
      pointToReal ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) + 1)) ∉
          realCarrier (dlt h) →
        pointToReal ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) + 1)) ∈
          RealStrictLeft (dlt h)) : False := by
  apply lattice_false h hjk hb
    (scale4_inj (pointToReal_injective hcontact)) ha hak
  · intro K hK hnext
    apply hnotcut K (congrArg pointToReal hK)
    rcases hnext with he | he
    · exact Or.inl (congrArg pointToReal he)
    · exact Or.inr (congrArg pointToReal he)
  · intro u hu
    exact (closedRight_realPoint_iff (dlt h)).mpr (hclosed u hu)
  · intro hoff
    apply (strictLeft_realPoint_iff (dlt h)).mpr
    apply hleft
    intro hmem
    exact hoff ((realPoint_mem_realCarrier_iff (dlt h) _).mp hmem)

/-- Real first-departure exclusion inside a bond, from nonlattice_false. -/
theorem real_nonlattice_firstDeparture_false
    (h : IsShield S P i j k) (hjk : j < k) {b σ u : ℕ}
    (hb : b + 1 < (cutRoute h).length)
    (hσpos : 0 < σ) (hσlt : σ < 4)
    (hu : 2 ≤ u) (huk : u ≤ 4 * (k - j))
    (hcontact :
      pointToReal ((rho h).cutPt ((2 + 4 * b + σ : ℕ) : ℤ)) =
        pointToReal ((dlt h).cutPt (u : ℤ)))
    (hnotcut : ∀ K : ℤ,
      pointToReal ((rho h).cutPt ((2 + 4 * b + σ : ℕ) : ℤ)) =
          pointToReal ((dlt h).cutPt K) →
      (pointToReal ((rho h).cutPt (((2 + 4 * b + σ : ℕ) : ℤ) + 1)) =
          pointToReal ((dlt h).cutPt (K + 1)) ∨
        pointToReal ((rho h).cutPt (((2 + 4 * b + σ : ℕ) : ℤ) + 1)) =
          pointToReal ((dlt h).cutPt (K - 1))) → False)
    (hleft :
      pointToReal ((rho h).cutPt (((2 + 4 * b + σ : ℕ) : ℤ) + 1)) ∉
          realCarrier (dlt h) →
        pointToReal ((rho h).cutPt (((2 + 4 * b + σ : ℕ) : ℤ) + 1)) ∈
          RealStrictLeft (dlt h)) : False := by
  apply nonlattice_false h hjk hb hσpos hσlt hu huk
    (pointToReal_injective hcontact)
  · intro K hK hnext
    apply hnotcut K (congrArg pointToReal hK)
    rcases hnext with he | he
    · exact Or.inl (congrArg pointToReal he)
    · exact Or.inr (congrArg pointToReal he)
  · intro hoff
    apply (strictLeft_realPoint_iff (dlt h)).mpr
    apply hleft
    intro hmem
    exact hoff ((realPoint_mem_realCarrier_iff (dlt h) _).mp hmem)

/-- The reversed terminal bond is impossible in the closed-right prefix. -/
theorem real_reversed_terminalBond_false
    (h : IsShield S P i j k) (hjk : j < k) {b : ℕ}
    (hb : b + 1 < (cutRoute h).length)
    (hstart :
      pointToReal
          (scale4Position
            ((route h)[b]'(by have := rl h; omega))) =
        pointToReal (scale4Position (bv P i j (k + 1))))
    (hfinish :
      pointToReal
          (scale4Position
            ((route h)[b + 1]'(by have := rl h; omega))) =
        pointToReal (scale4Position (bv P i j k)))
    (hclosed :
      pointToReal ((rho h).cutPt ((2 + 4 * b + 1 : ℕ) : ℤ)) ∈
        RealClosedRight (dlt h)) : False :=
  rb_false h hjk hb
    (scale4_inj (pointToReal_injective hstart))
    (scale4_inj (pointToReal_injective hfinish))
    ((closedRight_realPoint_iff (dlt h)).mpr hclosed)

/-- S50 repair: a fully tracked backward source bond cannot precede the first departure. -/
theorem real_reverseTracking_false
    (h : IsShield S P i j k) (hjk : j < k) {b c : ℕ}
    (hb : b + 1 < (cutRoute h).length)
    (hstart :
      pointToReal
          (scale4Position
            ((route h)[b]'(by have := rl h; omega))) =
        pointToReal (scale4Position (bv P i j c)))
    (hfinish :
      pointToReal
          (scale4Position
            ((route h)[b + 1]'(by have := rl h; omega))) =
        pointToReal (scale4Position (bv P i j (c - 1))))
    (hc : j + 2 ≤ c) (hck : c ≤ k)
    (hclosed : ∀ u ≤ 2 + 4 * b,
      pointToReal ((rho h).cutPt (u : ℤ)) ∈
        RealClosedRight (dlt h)) : False :=
  s4_false h hjk b c hb
    (scale4_inj (pointToReal_injective hstart))
    (scale4_inj (pointToReal_injective hfinish))
    hc hck
    (fun u hu => (closedRight_realPoint_iff (dlt h)).mpr (hclosed u hu))

/-- The real strict-right excursion exclusion, including all first contacts. -/
theorem real_caseTwo_excursion_false
    (h : IsShield S P i j k) {b c : ℕ}
    (hb : b < (cutRoute h).length)
    (hc : j + 1 ≤ c) (hck : c ≤ k)
    (hcontact :
      pointToReal
          (scale4Position
            ((route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le))) =
        pointToReal (scale4Position (bv P i j c)))
    (hright :
      pointToReal (Bpt P i j (4 * c + 1)) ∈
        RealStrictRight (rho h)) : False :=
  excursion_false h hb hc hck
    (scale4_inj (pointToReal_injective hcontact))
    ((strictRight_realPoint_iff (rho h)).mpr hright)

/-- Real no return with the full return hypotheses.
ret_false handles forward/backward returns and the DEG terminal possibility. -/
theorem real_caseTwo_no_return
    (h : IsShield S P i j k) {b a' c c' : ℕ}
    (hb : b < (cutRoute h).length)
    (ha' : a' < (route h).length)
    (hab : a' ≠ b)
    (ha'c : a' < (cutRoute h).length ∨ b < a')
    (hc : j + 1 ≤ c) (hcc : c < c') (hck : c' ≤ k)
    (hstart :
      pointToReal
          (scale4Position
            ((route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le))) =
        pointToReal (scale4Position (bv P i j c)))
    (hfinish :
      pointToReal (scale4Position ((route h)[a']'ha')) =
        pointToReal (scale4Position (bv P i j c')))
    (hright : ∀ t, 4 * c < t → t < 4 * c' →
      pointToReal (Bpt P i j t) ∈ RealStrictRight (rho h))
    (hend :
      pointToReal (Bpt P i j (4 * c')) ∈ RealStrictRight (rho h) ∨
      pointToReal (Bpt P i j (4 * c')) ∈ realCarrier (rho h)) :
    False := by
  apply ret_false h hb ha' hab ha'c hc hcc hck
    (scale4_inj (pointToReal_injective hstart))
    (scale4_inj (pointToReal_injective hfinish))
  · intro t ht ht'
    exact (strictRight_realPoint_iff (rho h)).mpr (hright t ht ht')
  · rcases hend with hR | hC
    · exact Or.inl ((strictRight_realPoint_iff (rho h)).mpr hR)
    · exact Or.inr ((realPoint_mem_realCarrier_iff (rho h) _).mp hC)

/-- The translated source interpolation; its restriction to
[4*(j+1),4*k] is the finite moved-back suffix. -/
noncomputable def realBackSourceCurve (h : IsShield S P i j k) :
    ℝ → Plane :=
  gridInterpolation (fun z : ℤ => Bpt P i j z.toNat)

theorem realBackSourceCurve_continuous (h : IsShield S P i j k) :
    Continuous (realBackSourceCurve h) :=
  gridInterpolation_continuous _

theorem realBackSourceCurve_nat (h : IsShield S P i j k) (n : ℕ) :
    realBackSourceCurve h (n : ℝ) = pointToReal (Bpt P i j n) := by
  simpa [realBackSourceCurve] using
    realCase_grid_at_int (fun z : ℤ => Bpt P i j z.toNat) (n : ℤ)

/-- Continuous no return: the whole intervening real source arc lies in
rho's strict right shore. Sampling it supplies the existing return theorem. -/
theorem real_caseTwo_no_return_curve
    (h : IsShield S P i j k) {b a' c c' : ℕ}
    (hb : b < (cutRoute h).length)
    (ha' : a' < (route h).length)
    (hab : a' ≠ b)
    (ha'c : a' < (cutRoute h).length ∨ b < a')
    (hc : j + 1 ≤ c) (hcc : c < c') (hck : c' ≤ k)
    (hstart :
      pointToReal
          (scale4Position
            ((route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le))) =
        pointToReal (scale4Position (bv P i j c)))
    (hfinish :
      pointToReal (scale4Position ((route h)[a']'ha')) =
        pointToReal (scale4Position (bv P i j c')))
    (hright : ∀ t : ℝ, ((4 * c : ℕ) : ℝ) < t →
      t < ((4 * c' : ℕ) : ℝ) →
        realBackSourceCurve h t ∈ RealStrictRight (rho h))
    (hend :
      realBackSourceCurve h ((4 * c' : ℕ) : ℝ) ∈ RealStrictRight (rho h) ∨
      realBackSourceCurve h ((4 * c' : ℕ) : ℝ) ∈ realCarrier (rho h)) :
    False := by
  apply real_caseTwo_no_return h hb ha' hab ha'c hc hcc hck hstart hfinish
  · intro n hn hn'
    rw [← realBackSourceCurve_nat h n]
    exact hright (n : ℝ) (by exact_mod_cast hn) (by exact_mod_cast hn')
  · simpa only [realBackSourceCurve_nat] using hend

end Route


namespace Route

open Geometry.RealPlane

section CaseTwoSuffix

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}

/-- The finite moved-back suffix enters rho's strict right side at a Case-2
corner. The bound a < k excludes the terminal half connector. -/
theorem real_caseTwo_suffix_germ
    (h : IsShield S P i j k) {a b : ℕ}
    (ha : j + 1 ≤ a) (hak : a < k)
    (hX :
      pointToReal
          ((dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ))) =
        pointToReal
          ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ))))
    (hoff :
      pointToReal (Bpt P i j (4 * a + 1)) ∉
        realCarrier (rho h))
    (hcase :
      (pointToReal
          ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) + 1)) ∈
            RealStrictLeft (dlt h) ∧
        (pointToReal
            ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) - 1)) =
              pointToReal
                ((dlt h).cutPt
                  (((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1)) ∨
          pointToReal
            ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) - 1)) ∈
              RealStrictRight (dlt h))) ∨
      (pointToReal
          ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) + 1)) =
            pointToReal
              ((dlt h).cutPt
                (((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1)) ∧
        pointToReal
          ((rho h).cutPt (((2 + 4 * b : ℕ) : ℤ) - 1)) ∈
            RealStrictRight (dlt h))) :
    pointToReal (Bpt P i j (4 * a + 1)) ∈
        RealStrictRight (rho h) ∧
      (∀ t : ℝ, 0 < t → t < 1 →
        AffineMap.lineMap
          (pointToReal (Bpt P i j (4 * a)))
          (pointToReal (Bpt P i j (4 * a + 1))) t ∈
            RealStrictRight (rho h)) ∧
      ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
        realScaleFour (h.realDMiddle t + toReal (backShift P i j)) ∈
          RealStrictRight (rho h) := by
  have hlen := h.lt_len
  have hvertex :
      Bpt P i j (4 * a) = scale4Position (bv P i j a) :=
    Bpt_vertex (by omega)
  have hsegment :
      Bpt P i j (4 * a + 1) =
        segPt (bv P i j a) (bv P i j (a + 1)) 1 :=
    Bpt_seg (by omega) (by norm_num)
  have hcut := dlt_cutPt_vertex h ha hak.le
  have hcurrent :
      (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ)) =
        Bpt P i j (4 * a) :=
    hcut.1.trans hvertex.symm
  have hnext :
      (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) + 1) =
        Bpt P i j (4 * a + 1) :=
    hcut.2.1.trans hsegment.symm
  have hright :=
    real_corner_right (dlt h) (rho h)
      (U := (((4 * a - 4 * j - 2 : ℕ) : ℤ)))
      (V := (((2 + 4 * b : ℕ) : ℤ)))
      hX
      (by simpa only [hnext] using hoff)
      hcase
  have hR : pointToReal (Bpt P i j (4 * a + 1)) ∈ RealStrictRight (rho h) := by
    simpa only [hnext] using hright.1
  refine ⟨hR, ?_, real_caseTwo_suffix_enters h ha hak hR⟩
  simpa only [hcurrent, hnext] using hright.2.1

end CaseTwoSuffix
end Route

end MRW20
end Tile
