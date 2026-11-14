/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RealWorkspace
import Tile.MRW20.Dominant
import Tile.Geometry.RealPlane.AppendixB
import Tile.Geometry.RealPlane.PrintedCurves
import Mathlib.Analysis.Convex.Segment

/-!
# MRW20 Claims 3.4, 3.6, 3.7 and 3.8 in the real plane

Compiled 2026-11-10 (stage realplane, mw17-sync-check): 29 theorems, axioms propext,
Classical.choice, Quot.sound. repairs by the controller.

Coordinates are those of IsShield.realCut: the scale-four grid.
All rays below are real closed rays. Finite subpath carriers include full
real segments, and are identified with Printed.E of the original scaled
tile word, including the one-vertex case.

The proof transfers the existing discrete claims. The local bridges use
the existing unit-segment intersection and off-cut edge-interior results;
no new plane-separation theorem is needed.

Repairs: S38 chooses P_j P_i in Claim 3.4; IsDominant uses S18; Claim 3.8
reuses S19/X11 and keeps the Section 3 prefix normal form explicit.
IsShield already incorporates the visibility repairs S02/S03.
-/

namespace Tile.MRW20

open Set Topology
open Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

noncomputable section

variable {Label : Type*} [DecidableEq Label]

/-! ## Lattice samples and full real rays -/

/-- Exact lattice membership in a real closed vertical ray. -/
theorem realRay_mem_realPoint_iff (b p : Point) (d : AxisSign) :
    RealPlane.pointToReal p ∈ RealPlane.closedVerticalRay b d ↔
      p.1 = b.1 ∧ 0 ≤ d.coefficient * (p.2 - b.2) := by
  change
    ((p.1 : ℝ) = (b.1 : ℝ) ∧
      0 ≤ (d.coefficient : ℝ) * ((p.2 : ℝ) - (b.2 : ℝ))) ↔
    (p.1 = b.1 ∧ 0 ≤ d.coefficient * (p.2 - b.2))
  constructor
  · rintro ⟨hcol, hheight⟩
    exact ⟨by exact_mod_cast hcol, by exact_mod_cast hheight⟩
  · rintro ⟨hcol, hheight⟩
    exact ⟨by exact_mod_cast hcol, by exact_mod_cast hheight⟩

/-- Every real ray point lies on a unit segment whose lattice endpoints
are on the same closed ray. -/
theorem realRay_unitCover (b : Point) (d : AxisSign)
    {x : RealPlane.Plane} (hx : x ∈ RealPlane.closedVerticalRay b d) :
    ∃ p q : Point,
      UnitStep p q ∧
      x ∈ segment ℝ (RealPlane.pointToReal p) (RealPlane.pointToReal q) ∧
      RealPlane.pointToReal p ∈ RealPlane.closedVerticalRay b d ∧
      RealPlane.pointToReal q ∈ RealPlane.closedVerticalRay b d := by
  cases d with
  | negative =>
      have hy : x.2 ≤ (b.2 : ℝ) := by
        have hh := hx.2
        simp only [AxisSign.coefficient, Int.cast_neg, Int.cast_one,
          neg_one_mul] at hh
        linarith
      let z : ℤ := -⌊-x.2⌋ - 1
      have hb : z + 1 ≤ b.2 := by
        have hh : (-b.2 : ℤ) ≤ ⌊-x.2⌋ :=
          Int.le_floor.mpr (by push_cast; linarith)
        dsimp only [z]
        omega
      have hlo : (z : ℝ) ≤ x.2 := by
        have hh := Int.lt_floor_add_one (-x.2)
        dsimp only [z]
        push_cast
        linarith
      have hhi : x.2 ≤ (z : ℝ) + 1 := by
        have hh := Int.floor_le (-x.2)
        dsimp only [z]
        push_cast
        linarith
      refine ⟨(b.1, z), (b.1, z + 1), ?_, ?_, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact (RealPlane.mem_vertical_segment_iff (b.1, z) x).mpr
          ⟨hx.1, hlo, hhi⟩
      · apply (realRay_mem_realPoint_iff b (b.1, z) .negative).mpr
        refine ⟨rfl, ?_⟩
        simp only [AxisSign.coefficient, neg_one_mul]
        omega
      · apply (realRay_mem_realPoint_iff b (b.1, z + 1) .negative).mpr
        refine ⟨rfl, ?_⟩
        simp only [AxisSign.coefficient, neg_one_mul]
        omega
  | positive =>
      have hy : (b.2 : ℝ) ≤ x.2 := by
        have hh := hx.2
        simp only [AxisSign.coefficient, Int.cast_one, one_mul] at hh
        linarith
      let z : ℤ := ⌊x.2⌋
      have hb : b.2 ≤ z := Int.le_floor.mpr hy
      refine ⟨(b.1, z), (b.1, z + 1), ?_, ?_, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact (RealPlane.mem_vertical_segment_iff (b.1, z) x).mpr
          ⟨hx.1, Int.floor_le x.2, (Int.lt_floor_add_one x.2).le⟩
      · apply (realRay_mem_realPoint_iff b (b.1, z) .positive).mpr
        refine ⟨rfl, ?_⟩
        simp only [AxisSign.coefficient, one_mul]
        omega
      · apply (realRay_mem_realPoint_iff b (b.1, z + 1) .positive).mpr
        refine ⟨rfl, ?_⟩
        simp only [AxisSign.coefficient, one_mul]
        omega

/-- Transfer a common strict parity from nonbase lattice samples to all
nonbase real points. Interior labels come from an off-cut endpoint. -/
private theorem realRay_label
    (κ : TwoEndedCut) (b : Point) (d : AxisSign) (a : ZMod 2)
    (hs : ∀ p : Point,
      RealPlane.pointToReal p ∈ RealPlane.closedVerticalRay b d →
      p ≠ b → ¬κ.OnCut p ∧ κ.pointParity p = a) :
    ∀ x ∈ RealPlane.closedVerticalRay b d,
      x ≠ RealPlane.pointToReal b →
      ∃ hoff : x ∉ realCarrier κ, realParity κ ⟨x, hoff⟩ = a := by
  classical
  intro x hx hne
  obtain ⟨p, q, hpq, hseg, hpr, hqr⟩ := realRay_unitCover b d hx
  by_cases hxp : x = RealPlane.pointToReal p
  · subst x
    have hpne : p ≠ b := by
      intro heq
      exact hne (congrArg RealPlane.pointToReal heq)
    have hp := hs p hpr hpne
    have hoff : RealPlane.pointToReal p ∉ realCarrier κ := by
      intro hc
      exact hp.1 ((realPoint_mem_realCarrier_iff κ p).mp hc)
    exact ⟨hoff, (realParity_realPoint κ hp.1).trans hp.2⟩
  by_cases hxq : x = RealPlane.pointToReal q
  · subst x
    have hqne : q ≠ b := by
      intro heq
      exact hne (congrArg RealPlane.pointToReal heq)
    have hq := hs q hqr hqne
    have hoff : RealPlane.pointToReal q ∉ realCarrier κ := by
      intro hc
      exact hq.1 ((realPoint_mem_realCarrier_iff κ q).mp hc)
    exact ⟨hoff, (realParity_realPoint κ hq.1).trans hq.2⟩
  obtain ⟨e, he⟩ := UnitEdge.exists_traverses hpq
  have hf : κ.sideParity e.flankHi = a ∧ ¬κ.isCutEdge e := by
    by_cases hqb : q = b
    · have hpb : p ≠ b := by
        intro hp
        exact hpq.ne (hp.trans hqb.symm)
      have hp := hs p hpr hpb
      have hrev : e.Traverses q p := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      have hflank := κ.flank_parity_of_offcut hrev hp.1
      exact ⟨hflank.2.1.trans hp.2, hflank.2.2⟩
    · have hq := hs q hqr hqb
      have hflank := κ.flank_parity_of_offcut he hq.1
      exact ⟨hflank.2.1.trans hq.2, hflank.2.2⟩
  have hbase : x ≠ RealPlane.pointToReal e.base := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxp
    · exact hxq
  have htip : x ≠ RealPlane.pointToReal e.tip := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxq
    · exact hxp
  rw [RealPlane.unitEdge_segment_eq_of_traverses e he,
    segment_eq_image_lineMap] at hseg
  obtain ⟨t, ht, rfl⟩ := hseg
  have htpos : 0 < t := by
    by_contra hnot
    have htzero : t = 0 := by linarith [ht.1]
    exact hbase (by simp only [htzero, AffineMap.lineMap_apply_zero])
  have htone : t < 1 := by
    by_contra hnot
    have hteq : t = 1 := by linarith [ht.2]
    exact htip (by simp only [hteq, AffineMap.lineMap_apply_one])
  refine ⟨RealPlane.appendixB_noncut_unitEdge_interior_off
    κ e hf.2 t htpos htone, ?_⟩
  change κ.sideParity
    (RealPlane.floorCell
      (AffineMap.lineMap
        (RealPlane.pointToReal e.base)
        (RealPlane.pointToReal e.tip) t)) = a
  rw [RealPlane.appendixB_floorCell_unitEdge_interior e t htpos htone]
  exact hf.1

theorem realRay_strictLeft
    (κ : TwoEndedCut) (b : Point) (d : AxisSign)
    (hs : ∀ p : Point,
      RealPlane.pointToReal p ∈ RealPlane.closedVerticalRay b d →
      p ≠ b → κ.StrictLeft p) :
    ∀ x ∈ RealPlane.closedVerticalRay b d,
      x ≠ RealPlane.pointToReal b → x ∈ RealStrictLeft κ := by
  intro x hx hne
  exact realRay_label κ b d κ.leftValue hs x hx hne

theorem realRay_strictRight
    (κ : TwoEndedCut) (b : Point) (d : AxisSign)
    (hs : ∀ p : Point,
      RealPlane.pointToReal p ∈ RealPlane.closedVerticalRay b d →
      p ≠ b → κ.StrictRight p) :
    ∀ x ∈ RealPlane.closedVerticalRay b d,
      x ≠ RealPlane.pointToReal b → x ∈ RealStrictRight κ := by
  intro x hx hne
  exact realRay_label κ b d (κ.leftValue + 1) hs x hx hne

/-! ## Full real finite carriers and ray intersections -/

/-- The first singleton preserves the one-vertex subpath. -/
noncomputable def finiteRealCarrier
    (f : ℕ → Point) (a b : ℕ) : Set RealPlane.Plane :=
  {realPoint (f a)} ∪
    ⋃ t : ℕ, ⋃ (_ : a ≤ t), ⋃ (_ : t < b),
      segment ℝ (realPoint (f t)) (realPoint (f (t + 1)))

/-- A unit segment meeting a lattice-based vertical ray either has both
endpoints on that ray or meets it at an endpoint. -/
theorem unitSegment_ray_cases
    {p q b : Point} {d : AxisSign} {x : RealPlane.Plane}
    (hpq : UnitStep p q)
    (hseg : x ∈ segment ℝ (realPoint p) (realPoint q))
    (hray : x ∈ RealPlane.closedVerticalRay b d) :
    (realPoint p ∈ RealPlane.closedVerticalRay b d ∧
      realPoint q ∈ RealPlane.closedVerticalRay b d) ∨
      x = realPoint p ∨ x = realPoint q := by
  obtain ⟨u, v, huv, hxuv, hu, hv⟩ := realRay_unitCover b d hray
  rcases RealPlane.unitStep_segment_intersection hpq huv hseg hxuv with
      hsame | ⟨z, hxz, hz, _⟩
  · left
    rcases hsame with ⟨hpu, hqv⟩ | ⟨hpv, hqu⟩
    · constructor
      · rw [hpu]
        exact hu
      · rw [hqv]
        exact hv
    · constructor
      · rw [hpv]
        exact hv
      · rw [hqu]
        exact hu
  · rcases hz with rfl | rfl
    · exact Or.inr (Or.inl hxz)
    · exact Or.inr (Or.inr hxz)

theorem finiteRealCarrier_mem_vertex
    (f : ℕ → Point) {a b t : ℕ} (hlo : a ≤ t) (hhi : t ≤ b) :
    realPoint (f t) ∈ finiteRealCarrier f a b := by
  by_cases hfirst : t = a
  · subst t
    exact Or.inl rfl
  · have hprev : a ≤ t - 1 := by omega
    have hlast : t - 1 < b := by omega
    have hsucc : t - 1 + 1 = t := by omega
    refine Or.inr (Set.mem_iUnion.mpr ⟨t - 1,
      Set.mem_iUnion.mpr ⟨hprev,
        Set.mem_iUnion.mpr ⟨hlast, ?_⟩⟩⟩)
    rw [hsucc]
    exact right_mem_segment ℝ _ _

/-- Transfer a discrete singleton-intersection statement to a full polyline. -/
theorem finiteRealCarrier_inter_ray_subset
    (f : ℕ → Point) (a b : ℕ) (p : Point) (d : AxisSign)
    (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → UnitStep (f t) (f (t + 1)))
    (honly : ∀ t, a ≤ t → t ≤ b →
      realPoint (f t) ∈ RealPlane.closedVerticalRay p d → f t = p) :
    RealPlane.closedVerticalRay p d ∩ finiteRealCarrier f a b ⊆
      {realPoint p} := by
  rintro x ⟨hray, htrace⟩
  rcases htrace with hfirst | hedge
  · have hx : x = realPoint (f a) := Set.mem_singleton_iff.mp hfirst
    have he : f a = p := honly a le_rfl hab (hx ▸ hray)
    exact Set.mem_singleton_iff.mpr (hx.trans (congrArg realPoint he))
  · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hedge
    obtain ⟨hlo, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hhi, hseg⟩ := Set.mem_iUnion.mp ht
    have hunit := hstep t hlo hhi
    rcases unitSegment_ray_cases hunit hseg hray with hboth | hleft | hright
    · have he : f t = p := honly t hlo hhi.le hboth.1
      have he' : f (t + 1) = p :=
        honly (t + 1) (by omega) (by omega) hboth.2
      exact (hunit.ne (he.trans he'.symm)).elim
    · have he : f t = p := honly t hlo hhi.le (hleft ▸ hray)
      exact Set.mem_singleton_iff.mpr
        (hleft.trans (congrArg realPoint he))
    · have he : f (t + 1) = p :=
        honly (t + 1) (by omega) (by omega) (hright ▸ hray)
      exact Set.mem_singleton_iff.mpr
        (hright.trans (congrArg realPoint he))

theorem finiteRealCarrier_disjoint_ray
    (f : ℕ → Point) (a b : ℕ) (p : Point) (d : AxisSign)
    (hab : a ≤ b)
    (hstep : ∀ t, a ≤ t → t < b → UnitStep (f t) (f (t + 1)))
    (hoff : ∀ t, a ≤ t → t ≤ b →
      realPoint (f t) ∉ RealPlane.closedVerticalRay p d) :
    Disjoint (RealPlane.closedVerticalRay p d) (finiteRealCarrier f a b) := by
  apply Set.disjoint_left.mpr
  rintro x hray (hfirst | hedge)
  · have hx : x = realPoint (f a) := Set.mem_singleton_iff.mp hfirst
    exact hoff a le_rfl hab (hx ▸ hray)
  · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hedge
    obtain ⟨hlo, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨hhi, hseg⟩ := Set.mem_iUnion.mp ht
    rcases unitSegment_ray_cases (hstep t hlo hhi) hseg hray with
        hboth | hleft | hright
    · exact hoff t hlo hhi.le hboth.1
    · exact hoff t hlo hhi.le (hleft ▸ hray)
    · exact hoff (t + 1) (by omega) (by omega) (hright ▸ hray)

/-- The finite word of vertices after f a, with n consecutive steps. -/
def finitePointTail (f : ℕ → Point) (a : ℕ) : ℕ → List Point
  | 0 => []
  | n + 1 => f (a + 1) :: finitePointTail f (a + 1) n

/-- Integer-grid realization agrees with the Position-based real realization. -/
theorem realPoint_eq_toReal_toPosition (p : Point) :
    realPoint p = RealPlane.toReal p.toPosition := by
  change RealPlane.pointToReal p = RealPlane.toReal p.toPosition
  simpa only [ofPosition_toPosition] using
    RealPlane.pointToReal_ofPosition p.toPosition

/-- Uniform cons equation, including the two-vertex case. -/
theorem finitePolyCarrier_cons (a b : RealPlane.Plane)
    (rest : List RealPlane.Plane) :
    RealPlane.polyCarrier a (b :: rest) =
      segment ℝ a b ∪ RealPlane.polyCarrier b rest := by
  cases rest with
  | nil =>
      change segment ℝ a b = segment ℝ a b ∪ {b}
      ext x
      constructor
      · intro hx
        exact Or.inl hx
      · rintro (hx | hx)
        · exact hx
        · have hxb : x = b := hx
          subst x
          exact right_mem_segment ℝ _ _
  | cons c rest => rfl

/-- Full real carrier of a finite word, including the singleton case. -/
theorem finiteRealCarrier_eq_polyCarrier (f : ℕ → Point) (a n : ℕ) :
    finiteRealCarrier f a (a + n) =
      RealPlane.polyCarrier (realPoint (f a))
        ((finitePointTail f a n).map realPoint) := by
  induction n generalizing a with
  | zero =>
      change finiteRealCarrier f a a = {realPoint (f a)}
      ext x
      simp only [finiteRealCarrier, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion]
      constructor
      · rintro (hx | ⟨t, hat, hta, _⟩)
        · exact hx
        · omega
      · exact Or.inl
  | succ n ih =>
      change finiteRealCarrier f a (a + (n + 1)) =
        RealPlane.polyCarrier (realPoint (f a))
          (realPoint (f (a + 1)) ::
            (finitePointTail f (a + 1) n).map realPoint)
      rw [finitePolyCarrier_cons, ← ih (a + 1)]
      ext x
      simp only [finiteRealCarrier, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion]
      constructor
      · rintro (rfl | ⟨t, hat, htb, hx⟩)
        · exact Or.inl (left_mem_segment ℝ _ _)
        · by_cases ht : t = a
          · subst t
            exact Or.inl hx
          · exact Or.inr (Or.inr ⟨t, by omega, by omega, hx⟩)
      · rintro (hx | (rfl | ⟨t, hat, htb, hx⟩))
        · exact Or.inr ⟨a, le_rfl, by omega, hx⟩
        · exact Or.inr ⟨a, le_rfl, by omega, right_mem_segment ℝ _ _⟩
        · exact Or.inr ⟨t, by omega, by omega, hx⟩

/-- The finite real carrier is the image of the existing printed-clock E
applied to the same finite microgrid word. -/
theorem finiteRealCarrier_eq_printedE (f : ℕ → Point) {a b : ℕ}
    (hab : a ≤ b) :
    finiteRealCarrier f a b =
      RealPlane.Printed.E (f a).toPosition
        ((finitePointTail f a (b - a)).map Point.toPosition) ''
          Set.Icc (0 : ℝ) 1 := by
  rw [RealPlane.Printed.E_image, RealPlane.range_canonicalEmbedding]
  simp only [List.map_map, Function.comp_def,
    ← realPoint_eq_toReal_toPosition]
  have hb : a + (b - a) = b := by omega
  simpa only [hb] using finiteRealCarrier_eq_polyCarrier f a (b - a)

/-! ## Carrier fidelity under fourfold subdivision -/

private theorem realQuarter_cover {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ l : ℕ, l < 4 ∧
      (l : ℝ) / 4 ≤ r ∧ r ≤ ((l + 1 : ℕ) : ℝ) / 4 := by
  classical
  rcases hr with ⟨hzero, hone⟩
  by_cases hfirst : r ≤ (1 : ℝ) / 4
  · refine ⟨0, by omega, ?_, ?_⟩ <;> norm_num at * <;> linarith
  by_cases hsecond : r ≤ (2 : ℝ) / 4
  · refine ⟨1, by omega, ?_, ?_⟩ <;> norm_num at * <;> linarith
  by_cases hthird : r ≤ (3 : ℝ) / 4
  · refine ⟨2, by omega, ?_, ?_⟩ <;> norm_num at * <;> linarith
  · refine ⟨3, by omega, ?_, ?_⟩ <;> norm_num at * <;> linarith

private theorem realSegment_four (A B : RealPlane.Plane) :
    segment ℝ A B =
      ⋃ l : ℕ, ⋃ (_ : l < 4),
        segment ℝ
          (AffineMap.lineMap A B ((l : ℝ) / 4))
          (AffineMap.lineMap A B (((l + 1 : ℕ) : ℝ) / 4)) := by
  let F : ℝ →ᵃ[ℝ] RealPlane.Plane := AffineMap.lineMap A B
  have hpiece (l : ℕ) :
      segment ℝ
          (F ((l : ℝ) / 4))
          (F (((l + 1 : ℕ) : ℝ) / 4)) =
        F '' Set.Icc ((l : ℝ) / 4) (((l + 1 : ℕ) : ℝ) / 4) := by
    calc
      segment ℝ
          (F ((l : ℝ) / 4))
          (F (((l + 1 : ℕ) : ℝ) / 4)) =
          F '' segment ℝ ((l : ℝ) / 4)
            (((l + 1 : ℕ) : ℝ) / 4) :=
        (image_segment ℝ F _ _).symm
      _ = F '' Set.Icc ((l : ℝ) / 4)
          (((l + 1 : ℕ) : ℝ) / 4) := by
        rw [segment_eq_Icc (by push_cast <;> linarith)]
  rw [segment_eq_image_lineMap ℝ A B]
  ext x
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨l, hl, hlo, hhi⟩ := realQuarter_cover hr
    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hl, ?_⟩⟩
    change F r ∈ segment ℝ
      (F ((l : ℝ) / 4)) (F (((l + 1 : ℕ) : ℝ) / 4))
    rw [hpiece l]
    exact ⟨r, ⟨hlo, hhi⟩, rfl⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨l, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hl, hx⟩
    change x ∈ segment ℝ
      (F ((l : ℝ) / 4)) (F (((l + 1 : ℕ) : ℝ) / 4)) at hx
    rw [hpiece l] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hlower : (0 : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast (Nat.zero_le l)
    have hupper : ((l + 1 : ℕ) : ℝ) ≤ 4 := by
      exact_mod_cast (show l + 1 ≤ 4 by omega)
    refine ⟨r, ⟨?_, ?_⟩, rfl⟩
    · linarith [hr.1]
    · linarith [hr.2]

/-- Existing micro-points are affine quarter-points of the tile bond. -/
private theorem realPoint_segPt_lineMap
    (A B : Position 2) (l : ℕ) :
    realPoint (segPt A B l) =
      AffineMap.lineMap
        (realPoint (scale4Position A))
        (realPoint (scale4Position B)) ((l : ℝ) / 4) := by
  apply Prod.ext <;>
    simp only [realPoint, RealPlane.pointToReal, segPt, scale4Position,
      AffineMap.fst_lineMap, AffineMap.snd_lineMap,
      AffineMap.lineMap_apply_ring] <;>
    push_cast <;> ring

private theorem realTileSegment_four (A B : Position 2) :
    segment ℝ
        (realPoint (scale4Position A))
        (realPoint (scale4Position B)) =
      ⋃ l : ℕ, ⋃ (_ : l < 4),
        segment ℝ (realPoint (segPt A B l))
          (realPoint (segPt A B (l + 1))) := by
  simpa only [realPoint_segPt_lineMap] using
    realSegment_four
      (realPoint (scale4Position A))
      (realPoint (scale4Position B))

/-- Grouping four micro-edges gives exactly the original scaled tile carrier. -/
theorem finiteRealCarrier_embPt_eq_tileCarrier
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) {a b : ℕ}
    (hab : a ≤ b) (hb : b + 1 < P.nodes.length) :
    finiteRealCarrier (embPt P) (4 * a) (4 * b) =
      finiteRealCarrier
        (fun n => scale4Position (pathPos P n)) a b := by
  have hstart :
      embPt P (4 * a) = scale4Position (pathPos P a) :=
    embPt_tile P (n := a) (by omega)
  ext x
  simp only [finiteRealCarrier, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_iUnion]
  constructor
  · rintro (hx | ⟨t, htlo, hthi, hx⟩)
    · exact Or.inl (by simpa only [hstart] using hx)
    · let c : ℕ := t / 4
      let l : ℕ := t % 4
      have hca : a ≤ c := by dsimp [c]; omega
      have hcb : c < b := by dsimp [c]; omega
      have hl : l < 4 := by dsimp [l]; omega
      have ht : 4 * c + l = t := by dsimp [c, l]; omega
      have htNext : t + 1 = 4 * c + (l + 1) := by omega
      have hclen : c + 1 < P.nodes.length := by omega
      have hp :
          embPt P t =
            segPt (pathPos P c) (pathPos P (c + 1)) l := by
        rw [← ht]
        exact embPt_bond P (c := c) hclen (l := l) (by omega)
      have hq :
          embPt P (t + 1) =
            segPt (pathPos P c) (pathPos P (c + 1)) (l + 1) := by
        rw [htNext]
        exact embPt_bond P (c := c) hclen (l := l + 1) (by omega)
      rw [hp, hq] at hx
      refine Or.inr ⟨c, hca, hcb, ?_⟩
      rw [realTileSegment_four]
      exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hl, hx⟩⟩
  · rintro (hx | ⟨c, hca, hcb, hx⟩)
    · exact Or.inl (by simpa only [hstart] using hx)
    · rw [realTileSegment_four] at hx
      rcases Set.mem_iUnion.mp hx with ⟨l, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hl, hx⟩
      refine Or.inr ⟨4 * c + l, by omega, by omega, ?_⟩
      have hclen : c + 1 < P.nodes.length := by omega
      have hnext : 4 * c + l + 1 = 4 * c + (l + 1) := by omega
      rw [hnext,
        embPt_bond P (c := c) hclen (l := l) (by omega),
        embPt_bond P (c := c) hclen (l := l + 1) (by omega)]
      exact hx

/-- The real micro-carrier is Printed.E's image for the original scaled tile word. -/
theorem finiteRealCarrier_embPt_eq_printedTileE
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) {a b : ℕ}
    (hab : a ≤ b) (hb : b + 1 < P.nodes.length) :
    finiteRealCarrier (embPt P) (4 * a) (4 * b) =
      RealPlane.Printed.E
        (scale4Position (pathPos P a)).toPosition
        ((finitePointTail
          (fun n => scale4Position (pathPos P n)) a (b - a)).map
            Point.toPosition) '' Set.Icc (0 : ℝ) 1 := by
  exact (finiteRealCarrier_embPt_eq_tileCarrier P hab hb).trans
    (finiteRealCarrier_eq_printedE
      (fun n => scale4Position (pathPos P n)) hab)

/-! ## The paper's rays and the real subpath carrier -/

section RaysAndSubpaths

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The closed north ray l^k + P_j P_i. The sign is the displayed S38 sign. -/
def realShieldRay (P : TypedPath 2 law) (i j k : ℕ) : Set RealPlane.Plane :=
  RealPlane.closedVerticalRay (shieldBase P i j k) AxisSign.positive

/-- The full real carrier of the subpath, initially using its micro-subdivision. -/
def realSubpath (P : TypedPath 2 law) (a b : ℕ) : Set RealPlane.Plane :=
  finiteRealCarrier (embPt P) (4 * a) (4 * b)

theorem realSubpath_eq_printedMicroE (P : TypedPath 2 law)
    {a b : ℕ} (hab : a ≤ b) :
    realSubpath P a b =
      RealPlane.Printed.E (embPt P (4 * a)).toPosition
        ((finitePointTail (embPt P) (4 * a) (4 * b - 4 * a)).map
          Point.toPosition) '' Set.Icc (0 : ℝ) 1 :=
  finiteRealCarrier_eq_printedE (embPt P) (by omega)

/-- The subpath carrier is the real image of the original scaled tile word. -/
theorem realSubpath_eq_printedTileE (P : TypedPath 2 law)
    {a b : ℕ} (hab : a ≤ b) (hb : b + 1 < P.nodes.length) :
    realSubpath P a b =
      RealPlane.Printed.E
        (scale4Position (pathPos P a)).toPosition
        ((finitePointTail
          (fun n => scale4Position (pathPos P n)) a (b - a)).map
            Point.toPosition) '' Set.Icc (0 : ℝ) 1 :=
  finiteRealCarrier_embPt_eq_printedTileE P hab hb

/-- Base of L_m + n P_iP_j, in scale-four coordinates. -/
def domRayShiftBase (P : TypedPath 2 law)
    (i j m : ℕ) (n : ℤ) : Point :=
  (4 * (pathPos P m 0 + n * (pathPos P j 0 - pathPos P i 0)),
    4 * (pathPos P m 1 + n * (pathPos P j 1 - pathPos P i 1)))

def realDomRay (P : TypedPath 2 law) (m : ℕ) : Set RealPlane.Plane :=
  RealPlane.closedVerticalRay (scale4Position (pathPos P m)) .negative

def realDomRayShift (P : TypedPath 2 law)
    (i j m : ℕ) (n : ℤ) : Set RealPlane.Plane :=
  RealPlane.closedVerticalRay (domRayShiftBase P i j m n) .negative

theorem realPoint_mem_realDomRay_iff
    (P : TypedPath 2 law) (m : ℕ) (p : Point) :
    realPoint p ∈ realDomRay P m ↔ p ∈ domRay P m := by
  change RealPlane.pointToReal p ∈
      RealPlane.closedVerticalRay (scale4Position (pathPos P m)) .negative ↔
    p.1 = (scale4Position (pathPos P m)).1 ∧
      p.2 ≤ (scale4Position (pathPos P m)).2
  rw [realRay_mem_realPoint_iff]
  simp only [AxisSign.coefficient, neg_one_mul, neg_nonneg, sub_nonpos]

theorem realPoint_mem_realDomRayShift_iff
    (P : TypedPath 2 law) (i j m : ℕ) (n : ℤ) (p : Point) :
    realPoint p ∈ realDomRayShift P i j m n ↔
      p ∈ domRayShift P i j m n := by
  change RealPlane.pointToReal p ∈
      RealPlane.closedVerticalRay (domRayShiftBase P i j m n) .negative ↔
    p.1 = (domRayShiftBase P i j m n).1 ∧
      p.2 ≤ (domRayShiftBase P i j m n).2
  rw [realRay_mem_realPoint_iff]
  simp only [AxisSign.coefficient, neg_one_mul, neg_nonneg, sub_nonpos]

theorem embPt_unitStep_of_lt
    (P : TypedPath 2 law) {k t : ℕ}
    (hk : k + 1 < P.nodes.length) (ht : t < 4 * k) :
    UnitStep (embPt P t) (embPt P (t + 1)) := by
  change UnitStep
    (MicroPath.pt (microWalk (positionPath P)) t)
    (MicroPath.pt (microWalk (positionPath P)) (t + 1))
  apply MicroPath.pt_unitStep (microWalk (positionPath P))
  change t < (microWalk (positionPath P)).vertices.length - 1
  rw [microWalk_len, positionPath_length]
  omega

end RaysAndSubpaths

/-! ## Claims 3.4, 3.6, 3.7 and 3.8 -/

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k m : ℕ}

/-- Transfer the strict-left part of discrete Claim 3.4 to the entire ray. -/
theorem IsShield.realShieldRay_strictLeft
    (h : IsShield S P i j k) {x : RealPlane.Plane}
    (hx : x ∈ realShieldRay P i j k)
    (hne : x ≠ realPoint (shieldBase P i j k)) :
    x ∈ RealStrictLeft h.cut := by
  let b : Point := shieldBase P i j k
  have hs : ∀ p : Point,
      RealPlane.pointToReal p ∈
        RealPlane.closedVerticalRay b AxisSign.positive →
      p ≠ b → h.cut.StrictLeft p := by
    intro p hp hpb
    change (p.1 : ℝ) = (b.1 : ℝ) ∧
      0 ≤ (AxisSign.positive.coefficient : ℝ) *
        ((p.2 : ℝ) - (b.2 : ℝ)) at hp
    simp only [AxisSign.coefficient, Int.cast_one, one_mul] at hp
    have hcol : p.1 = b.1 := by exact_mod_cast hp.1
    have hheight : b.2 ≤ p.2 := by
      exact_mod_cast (sub_nonneg.mp hp.2)
    have hheightStrict : b.2 < p.2 := by
      by_contra hn
      apply hpb
      exact Prod.ext hcol (by omega)
    let n : ℕ := (p.2 - b.2).toNat
    have hncast : (n : ℤ) = p.2 - b.2 := by
      dsimp [n]
      omega
    have hn : 1 ≤ n := by omega
    have heq : shieldRayPt P i j k n = p := by
      apply Prod.ext
      · change b.1 = p.1
        exact hcol.symm
      · change b.2 + (n : ℤ) = p.2
        omega
    simpa only [heq] using (h.claim34 n).2.2 hn
  exact realRay_strictLeft h.cut b AxisSign.positive hs x hx hne

/-- Real Claim 3.4, with the displayed sign P_j P_i (MRW20-S38). -/
theorem IsShield.real_claim34 (h : IsShield S P i j k) :
    (realShieldRay P i j k ∩ h.realWorkspace =
      realShieldRay P i j k ∩ h.realCut) ∧
    (realShieldRay P i j k ∩ h.realCut ⊆
      {realPoint (shieldBase P i j k)}) := by
  classical
  let b : Point := shieldBase P i j k
  have hbase :
      realPoint b ∈ h.realWorkspace ↔ realPoint b ∈ h.realCut := by
    calc
      realPoint b ∈ h.realWorkspace ↔ b ∈ h.workspace :=
        (h.mem_workspace_iff_realWorkspace b).symm
      _ ↔ h.cut.ClosedRight b := h.mem_workspace b
      _ ↔ h.cut.OnCut b := by
        simpa [b, shieldRayPt] using (h.claim34 0).1
      _ ↔ realPoint b ∈ h.realCut :=
        (h.realPoint_mem_realCut_iff b).symm
  constructor
  · ext x
    constructor
    · rintro ⟨hray, hwork⟩
      refine ⟨hray, ?_⟩
      by_cases heq : x = realPoint b
      · subst x
        exact hbase.mp hwork
      · have hleft := h.realShieldRay_strictLeft hray heq
        rw [h.realWorkspace_eq_compl_realStrictLeft] at hwork
        exact (hwork hleft).elim
    · rintro ⟨hray, hcut⟩
      exact ⟨hray, h.realCut_subset_realWorkspace hcut⟩
  · intro x hx
    change x = realPoint b
    by_contra hne
    obtain ⟨hoff, _⟩ := h.realShieldRay_strictLeft hx.1 hne
    exact hoff hx.2

/-- Real Claim 3.6: one base intersection, and no intersection for any
positive integer translate. -/
theorem IsShield.real_claim36
    (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (realDomRay P m ∩ realSubpath P (i + 1) k =
      {realPoint (scale4Position (pathPos P m))}) ∧
    ∀ n : ℤ, 0 < n →
      Disjoint (realDomRayShift P i j m n) (realSubpath P (i + 1) k) := by
  have hab : 4 * (i + 1) ≤ 4 * k := by
    have := h.lt_ik
    omega
  constructor
  · apply Set.Subset.antisymm
    · exact finiteRealCarrier_inter_ray_subset
        (embPt P) (4 * (i + 1)) (4 * k)
        (scale4Position (pathPos P m)) .negative hab
        (fun t _ ht => embPt_unitStep_of_lt P h.lt_len ht)
        (fun t hlo hhi hr =>
          (h.claim36 hm).1 t hlo hhi
            ((realPoint_mem_realDomRay_iff P m (embPt P t)).mp hr))
    · rintro x hx
      have hx' : x = realPoint (scale4Position (pathPos P m)) :=
        Set.mem_singleton_iff.mp hx
      subst x
      constructor
      · exact (realPoint_mem_realDomRay_iff P m _).mpr ⟨rfl, le_rfl⟩
      · have hmt : m + 1 < P.nodes.length := by
          have := hm.eligible.hi
          have := h.lt_len
          omega
        have htile := embPt_tile P (n := m) hmt
        change realPoint (scale4Position (pathPos P m)) ∈
          finiteRealCarrier (embPt P) (4 * (i + 1)) (4 * k)
        rw [← htile]
        apply finiteRealCarrier_mem_vertex
        · have := hm.eligible.lo
          omega
        · have := hm.eligible.hi
          omega
  · intro n hn
    have hcast : (n.toNat : ℤ) = n := by omega
    have hnNat : 0 < n.toNat := by omega
    apply finiteRealCarrier_disjoint_ray
      (embPt P) (4 * (i + 1)) (4 * k)
      (domRayShiftBase P i j m n) .negative hab
      (fun t _ ht => embPt_unitStep_of_lt P h.lt_len ht)
    intro t hlo hhi hr
    have hnot : embPt P t ∉ domRayShift P i j m n := by
      simpa only [hcast] using
        ((h.claim36 hm).2 n.toNat hnNat t hlo hhi)
    exact hnot ((realPoint_mem_realDomRayShift_iff P i j m n _).mp hr)

/-- Real Claim 3.7, including strict-right membership away from the base. -/
theorem IsShield.real_claim37
    (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    realDomRay P m ⊆ h.realWorkspace ∧
      ∀ x ∈ realDomRay P m,
        x ≠ realPoint (scale4Position (pathPos P m)) →
          x ∈ RealStrictRight h.cut := by
  classical
  let b : Point := scale4Position (pathPos P m)
  have hstrict :
      ∀ x ∈ realDomRay P m,
        x ≠ realPoint b → x ∈ RealStrictRight h.cut := by
    apply realRay_strictRight h.cut b .negative
    intro p hp hne
    exact (h.claim37 hm).2 p
      ((realPoint_mem_realDomRay_iff P m p).mp hp) hne
  have hb : realPoint b ∈ h.realWorkspace :=
    (h.mem_workspace_iff_realWorkspace b).mp
      ((h.claim37 hm).1 (show b ∈ domRay P m from ⟨rfl, le_rfl⟩))
  refine ⟨?_, hstrict⟩
  intro x hx
  by_cases hxb : x = realPoint b
  · rw [hxb]
    exact hb
  · exact Or.inr (hstrict x hx hxb)

/-- The intersection formulation accompanying real Claim 3.7. -/
theorem IsShield.real_claim37_sets
    (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (realDomRay P m ∩ h.realWorkspace = realDomRay P m) ∧
    (realDomRay P m ∩ h.realCut =
      {realPoint (scale4Position (pathPos P m))}) := by
  classical
  have hmt : m + 1 < P.nodes.length := by
    have := h.lt_len
    have := hm.eligible.hi
    omega
  have hon : h.cut.OnCut (scale4Position (pathPos P m)) := by
    rw [← embPt_tile P (n := m) hmt]
    have := hm.eligible.lo
    have := hm.eligible.hi
    exact glueCut_onCut_core (by omega) (by omega)
  have hbase : realPoint (scale4Position (pathPos P m)) ∈ h.realCut :=
    (h.realPoint_mem_realCut_iff _).mpr hon
  constructor
  · apply Set.Subset.antisymm
    · exact fun _ hx => hx.1
    · exact fun _ hx => ⟨hx, (h.real_claim37 hm).1 hx⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨hray, hcut⟩
      change x = realPoint (scale4Position (pathPos P m))
      by_contra hne
      obtain ⟨hoff, _⟩ := (h.real_claim37 hm).2 x hray hne
      exact hoff hcut
    · rintro x hx
      have heq : x = realPoint (scale4Position (pathPos P m)) := hx
      subst x
      exact ⟨(realPoint_mem_realDomRay_iff P m _).mpr ⟨rfl, le_rfl⟩,
        hbase⟩

/-- Real Claim 3.8, with S19/X11's repaired proof and the Section 3 prefix
normal form. The whole dominant ray is strictly east of l^j. -/
theorem IsShield.real_claim38
    (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m)
    (hmj : j < m) :
    (∀ x ∈ realDomRay P m,
      ∀ y ∈ RealPlane.closedVerticalRay (glueMid P j) .negative,
        y.1 < x.1) ∧
    realDomRayShift P i j m (-1) ∩ realSubpath P (i + 1) k ⊆
      {realPoint (domRayShiftBase P i j m (-1))} := by
  have hdisc := h.claim38 hP hlen hm hmj
  have hab : 4 * (i + 1) ≤ 4 * k := by
    have := h.lt_ik
    omega
  constructor
  · intro x hx y hy
    obtain ⟨_, hjx, _⟩ := (gluePoints_east_iff P j).mp h.east_j
    have hcol :
        (glueMid P j).1 < (scale4Position (pathPos P m)).1 := by
      simp only [glueMid, scale4Midpoint, scale4Position]
      have heast := hdisc.1
      omega
    calc
      y.1 = ((glueMid P j).1 : ℝ) := hy.1
      _ < ((scale4Position (pathPos P m)).1 : ℝ) := by
        exact_mod_cast hcol
      _ = x.1 := hx.1.symm
  · apply finiteRealCarrier_inter_ray_subset
      (embPt P) (4 * (i + 1)) (4 * k)
      (domRayShiftBase P i j m (-1)) .negative hab
      (fun t _ ht => embPt_unitStep_of_lt P h.lt_len ht)
    intro t hlo hhi hr
    have ht := hdisc.2 t hlo hhi
      ((realPoint_mem_realDomRayShift_iff P i j m (-1) _).mp hr)
    simpa only [domRayShiftBase, neg_one_mul, sub_eq_add_neg] using ht

end

end Tile.MRW20
