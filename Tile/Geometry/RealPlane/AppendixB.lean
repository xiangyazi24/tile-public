/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.TwoEndedReal

/-!
# MRW20 Appendix B, real-plane forms

Definitions 12-14 and the final Fact of MRW20 Appendix B in real-plane language, on top of
`TwoEndedReal.lean`. Coordinates use the supplied grid's scale. Draft Pro the source analysis.
-/

namespace Tile.Geometry.RealPlane

open Set Topology
open scoped unitInterval
open Planar.TwoEndedCut.RealBridge

noncomputable section

/-! ## Definition 12 -/

/-- A horizontal or vertical segment of length one or one half. -/
def AppendixBShortStep (a b : Plane) : Prop :=
  ∃ ℓ : ℝ, (ℓ = 1 ∨ ℓ = 1 / 2) ∧
    (b = (a.1 + ℓ, a.2) ∨
     b = (a.1 - ℓ, a.2) ∨
     b = (a.1, a.2 + ℓ) ∨
     b = (a.1, a.2 - ℓ))

/-- Definition 12, allowing an increasing reparametrization.
The normalized curve enters from the south and leaves to the north. -/
def SimpleInfiniteAlmostVertical (c : ℝ → Plane) : Prop :=
  Continuous c ∧ Function.Injective c ∧
    ∃ e : ℝ ≃o ℝ, ∃ m : ℕ, ∃ v : ℕ → Plane,
      (∀ i < m, AppendixBShortStep (v i) (v (i + 1))) ∧
      (∀ t : ℝ, t ≤ 0 →
        c (e t) = ((v 0).1, (v 0).2 + t)) ∧
      (∀ i < m, ∀ t : ℝ, (i : ℝ) ≤ t → t ≤ (i : ℝ) + 1 →
        c (e t) =
          AffineMap.lineMap (v i) (v (i + 1)) (t - (i : ℝ))) ∧
      (∀ t : ℝ, (m : ℝ) ≤ t →
        c (e t) = ((v m).1, (v m).2 + (t - (m : ℝ))))

theorem appendixBShortStep_of_unitStep
    {p q : Planar.Point} (h : Planar.UnitStep p q) :
    AppendixBShortStep (pointToReal p) (pointToReal q) := by
  refine ⟨1, Or.inl rfl, ?_⟩
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl (by simp [pointToReal, hx, hy])
  · exact Or.inr (Or.inl (by simp [pointToReal, hx, hy]))
  · exact Or.inr (Or.inr (Or.inl (by simp [pointToReal, hx, hy])))
  · exact Or.inr (Or.inr (Or.inr (by simp [pointToReal, hx, hy])))

theorem appendixB_range_gridInterpolation (κ : Planar.TwoEndedCut) :
    Set.range (gridInterpolation κ.cutPt) = realCarrier κ := by
  change Set.range (gridInterpolation κ.cutPt) = gridEdgeCarrier κ.isCutEdge
  rw [range_gridInterpolation, twoEndedGridCarrier_eq_segments]

/-- Direct reuse of the realization theorem in Join.lean. -/
theorem appendixB_simpleCarrier_realization (κ : Planar.TwoEndedCut) :
    ∃ c : ℝ → Plane,
      Continuous c ∧ Function.Injective c ∧ Set.range c = realCarrier κ := by
  obtain ⟨c, hc, hinj, hrange⟩ := twoEndedPolyline_realization κ
  refine ⟨c, hc, hinj, ?_⟩
  rw [realCarrier_eq_geometricCarrier]
  simpa [geometricCarrier, coreCarrier] using hrange

theorem gridInterpolation_simpleInfiniteAlmostVertical
    (κ : Planar.TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) :
    SimpleInfiniteAlmostVertical (gridInterpolation κ.cutPt) := by
  refine ⟨gridInterpolation_continuous κ.cutPt,
    gridInterpolation_injective κ.cutPt κ.cutPt_unitStep κ.cutPt_injective,
    OrderIso.refl ℝ, κ.m, (fun i => pointToReal (κ.core.pt i)), ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact appendixBShortStep_of_unitStep
      (κ.core.pt_unitStep (show i < κ.core.len from hi))
  · intro t ht
    change gridInterpolation κ.cutPt t =
      ((κ.X0 : ℝ), (κ.y0 : ℝ) + t)
    rw [gridInterpolation_cutPt_nonpos κ t ht, hd0]
    simp [AxisSign.coefficient]
  · intro i hi t hlo hhi
    change gridInterpolation κ.cutPt t =
      AffineMap.lineMap
        (pointToReal (κ.core.pt i)) (pointToReal (κ.core.pt (i + 1)))
        (t - (i : ℝ))
    have hleft : κ.cutPt (i : ℤ) = κ.core.pt i := κ.cutPt_nat hi.le
    have hright : κ.cutPt ((i : ℤ) + 1) = κ.core.pt (i + 1) := by
      rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega]
      exact κ.cutPt_nat (Nat.succ_le_of_lt hi)
    have hpiece :=
      gridInterpolation_eq_piece κ.cutPt (i : ℤ) (t := t)
        (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    rw [hleft, hright] at hpiece
    simpa using hpiece
  · intro t ht
    change gridInterpolation κ.cutPt t =
      ((κ.X1 : ℝ), (κ.y1 : ℝ) + (t - (κ.m : ℝ)))
    rw [gridInterpolation_cutPt_ge κ t ht, hd1]
    simp [AxisSign.coefficient]

/-- Every mixed cut has the carrier of an upward Definition 12 curve.
A downward-oriented cut is reversed before it is parametrized. -/
theorem mixedCut_exists_simpleInfiniteAlmostVertical
    (κ : Planar.TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) :
    ∃ c : ℝ → Plane,
      SimpleInfiniteAlmostVertical c ∧ Set.range c = realCarrier κ := by
  have hsigns :
      (κ.d0 = .negative ∧ κ.d1 = .positive) ∨
      (κ.d0 = .positive ∧ κ.d1 = .negative) := by
    cases h0 : κ.d0 <;> cases h1 : κ.d1 <;> simp_all
  rcases hsigns with ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩
  · exact ⟨gridInterpolation κ.cutPt,
      gridInterpolation_simpleInfiniteAlmostVertical κ hd0 hd1,
      appendixB_range_gridInterpolation κ⟩
  · refine ⟨gridInterpolation κ.reverse.cutPt,
      gridInterpolation_simpleInfiniteAlmostVertical κ.reverse
        (show κ.reverse.d0 = .negative from hd1)
        (show κ.reverse.d1 = .positive from hd0), ?_⟩
    exact (appendixB_range_gridInterpolation κ.reverse).trans
      (realCarrier_reverse κ)

/-! ## Definition 13 and corrected Theorem B.3 anchors -/

/-- A real path whose entire image, including endpoints, avoids the curve. -/
def CurveJoinedAvoiding (c : ℝ → Plane) (x y : Plane) : Prop :=
  JoinedIn (Set.range c)ᶜ x y

def CurveStrictSideFrom (c : ℝ → Plane) (a : Plane) : Set Plane :=
  {x | CurveJoinedAvoiding c a x}

def CurveClosedSideFrom (c : ℝ → Plane) (a : Plane) : Set Plane :=
  Set.range c ∪ CurveStrictSideFrom c a

/-- Use a strict lower x-bound, not the printed minimum (MRW20-S28). -/
def CurveStrictLeft (c : ℝ → Plane) (xL : ℝ) : Set Plane :=
  CurveStrictSideFrom c (xL, 0)

/-- Use a strict upper x-bound, not the printed maximum (MRW20-S28). -/
def CurveStrictRight (c : ℝ → Plane) (xR : ℝ) : Set Plane :=
  CurveStrictSideFrom c (xR, 0)

def CurveClosedLeft (c : ℝ → Plane) (xL : ℝ) : Set Plane :=
  CurveClosedSideFrom c (xL, 0)

def CurveClosedRight (c : ℝ → Plane) (xR : ℝ) : Set Plane :=
  CurveClosedSideFrom c (xR, 0)

theorem curveStrictSideFrom_eq_realStrictLeft
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {a : Plane} (ha : WestReference κ a) :
    CurveStrictSideFrom c a = RealStrictLeft κ := by
  rw [realStrictLeft_eq_joinedFrom_westReference κ hd0 hd1 ha]
  ext x
  change JoinedIn (Set.range c)ᶜ a x ↔
    x ∉ realCarrier κ ∧ RealJoined κ a x
  rw [hrange]
  exact ⟨fun h => ⟨JoinedIn.target_mem h, h⟩, fun h => h.2⟩

theorem curveStrictSideFrom_eq_realStrictRight
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {a : Plane} (ha : EastReference κ a) :
    CurveStrictSideFrom c a = RealStrictRight κ := by
  rw [realStrictRight_eq_joinedFrom_eastReference κ hd0 hd1 ha]
  ext x
  change JoinedIn (Set.range c)ᶜ a x ↔
    x ∉ realCarrier κ ∧ RealJoined κ a x
  rw [hrange]
  exact ⟨fun h => ⟨JoinedIn.target_mem h, h⟩, fun h => h.2⟩

theorem curveClosedSideFrom_eq_realClosedLeft
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {a : Plane} (ha : WestReference κ a) :
    CurveClosedSideFrom c a = RealClosedLeft κ := by
  unfold CurveClosedSideFrom RealClosedLeft
  rw [hrange, curveStrictSideFrom_eq_realStrictLeft κ c hrange hd0 hd1 ha]

theorem curveClosedSideFrom_eq_realClosedRight
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {a : Plane} (ha : EastReference κ a) :
    CurveClosedSideFrom c a = RealClosedRight κ := by
  unfold CurveClosedSideFrom RealClosedRight
  rw [hrange, curveStrictSideFrom_eq_realStrictRight κ c hrange hd0 hd1 ha]

theorem curveStrictLeft_eq_realStrictLeft
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xL : ℝ) (ha : WestReference κ (xL, 0)) :
    CurveStrictLeft c xL = RealStrictLeft κ :=
  curveStrictSideFrom_eq_realStrictLeft κ c hrange hd0 hd1 ha

theorem curveStrictRight_eq_realStrictRight
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xR : ℝ) (ha : EastReference κ (xR, 0)) :
    CurveStrictRight c xR = RealStrictRight κ :=
  curveStrictSideFrom_eq_realStrictRight κ c hrange hd0 hd1 ha

theorem curveClosedLeft_eq_realClosedLeft
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xL : ℝ) (ha : WestReference κ (xL, 0)) :
    CurveClosedLeft c xL = RealClosedLeft κ :=
  curveClosedSideFrom_eq_realClosedLeft κ c hrange hd0 hd1 ha

theorem curveClosedRight_eq_realClosedRight
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xR : ℝ) (ha : EastReference κ (xR, 0)) :
    CurveClosedRight c xR = RealClosedRight κ :=
  curveClosedSideFrom_eq_realClosedRight κ c hrange hd0 hd1 ha

theorem curveStrictSideFrom_eq_empty_of_mem_range
    (c : ℝ → Plane) {a : Plane} (ha : a ∈ Set.range c) :
    CurveStrictSideFrom c a = ∅ := by
  ext x
  change JoinedIn (Set.range c)ᶜ a x ↔ False
  exact ⟨fun h => (JoinedIn.source_mem h) ha, False.elim⟩

theorem curve_value_not_mem_strictSideFrom
    (c : ℝ → Plane) (a : Plane) (t : ℝ) :
    c t ∉ CurveStrictSideFrom c a := by
  intro h
  have hj : JoinedIn (Set.range c)ᶜ a (c t) := h
  exact (JoinedIn.target_mem hj) ⟨t, rfl⟩

/-- Subtracting the boundary gives the strict side (MRW20-S30/S33). -/
theorem curveClosedSideFrom_diff_range
    (c : ℝ → Plane) (a : Plane) :
    CurveClosedSideFrom c a \ Set.range c = CurveStrictSideFrom c a := by
  ext x
  change
    ((x ∈ Set.range c ∨ JoinedIn (Set.range c)ᶜ a x) ∧
      x ∉ Set.range c) ↔ JoinedIn (Set.range c)ᶜ a x
  constructor
  · rintro ⟨h, hx⟩
    rcases h with h | h
    · exact False.elim (hx h)
    · exact h
  · intro h
    exact ⟨Or.inr h, JoinedIn.target_mem h⟩

theorem westReference_of_curve_bound
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ) (xL : ℝ)
    (hL : ∀ t : ℝ, xL < (c t).1) :
    WestReference κ (xL, 0) := by
  constructor
  · intro ha
    have ha' : (xL, 0) ∈ Set.range c := by
      rw [hrange]
      exact ha
    rcases ha' with ⟨t, ht⟩
    have h := hL t
    rw [ht] at h
    exact (lt_irrefl xL) h
  · intro z
    have hp : realPoint (κ.cutPt z) ∈ Set.range c := by
      rw [hrange]
      exact (realPoint_mem_realCarrier_iff κ (κ.cutPt z)).mpr ⟨z, rfl⟩
    rcases hp with ⟨t, ht⟩
    change xL < (realPoint (κ.cutPt z)).1
    rw [← ht]
    exact hL t

theorem eastReference_of_curve_bound
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ) (xR : ℝ)
    (hR : ∀ t : ℝ, (c t).1 < xR) :
    EastReference κ (xR, 0) := by
  constructor
  · intro ha
    have ha' : (xR, 0) ∈ Set.range c := by
      rw [hrange]
      exact ha
    rcases ha' with ⟨t, ht⟩
    have h := hR t
    rw [ht] at h
    exact (lt_irrefl xR) h
  · intro z
    have hp : realPoint (κ.cutPt z) ∈ Set.range c := by
      rw [hrange]
      exact (realPoint_mem_realCarrier_iff κ (κ.cutPt z)).mpr ⟨z, rfl⟩
    rcases hp with ⟨t, ht⟩
    change (realPoint (κ.cutPt z)).1 < xR
    rw [← ht]
    exact hR t

/-- B.3 in curve language, for a carrier represented by an upward cut.
This reuses the corrected component theorem; it does not use on-curve
odd-ray counting (MRW20-S32) or the reversed compass labels (S34). -/
theorem appendixB_curve_components
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xL xR : ℝ)
    (haL : WestReference κ (xL, 0))
    (haR : EastReference κ (xR, 0)) :
    (Set.range c)ᶜ = CurveStrictLeft c xL ∪ CurveStrictRight c xR ∧
      Disjoint (CurveStrictLeft c xL) (CurveStrictRight c xR) ∧
      IsOpen (CurveStrictLeft c xL) ∧
      IsOpen (CurveStrictRight c xR) ∧
      IsPathConnected (CurveStrictLeft c xL) ∧
      IsPathConnected (CurveStrictRight c xR) ∧
      (CurveStrictLeft c xL).Nonempty ∧
      (CurveStrictRight c xR).Nonempty ∧
      (∀ x ∈ CurveStrictLeft c xL,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictLeft c xL) ∧
      (∀ x ∈ CurveStrictRight c xR,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictRight c xR) ∧
      (∀ x ∈ (Set.range c)ᶜ,
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictLeft c xL ∨
        connectedComponentIn (Set.range c)ᶜ x = CurveStrictRight c xR) := by
  have h := theoremBThreeCorrected κ hd0 hd1 haL haR
  simpa only [hrange,
    curveStrictLeft_eq_realStrictLeft κ c hrange hd0 hd1 xL haL,
    curveStrictRight_eq_realStrictRight κ c hrange hd0 hd1 xR haR] using
    (show
      (realCarrier κ)ᶜ = RealStrictLeft κ ∪ RealStrictRight κ ∧
      Disjoint (RealStrictLeft κ) (RealStrictRight κ) ∧
      IsOpen (RealStrictLeft κ) ∧ IsOpen (RealStrictRight κ) ∧
      IsPathConnected (RealStrictLeft κ) ∧ IsPathConnected (RealStrictRight κ) ∧
      (RealStrictLeft κ).Nonempty ∧ (RealStrictRight κ).Nonempty ∧
      (∀ x ∈ RealStrictLeft κ,
        connectedComponentIn (realCarrier κ)ᶜ x = RealStrictLeft κ) ∧
      (∀ x ∈ RealStrictRight κ,
        connectedComponentIn (realCarrier κ)ᶜ x = RealStrictRight κ) ∧
      (∀ x ∈ (realCarrier κ)ᶜ,
        connectedComponentIn (realCarrier κ)ᶜ x = RealStrictLeft κ ∨
        connectedComponentIn (realCarrier κ)ᶜ x = RealStrictRight κ) from
      ⟨h.complement_partition, h.strict_shores_disjoint,
        h.left_open, h.right_open, h.left_pathConnected, h.right_pathConnected,
        h.left_nonempty, h.right_nonempty, h.left_component,
        h.right_component, h.component_classification⟩)

def appendixBVerticalLine (t : ℝ) : Plane := (0, t)

/-- S28 counterexample: both printed extremal anchors are on the curve. -/
theorem appendixB_vertical_printed_anchors :
    CurveStrictLeft appendixBVerticalLine 0 = ∅ ∧
      CurveStrictRight appendixBVerticalLine 0 = ∅ := by
  have h : (0, 0) ∈ Set.range appendixBVerticalLine := ⟨0, rfl⟩
  constructor <;>
    exact curveStrictSideFrom_eq_empty_of_mem_range appendixBVerticalLine h

theorem appendixB_vertical_printed_closed_side :
    CurveClosedSideFrom appendixBVerticalLine (0, 0) =
      Set.range appendixBVerticalLine := by
  unfold CurveClosedSideFrom
  rw [curveStrictSideFrom_eq_empty_of_mem_range appendixBVerticalLine
    (show (0, 0) ∈ Set.range appendixBVerticalLine from ⟨0, rfl⟩)]
  simp only [Set.union_empty]

theorem appendixB_vertical_is_definition12 :
    SimpleInfiniteAlmostVertical appendixBVerticalLine := by
  refine ⟨continuous_const.prodMk continuous_id, ?_,
    OrderIso.refl ℝ, 0, (fun _ : ℕ => ((0, 0) : Plane)),
    ?_, ?_, ?_, ?_⟩
  · intro s t h
    exact congrArg Prod.snd h
  · intro i hi
    omega
  · intro t ht
    simp [appendixBVerticalLine]
  · intro i hi
    omega
  · intro t ht
    simp [appendixBVerticalLine]

theorem appendixB_vertical_printed_union_misses :
    ((1, 0) : Plane) ∉
      CurveClosedLeft appendixBVerticalLine 0 ∪
        CurveClosedRight appendixBVerticalLine 0 := by
  change ((1, 0) : Plane) ∉
    CurveClosedSideFrom appendixBVerticalLine (0, 0) ∪
      CurveClosedSideFrom appendixBVerticalLine (0, 0)
  rw [appendixB_vertical_printed_closed_side, Set.union_self]
  rintro ⟨t, ht⟩
  have h := congrArg Prod.fst ht
  norm_num [appendixBVerticalLine] at h

/-! ## Definition 14: arbitrary real curves -/

/-- The target set is a strict side of the reference curve, not of the
departing curve (MRW20-S35). The open interval avoids the reference curve. -/
def TurnsFromInto
    (c d : ℝ → Plane) (A : Set Plane) (z w : ℝ) : Prop :=
  Continuous d ∧ d z = c w ∧
    ∃ ε : ℝ, 0 < ε ∧ d (z + ε) ∈ A ∧
      ∀ t : ℝ, t ∈ Set.Ioo z (z + ε) → d t ∉ Set.range c

def CurveTurnsLeft
    (c d : ℝ → Plane) (xL z w : ℝ) : Prop :=
  TurnsFromInto c d (CurveStrictLeft c xL) z w

def CurveTurnsRight
    (c d : ℝ → Plane) (xR z w : ℝ) : Prop :=
  TurnsFromInto c d (CurveStrictRight c xR) z w

theorem curveTurnsLeft_iff_real
    (κ : Planar.TwoEndedCut) (c d : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xL z w : ℝ) (ha : WestReference κ (xL, 0)) :
    CurveTurnsLeft c d xL z w ↔
      TurnsFromInto c d (RealStrictLeft κ) z w := by
  unfold CurveTurnsLeft
  rw [curveStrictLeft_eq_realStrictLeft κ c hrange hd0 hd1 xL ha]

theorem curveTurnsRight_iff_real
    (κ : Planar.TwoEndedCut) (c d : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xR z w : ℝ) (ha : EastReference κ (xR, 0)) :
    CurveTurnsRight c d xR z w ↔
      TurnsFromInto c d (RealStrictRight κ) z w := by
  unfold CurveTurnsRight
  rw [curveStrictRight_eq_realStrictRight κ c hrange hd0 hd1 xR ha]

theorem curveJoinedAvoiding_of_interval
    (c d : ℝ → Plane) (hd : Continuous d) {a b : ℝ}
    (hab : a ≤ b)
    (havoid : ∀ t : ℝ, t ∈ Set.Icc a b → d t ∉ Set.range c) :
    CurveJoinedAvoiding c (d a) (d b) := by
  have hpc : IsPathConnected (Set.Icc a b) :=
    (convex_Icc a b : Convex ℝ (Set.Icc a b)).isPathConnected
      ⟨a, le_rfl, hab⟩
  have hj : JoinedIn (Set.Icc a b) a b :=
    hpc.joinedIn a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩
  change JoinedIn (Set.range c)ᶜ (d a) (d b)
  exact (hj.map hd).mono (by
    rintro x ⟨t, ht, rfl⟩
    exact havoid t ht)

/-- The printed endpoint-and-avoidance condition is equivalent to a
strict-side germ, because the departing curve is continuous. -/
theorem turnsFromInto_strictSide_iff
    (c d : ℝ → Plane) (a : Plane) (z w : ℝ) :
    TurnsFromInto c d (CurveStrictSideFrom c a) z w ↔
      Continuous d ∧ d z = c w ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ t : ℝ, t ∈ Set.Ioc z (z + ε) →
            d t ∈ CurveStrictSideFrom c a := by
  constructor
  · rintro ⟨hd, hcontact, ε, hε, hend, havoid⟩
    refine ⟨hd, hcontact, ε, hε, ?_⟩
    intro t ht
    have hendoff : d (z + ε) ∉ Set.range c :=
      JoinedIn.target_mem hend
    have havcc :
        ∀ r : ℝ, r ∈ Set.Icc t (z + ε) →
          d r ∉ Set.range c := by
      intro r hr
      rcases lt_or_eq_of_le hr.2 with hlt | heq
      · exact havoid r ⟨lt_of_lt_of_le ht.1 hr.1, hlt⟩
      · simpa only [heq] using hendoff
    have hj : CurveJoinedAvoiding c (d t) (d (z + ε)) :=
      curveJoinedAvoiding_of_interval c d hd ht.2 havcc
    exact JoinedIn.trans hend (JoinedIn.symm hj)
  · rintro ⟨hd, hcontact, ε, hε, hgerm⟩
    refine ⟨hd, hcontact, ε, hε, ?_, ?_⟩
    · exact hgerm (z + ε) ⟨by linarith, le_rfl⟩
    · intro t ht
      exact JoinedIn.target_mem
        (hgerm t ⟨ht.1, le_of_lt ht.2⟩)

/-- The literal printed "strict side of d" is impossible. -/
theorem not_turnsFromInto_own_strictSide
    (c d : ℝ → Plane) (a : Plane) (z w : ℝ) :
    ¬ TurnsFromInto c d (CurveStrictSideFrom d a) z w := by
  rintro ⟨_, _, ε, _, hside, _⟩
  exact curve_value_not_mem_strictSideFrom d a (z + ε) hside

/-- A nonvacuous corrected turn, from the vertical line to its east. -/
theorem vertical_horizontal_curve_turns_right :
    CurveTurnsRight
      (fun t : ℝ => ((0, t) : Plane))
      (fun t : ℝ => ((t, 0) : Plane))
      1 0 0 := by
  refine ⟨continuous_id.prodMk continuous_const, rfl,
    1, by norm_num, ?_, ?_⟩
  · have hoff :
        ((1, 0) : Plane) ∉
          Set.range (fun t : ℝ => ((0, t) : Plane)) := by
      rintro ⟨t, ht⟩
      have hfst := congrArg Prod.fst ht
      norm_num at hfst
    simpa [CurveStrictRight, CurveStrictSideFrom,
      CurveJoinedAvoiding] using JoinedIn.refl hoff
  · intro t ht
    rintro ⟨s, hs⟩
    have hfst := congrArg Prod.fst hs
    change (0 : ℝ) = t at hfst
    have hpos : 0 < t := ht.1
    linarith

/-! ## Whole real departure edges, including edges with two on-cut endpoints -/

theorem appendixB_lineMap_swap (a b : Plane) (t : ℝ) :
    AffineMap.lineMap a b t = AffineMap.lineMap b a (1 - t) := by
  apply Prod.ext <;>
    simp only [AffineMap.fst_lineMap, AffineMap.snd_lineMap,
      AffineMap.lineMap_apply_ring] <;>
    ring

theorem appendixB_floorCell_unitEdge_interior
    (e : Planar.UnitEdge) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    floorCell
      (AffineMap.lineMap (pointToReal e.base) (pointToReal e.tip) t) =
        e.flankHi := by
  cases e with
  | horizontal b =>
      have hxy :
          AffineMap.lineMap
              (pointToReal (Planar.UnitEdge.horizontal b).base)
              (pointToReal (Planar.UnitEdge.horizontal b).tip) t =
            ((b.1 : ℝ) + t, (b.2 : ℝ)) := by
        apply Prod.ext <;>
          simp only [AffineMap.fst_lineMap, AffineMap.snd_lineMap,
            AffineMap.lineMap_apply_ring, pointToReal,
            Planar.UnitEdge.base, Planar.UnitEdge.tip,
            Int.cast_add, Int.cast_one] <;>
          ring
      rw [hxy]
      apply Prod.ext
      · change ⌊(b.1 : ℝ) + t⌋ = b.1
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      · change ⌊(b.2 : ℝ)⌋ = b.2
        simp
  | vertical b =>
      have hxy :
          AffineMap.lineMap
              (pointToReal (Planar.UnitEdge.vertical b).base)
              (pointToReal (Planar.UnitEdge.vertical b).tip) t =
            ((b.1 : ℝ), (b.2 : ℝ) + t) := by
        apply Prod.ext <;>
          simp only [AffineMap.fst_lineMap, AffineMap.snd_lineMap,
            AffineMap.lineMap_apply_ring, pointToReal,
            Planar.UnitEdge.base, Planar.UnitEdge.tip,
            Int.cast_add, Int.cast_one] <;>
          ring
      rw [hxy]
      apply Prod.ext
      · change ⌊(b.1 : ℝ)⌋ = b.1
        simp
      · change ⌊(b.2 : ℝ) + t⌋ = b.2
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

theorem appendixB_noncut_unitEdge_interior_off
    (κ : Planar.TwoEndedCut) (e : Planar.UnitEdge)
    (hnc : ¬κ.isCutEdge e) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap (pointToReal e.base) (pointToReal e.tip) t ∉
      realCarrier κ := by
  let x := AffineMap.lineMap (pointToReal e.base) (pointToReal e.tip) t
  have hne : pointToReal e.base ≠ pointToReal e.tip := by
    intro h
    have h' := pointToReal_injective h
    cases e with
    | horizontal b =>
        have hx := congrArg Prod.fst h'
        simp only [Planar.UnitEdge.base, Planar.UnitEdge.tip] at hx
        omega
    | vertical b =>
        have hy := congrArg Prod.snd h'
        simp only [Planar.UnitEdge.base, Planar.UnitEdge.tip] at hy
        omega
  have hbase : x ≠ pointToReal e.base := by
    intro h
    have ht0 : t = 0 :=
      AffineMap.lineMap_injective ℝ hne
        (by simpa only [x, AffineMap.lineMap_apply_zero] using h)
    exact (ne_of_gt ht) ht0
  have htip : x ≠ pointToReal e.tip := by
    intro h
    have htone : t = 1 :=
      AffineMap.lineMap_injective ℝ hne
        (by simpa only [x, AffineMap.lineMap_apply_one] using h)
    exact (ne_of_lt ht1) htone
  have hx :
      x ∈ segment ℝ (pointToReal e.base) (pointToReal e.tip) := by
    rw [segment_eq_image_lineMap]
    exact ⟨t, ⟨ht.le, ht1.le⟩, rfl⟩
  change x ∉ gridEdgeCarrier κ.isCutEdge
  rintro ⟨f, hf, hxf⟩
  have hef : e = f :=
    unitEdge_eq_of_interior_intersection hx hxf hbase htip
  exact hnc (hef.symm ▸ hf)

theorem appendixB_noncut_unitEdge_strictLeft
    (κ : Planar.TwoEndedCut) (e : Planar.UnitEdge)
    (hnc : ¬κ.isCutEdge e) (hL : κ.LeftCell e.flankHi)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap (pointToReal e.base) (pointToReal e.tip) t ∈
      RealStrictLeft κ := by
  refine ⟨appendixB_noncut_unitEdge_interior_off κ e hnc t ht ht1, ?_⟩
  change κ.sideParity
    (floorCell
      (AffineMap.lineMap (pointToReal e.base) (pointToReal e.tip) t)) =
        κ.leftValue
  rw [appendixB_floorCell_unitEdge_interior e t ht ht1]
  exact hL

theorem appendixB_noncut_unitEdge_strictRight
    (κ : Planar.TwoEndedCut) (e : Planar.UnitEdge)
    (hnc : ¬κ.isCutEdge e) (hR : κ.RightCell e.flankHi)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap (pointToReal e.base) (pointToReal e.tip) t ∈
      RealStrictRight κ := by
  refine ⟨appendixB_noncut_unitEdge_interior_off κ e hnc t ht ht1, ?_⟩
  change κ.sideParity
    (floorCell
      (AffineMap.lineMap (pointToReal e.base) (pointToReal e.tip) t)) =
        κ.leftValue + 1
  rw [appendixB_floorCell_unitEdge_interior e t ht ht1]
  exact hR

theorem appendixB_noncut_traversedEdge_strictLeft
    (κ : Planar.TwoEndedCut) (e : Planar.UnitEdge)
    {p q : Planar.Point} (he : e.Traverses p q)
    (hnc : ¬κ.isCutEdge e) (hL : κ.LeftCell e.flankHi)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap (pointToReal p) (pointToReal q) t ∈
      RealStrictLeft κ := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact appendixB_noncut_unitEdge_strictLeft κ e hnc hL t ht ht1
  · rw [appendixB_lineMap_swap
      (pointToReal e.tip) (pointToReal e.base) t]
    exact appendixB_noncut_unitEdge_strictLeft κ e hnc hL
      (1 - t) (by linarith) (by linarith)

theorem appendixB_noncut_traversedEdge_strictRight
    (κ : Planar.TwoEndedCut) (e : Planar.UnitEdge)
    {p q : Planar.Point} (he : e.Traverses p q)
    (hnc : ¬κ.isCutEdge e) (hR : κ.RightCell e.flankHi)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    AffineMap.lineMap (pointToReal p) (pointToReal q) t ∈
      RealStrictRight κ := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact appendixB_noncut_unitEdge_strictRight κ e hnc hR t ht ht1
  · rw [appendixB_lineMap_swap
      (pointToReal e.tip) (pointToReal e.base) t]
    exact appendixB_noncut_unitEdge_strictRight κ e hnc hR
      (1 - t) (by linarith) (by linarith)

/-- The first non-right edge has a whole strict-left real germ.
Its far endpoint need not be off the cut. -/
theorem appendixB_firstDeparture_left_germ
    (κ : Planar.TwoEndedCut) (β : ℕ → Planar.Point) (n : ℕ)
    (hstep : ∀ i < n, Planar.UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0))
    (hbad : ∃ i, i < n ∧ ¬κ.RightStep (β i) (β (i + 1))) :
    ∃ s, s < n ∧ κ.OnCut (β s) ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        AffineMap.lineMap
          (pointToReal (β s)) (pointToReal (β (s + 1))) t ∈
            RealStrictLeft κ := by
  obtain ⟨s, hs, hsb, hearly, hon, hprops, hcl, hend⟩ :=
    κ.g1_16' β n hstep h0 hbad
  obtain ⟨e, he⟩ := Planar.UnitEdge.exists_traverses (hstep s hs)
  obtain ⟨hnc, hlo, hhi⟩ := hprops e he
  refine ⟨s, hs, hon, ?_⟩
  intro t ht ht1
  exact appendixB_noncut_traversedEdge_strictLeft
    κ e he hnc hhi t ht ht1

theorem appendixB_firstDeparture_right_germ
    (κ : Planar.TwoEndedCut) (β : ℕ → Planar.Point) (n : ℕ)
    (hstep : ∀ i < n, Planar.UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0))
    (hbad : ∃ i, i < n ∧ ¬κ.LeftStep (β i) (β (i + 1))) :
    ∃ s, s < n ∧ κ.OnCut (β s) ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        AffineMap.lineMap
          (pointToReal (β s)) (pointToReal (β (s + 1))) t ∈
            RealStrictRight κ := by
  obtain ⟨s, hs, hsb, hearly, hon, hprops, hcl, hend⟩ :=
    κ.g1_16'_mirror β n hstep h0 hbad
  obtain ⟨e, he⟩ := Planar.UnitEdge.exists_traverses (hstep s hs)
  obtain ⟨hnc, hlo, hhi⟩ := hprops e he
  refine ⟨s, hs, hon, ?_⟩
  intro t ht ht1
  exact appendixB_noncut_traversedEdge_strictRight
    κ e he hnc hhi t ht ht1

/-! ## Discrete turn order gives a real open-edge germ -/

open Planar

/-- G1.17 at the level of flank cells. The departing endpoint may be on
the cut elsewhere; the departure direction is a third direction at the star. -/
theorem appendixB_outgoing_edge_classification
    (κ : Planar.TwoEndedCut)
    {u p v q : Planar.Point} {h o e : Direction 2}
    (h1 : κ.IsCutStep u p) (h2 : κ.IsCutStep p v)
    (hu : p = u + stepVector h)
    (hv : v = p + stepVector o)
    (hq : q = p + stepVector e)
    (heh : e ≠ h.opposite) (heo : e ≠ o) :
    ∃ E : Planar.UnitEdge, E.Traverses p q ∧ ¬κ.isCutEdge E ∧
      (κ.RightCell E.flankHi ↔ signedOutgoingOrder .positive h o e) ∧
      (κ.LeftCell E.flankHi ↔ signedOutgoingOrder .positive h e o) := by
  obtain ⟨k, a1, a2, a3⟩ := κ.star_of_steps h1 h2
  have hpu : u = p + stepVector h.opposite := by
    rw [stepVector_opposite, hu]
    exact (add_neg_cancel_right _ _).symm
  have hiff :
      ∀ d, (p + stepVector d = u ∨ p + stepVector d = v) ↔
        (d = h.opposite ∨ d = o) := by
    intro d
    constructor
    · rintro (hd | hd)
      · left
        have hd' :
            p + stepVector d = p + stepVector h.opposite :=
          hd.trans hpu
        exact stepVector_injective (add_left_cancel hd')
      · right
        have hd' : p + stepVector d = p + stepVector o :=
          hd.trans hv
        exact stepVector_injective (add_left_cancel hd')
    · rintro (rfl | rfl)
      · exact Or.inl hpu.symm
      · exact Or.inr hv.symm
  have hs :
      ∀ d, κ.sideParity (sectorCell p d) +
          κ.sideParity (sectorCell p (turnRight d)) =
        ind (d = h.opposite ∨ d = o) := by
    intro d
    have hsum := κ.star_sectors a2 d
    rw [a1, a3] at hsum
    rw [hsum]
    exact ind_congr (hiff d)
  have hoh : o ≠ h.opposite := by
    intro ho
    have hsame : κ.cutPt (k + 1) = κ.cutPt (k - 1) := by
      rw [a3, a1, hv, hpu, ho]
    have hk := κ.cutPt_injective hsame
    omega
  have hc :=
    comb17 (fun d => κ.sideParity (sectorCell p d))
      h o e hs hoh heh heo
  have hlo : κ.sideParity (sectorCell p o) = κ.leftValue := by
    show κ.sideParity (leftCell p (p + stepVector o)) = _
    rw [← hv]
    exact (κ.g1_8.1 p v h2).1
  simp only [hlo] at hc
  obtain ⟨E, hE, hfl⟩ := Planar.TwoEndedCut.sector_edge p e
  have hE' : E.Traverses p q := by
    rw [hq]
    exact hE
  have hnc : ¬κ.isCutEdge E := by
    intro hcut
    have hdirs : e = h.opposite ∨ e = o :=
      (hiff e).mp (by
        simpa only [a1, a3, hq] using
          ((κ.isCutEdge_at_iff a2 hE').mp hcut))
    exact hdirs.elim heh heo
  have hflank :
      κ.sideParity E.flankHi = κ.sideParity (sectorCell p e) := by
    rcases hfl with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact (congrArg κ.sideParity ha).symm
    · exact (κ.flank_parity_eq_of_not E hnc).trans
        (congrArg κ.sideParity ha.symm)
  refine ⟨E, hE', hnc, ?_, ?_⟩
  · change (κ.sideParity E.flankHi = κ.leftValue + 1) ↔ _
    rw [hflank]
    exact hc.1
  · change (κ.sideParity E.flankHi = κ.leftValue) ↔ _
    rw [hflank]
    exact hc.2

theorem appendixB_outgoingTurnOrder_right_germ
    (κ : Planar.TwoEndedCut)
    {u x y q : Position 2}
    (hux : Adjacent u x) (hxy : Adjacent x y) (hxq : Adjacent x q)
    (h1 : κ.IsCutStep (Point.ofPosition u) (Point.ofPosition x))
    (h2 : κ.IsCutStep (Point.ofPosition x) (Point.ofPosition y))
    (hturn : outgoingTurnOrder .positive hux hxy hxq) :
    ∀ t : ℝ, 0 < t → t < 1 →
      AffineMap.lineMap
        (pointToReal (Point.ofPosition x))
        (pointToReal (Point.ofPosition q)) t ∈ RealStrictRight κ := by
  have hu := congrArg Point.ofPosition (incomingHeading_spec hux)
  have hv := congrArg Point.ofPosition (incomingHeading_spec hxy)
  have hq := congrArg Point.ofPosition (incomingHeading_spec hxq)
  rw [Planar.TwoEndedCut.ofPosition_translate] at hu hv hq
  have horder :
      signedOutgoingOrder .positive (incomingHeading hux)
        (incomingHeading hxy) (incomingHeading hxq) :=
    hturn
  have heo : incomingHeading hxq ≠ incomingHeading hxy := by
    intro heq
    exact signedOutgoingOrder_irrefl .positive
      (incomingHeading hux) (incomingHeading hxy)
      (by simpa only [heq] using horder)
  obtain ⟨E, hE, hnc, hR, hL⟩ :=
    appendixB_outgoing_edge_classification
      κ h1 h2 hu hv hq horder.2.1 heo
  intro t ht ht1
  exact appendixB_noncut_traversedEdge_strictRight
    κ E hE hnc (hR.mpr horder) t ht ht1

theorem appendixB_outgoingTurnOrder_left_germ
    (κ : Planar.TwoEndedCut)
    {u x y q : Position 2}
    (hux : Adjacent u x) (hxy : Adjacent x y) (hxq : Adjacent x q)
    (h1 : κ.IsCutStep (Point.ofPosition u) (Point.ofPosition x))
    (h2 : κ.IsCutStep (Point.ofPosition x) (Point.ofPosition y))
    (hturn : outgoingTurnOrder .positive hux hxq hxy) :
    ∀ t : ℝ, 0 < t → t < 1 →
      AffineMap.lineMap
        (pointToReal (Point.ofPosition x))
        (pointToReal (Point.ofPosition q)) t ∈ RealStrictLeft κ := by
  have hu := congrArg Point.ofPosition (incomingHeading_spec hux)
  have hv := congrArg Point.ofPosition (incomingHeading_spec hxy)
  have hq := congrArg Point.ofPosition (incomingHeading_spec hxq)
  rw [Planar.TwoEndedCut.ofPosition_translate] at hu hv hq
  have horder :
      signedOutgoingOrder .positive (incomingHeading hux)
        (incomingHeading hxq) (incomingHeading hxy) :=
    hturn
  have heo : incomingHeading hxq ≠ incomingHeading hxy := by
    intro heq
    exact signedOutgoingOrder_irrefl .positive
      (incomingHeading hux) (incomingHeading hxy)
      (by simpa only [heq] using horder)
  obtain ⟨E, hE, hnc, hR, hL⟩ :=
    appendixB_outgoing_edge_classification
      κ h1 h2 hu hv hq horder.1 heo
  intro t ht ht1
  exact appendixB_noncut_traversedEdge_strictLeft
    κ E hE hnc (hL.mpr horder) t ht ht1

/-- Direct compatibility with the existing off-cut-neighbor adapter. -/
theorem g1_17_positional_to_real_points
    (κ : Planar.TwoEndedCut)
    {u x y q : Position 2}
    (hux : Adjacent u x) (hxy : Adjacent x y) (hxq : Adjacent x q)
    (h1 : κ.IsCutStep (Point.ofPosition u) (Point.ofPosition x))
    (h2 : κ.IsCutStep (Point.ofPosition x) (Point.ofPosition y))
    (hoff : ¬κ.OnCut (Point.ofPosition q)) :
    (realPoint (Point.ofPosition q) ∈ RealStrictRight κ ↔
      outgoingTurnOrder .positive hux hxy hxq) ∧
    (realPoint (Point.ofPosition q) ∈ RealStrictLeft κ ↔
      outgoingTurnOrder .positive hux hxq hxy) := by
  have h := κ.g1_17_positional hux hxy hxq h1 h2 hoff
  exact
    ⟨(strictRight_realPoint_iff κ (p := Point.ofPosition q)).symm.trans h.1,
      (strictLeft_realPoint_iff κ (p := Point.ofPosition q)).symm.trans h.2⟩

/-! ## Literal turn witnesses from the real germs -/

/-- Use an interior point, so that an on-cut far endpoint is harmless. -/
theorem turnsFromInto_of_openUnitPiece
    {c d : ℝ → Plane} {A : Set Plane} {z w : ℝ}
    {p q : Plane}
    (hd : Continuous d)
    (hcontact : c w = p)
    (hpiece : ∀ t : ℝ, t ∈ Set.Icc z (z + 1) →
      d t = AffineMap.lineMap p q (t - z))
    (hshore : ∀ r : ℝ, 0 < r → r < 1 →
      AffineMap.lineMap p q r ∈ A)
    (hA : A ⊆ (Set.range c)ᶜ) :
    TurnsFromInto c d A z w := by
  have hz : d z = p := by
    simpa only [sub_self, AffineMap.lineMap_apply_zero] using
      hpiece z ⟨le_rfl, by linarith⟩
  refine ⟨hd, hz.trans hcontact.symm,
    (1 / 2 : ℝ), by norm_num, ?_, ?_⟩
  · rw [hpiece (z + 1 / 2) ⟨by linarith, by linarith⟩]
    have hparam : z + (1 / 2 : ℝ) - z = 1 / 2 := by ring
    rw [hparam]
    exact hshore (1 / 2) (by norm_num) (by norm_num)
  · intro t ht
    rw [hpiece t ⟨le_of_lt ht.1, by linarith [ht.2]⟩]
    exact hA (hshore (t - z)
      (by linarith [ht.1]) (by linarith [ht.2]))

/-- Corrected path-turn/curve-turn consistency for a represented real cut.
The local affine piece and the common oriented cut steps are explicit.
No assumption is made that the departing endpoint is off the cut. -/
theorem appendixB_right_turn_consistency
    (κ : Planar.TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {u x y q : Position 2}
    (hux : Adjacent u x) (hxy : Adjacent x y) (hxq : Adjacent x q)
    (h1 : κ.IsCutStep (Point.ofPosition u) (Point.ofPosition x))
    (h2 : κ.IsCutStep (Point.ofPosition x) (Point.ofPosition y))
    (hturn : outgoingTurnOrder .positive hux hxy hxq)
    {c d : ℝ → Plane}
    (_hc : SimpleInfiniteAlmostVertical c) (hd : Continuous d)
    (hrange : Set.range c = realCarrier κ)
    (xR z w : ℝ) (haR : EastReference κ (xR, 0))
    (hcontact : c w = pointToReal (Point.ofPosition x))
    (hpiece : ∀ t : ℝ, t ∈ Set.Icc z (z + 1) →
      d t = AffineMap.lineMap
        (pointToReal (Point.ofPosition x))
        (pointToReal (Point.ofPosition q)) (t - z)) :
    CurveTurnsRight c d xR z w := by
  apply (curveTurnsRight_iff_real κ c d hrange hd0 hd1 xR z w haR).mpr
  refine turnsFromInto_of_openUnitPiece hd hcontact hpiece
    (appendixB_outgoingTurnOrder_right_germ κ hux hxy hxq h1 h2 hturn) ?_
  intro a ha
  rcases ha with ⟨hoff, _⟩
  rw [hrange]
  exact hoff

theorem appendixB_left_turn_consistency
    (κ : Planar.TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {u x y q : Position 2}
    (hux : Adjacent u x) (hxy : Adjacent x y) (hxq : Adjacent x q)
    (h1 : κ.IsCutStep (Point.ofPosition u) (Point.ofPosition x))
    (h2 : κ.IsCutStep (Point.ofPosition x) (Point.ofPosition y))
    (hturn : outgoingTurnOrder .positive hux hxq hxy)
    {c d : ℝ → Plane}
    (_hc : SimpleInfiniteAlmostVertical c) (hd : Continuous d)
    (hrange : Set.range c = realCarrier κ)
    (xL z w : ℝ) (haL : WestReference κ (xL, 0))
    (hcontact : c w = pointToReal (Point.ofPosition x))
    (hpiece : ∀ t : ℝ, t ∈ Set.Icc z (z + 1) →
      d t = AffineMap.lineMap
        (pointToReal (Point.ofPosition x))
        (pointToReal (Point.ofPosition q)) (t - z)) :
    CurveTurnsLeft c d xL z w := by
  apply (curveTurnsLeft_iff_real κ c d hrange hd0 hd1 xL z w haL).mpr
  refine turnsFromInto_of_openUnitPiece hd hcontact hpiece
    (appendixB_outgoingTurnOrder_left_germ κ hux hxy hxq h1 h2 hturn) ?_
  intro a ha
  rcases ha with ⟨hoff, _⟩
  rw [hrange]
  exact hoff

/-- The local affine-piece hypothesis holds for integer-time interpolation. -/
theorem gridInterpolation_turnsFromInto_of_germ
    {c : ℝ → Plane} {A : Set Plane}
    (f : ℤ → Planar.Point) (k : ℤ) (w : ℝ)
    (hcontact : c w = pointToReal (f k))
    (hshore : ∀ r : ℝ, 0 < r → r < 1 →
      AffineMap.lineMap
        (pointToReal (f k)) (pointToReal (f (k + 1))) r ∈ A)
    (hA : A ⊆ (Set.range c)ᶜ) :
    TurnsFromInto c (gridInterpolation f) A (k : ℝ) w := by
  exact turnsFromInto_of_openUnitPiece
    (gridInterpolation_continuous f) hcontact
    (fun t ht => gridInterpolation_eq_piece f k ht.1 ht.2)
    hshore hA

theorem appendixB_firstDeparture_left_turn
    (κ : Planar.TwoEndedCut) (β : ℕ → Planar.Point) (n : ℕ)
    (hstep : ∀ i < n, Planar.UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0))
    (hbad : ∃ i, i < n ∧ ¬κ.RightStep (β i) (β (i + 1)))
    {c d : ℝ → Plane}
    (hd : Continuous d)
    (hrange : Set.range c = realCarrier κ)
    (hpiece : ∀ i : ℕ, i < n →
      ∀ t : ℝ, t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) →
        d t = AffineMap.lineMap
          (pointToReal (β i)) (pointToReal (β (i + 1)))
          (t - (i : ℝ))) :
    ∃ s : ℕ, s < n ∧
      ∃ w : ℝ, TurnsFromInto c d (RealStrictLeft κ) (s : ℝ) w := by
  obtain ⟨s, hs, hson, hgerm⟩ :=
    appendixB_firstDeparture_left_germ κ β n hstep h0 hbad
  have hp : pointToReal (β s) ∈ realCarrier κ :=
    (realPoint_mem_realCarrier_iff κ (β s)).mpr hson
  have hprange : pointToReal (β s) ∈ Set.range c := by
    rw [hrange]
    exact hp
  obtain ⟨w, hw⟩ := hprange
  have hA : RealStrictLeft κ ⊆ (Set.range c)ᶜ := by
    intro x hx
    rcases hx with ⟨hoff, _⟩
    rw [hrange]
    exact hoff
  refine ⟨s, hs, w, ?_⟩
  exact turnsFromInto_of_openUnitPiece hd hw
    (hpiece s hs) hgerm hA

theorem appendixB_firstDeparture_right_turn
    (κ : Planar.TwoEndedCut) (β : ℕ → Planar.Point) (n : ℕ)
    (hstep : ∀ i < n, Planar.UnitStep (β i) (β (i + 1)))
    (h0 : κ.OnCut (β 0))
    (hbad : ∃ i, i < n ∧ ¬κ.LeftStep (β i) (β (i + 1)))
    {c d : ℝ → Plane}
    (hd : Continuous d)
    (hrange : Set.range c = realCarrier κ)
    (hpiece : ∀ i : ℕ, i < n →
      ∀ t : ℝ, t ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) →
        d t = AffineMap.lineMap
          (pointToReal (β i)) (pointToReal (β (i + 1)))
          (t - (i : ℝ))) :
    ∃ s : ℕ, s < n ∧
      ∃ w : ℝ, TurnsFromInto c d (RealStrictRight κ) (s : ℝ) w := by
  obtain ⟨s, hs, hson, hgerm⟩ :=
    appendixB_firstDeparture_right_germ κ β n hstep h0 hbad
  have hp : pointToReal (β s) ∈ realCarrier κ :=
    (realPoint_mem_realCarrier_iff κ (β s)).mpr hson
  have hprange : pointToReal (β s) ∈ Set.range c := by
    rw [hrange]
    exact hp
  obtain ⟨w, hw⟩ := hprange
  have hA : RealStrictRight κ ⊆ (Set.range c)ᶜ := by
    intro x hx
    rcases hx with ⟨hoff, _⟩
    rw [hrange]
    exact hoff
  refine ⟨s, hs, w, ?_⟩
  exact turnsFromInto_of_openUnitPiece hd hw
    (hpiece s hs) hgerm hA

/-! ## The final unnumbered Fact: whole real vertical rays -/

/-- A closed vertical ray with an arbitrary real base and real x-coordinate. -/
def RealVerticalRay (a : Plane) (d : AxisSign) : Set Plane :=
  {x | x.1 = a.1 ∧ 0 ≤ (d.coefficient : ℝ) * (x.2 - a.2)}

theorem realVerticalRay_joined
    (a : Plane) (d : AxisSign) {x y : Plane}
    (hx : x ∈ RealVerticalRay a d) (hy : y ∈ RealVerticalRay a d) :
    JoinedIn (RealVerticalRay a d) x y := by
  change x.1 = a.1 ∧
    0 ≤ (d.coefficient : ℝ) * (x.2 - a.2) at hx
  change y.1 = a.1 ∧
    0 ≤ (d.coefficient : ℝ) * (y.2 - a.2) at hy
  refine ⟨segmentPath x y, ?_⟩
  intro t
  change
    (AffineMap.lineMap x y (t : ℝ)).1 = a.1 ∧
      0 ≤ (d.coefficient : ℝ) *
        ((AffineMap.lineMap x y (t : ℝ)).2 - a.2)
  constructor
  · simp only [AffineMap.fst_lineMap, AffineMap.lineMap_apply_ring, hx.1, hy.1]
    ring
  · simp only [AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring]
    have hnonneg := add_nonneg
      (mul_nonneg (sub_nonneg.mpr t.2.2) hx.2)
      (mul_nonneg t.2.1 hy.2)
    convert hnonneg using 1 <;> first | ring | rfl

theorem realJoined_of_realVerticalRay
    (κ : Planar.TwoEndedCut) (a : Plane) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ realCarrier κ)
    {x y : Plane}
    (hx : x ∈ RealVerticalRay a d) (hy : y ∈ RealVerticalRay a d) :
    RealJoined κ x y := by
  rcases realVerticalRay_joined a d hx hy with ⟨γ, hγ⟩
  exact ⟨γ, fun t => hoff _ (hγ t)⟩

/-- Continuous-ray extension of the far-count calibration underlying G1.18.
The floor appears only in the parity label, not in the ray's domain. -/
theorem realVerticalRay_parity
    (κ : Planar.TwoEndedCut) (a : Plane) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ realCarrier κ)
    (x : Plane) (hx : x ∈ RealVerticalRay a d) :
    realParity κ ⟨x, hoff x hx⟩ = κ.farCount d ⌊a.1⌋ := by
  obtain ⟨B, hB, -⟩ := κ.exists_covers []
  cases d with
  | negative =>
      let b : Plane := (a.1, min a.2 ((B.ymin : ℝ) - 1))
      have hb : b ∈ RealVerticalRay a .negative := by
        constructor
        · rfl
        · simpa [b, AxisSign.coefficient] using
            (sub_nonneg.mpr (min_le_left a.2 ((B.ymin : ℝ) - 1)))
      have hbelow :
          ∀ i ≤ κ.m, (floorCell b).2 < (κ.core.pt i).2 := by
        intro i hi
        have hbi := hB i hi
        simp only [Planar.Box.Contains] at hbi
        have hlow : B.ymin ≤ (κ.core.pt i).2 := by omega
        have hlowR : (B.ymin : ℝ) ≤ ((κ.core.pt i).2 : ℝ) := by
          exact_mod_cast hlow
        have hbbelow : b.2 ≤ (B.ymin : ℝ) - 1 :=
          min_le_right a.2 ((B.ymin : ℝ) - 1)
        have hf := Int.floor_le b.2
        have hreal : ((⌊b.2⌋ : ℤ) : ℝ) < ((κ.core.pt i).2 : ℝ) := by
          linarith
        change ⌊b.2⌋ < (κ.core.pt i).2
        exact_mod_cast hreal
      have hp :
          realParity κ ⟨x, hoff x hx⟩ = realParity κ ⟨b, hoff b hb⟩ :=
        realJoined_imp_realParity_eq κ
          (realJoined_of_realVerticalRay κ a .negative hoff hx hb)
      have hfar := κ.sideParity_below (floorCell b) hbelow
      exact hp.trans (by
        simp only [realParity, Planar.TwoEndedCut.farCount, floorCell, b] at hfar ⊢
        convert hfar using 3 <;> unfold Planar.ind <;> congr)
  | positive =>
      let b : Plane := (a.1, max a.2 ((B.ymax : ℝ) + 1))
      have hb : b ∈ RealVerticalRay a .positive := by
        constructor
        · rfl
        · simpa [b, AxisSign.coefficient] using
            (sub_nonneg.mpr (le_max_left a.2 ((B.ymax : ℝ) + 1)))
      have habove :
          ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ (floorCell b).2 := by
        intro i hi
        have hbi := hB i hi
        simp only [Planar.Box.Contains] at hbi
        have hhigh : (κ.core.pt i).2 ≤ B.ymax := by omega
        have hbabove : (B.ymax : ℝ) + 1 ≤ b.2 :=
          le_max_right a.2 ((B.ymax : ℝ) + 1)
        have hfloor : B.ymax ≤ ⌊b.2⌋ := Int.le_floor.mpr (by linarith)
        change (κ.core.pt i).2 ≤ ⌊b.2⌋
        omega
      have hp :
          realParity κ ⟨x, hoff x hx⟩ = realParity κ ⟨b, hoff b hb⟩ :=
        realJoined_imp_realParity_eq κ
          (realJoined_of_realVerticalRay κ a .positive hoff hx hb)
      have hfar := κ.sideParity_above (floorCell b) habove
      exact hp.trans (by
        simp only [realParity, Planar.TwoEndedCut.farCount, floorCell, b] at hfar ⊢
        convert hfar using 3 <;> unfold Planar.ind <;> congr)

theorem realVerticalRay_calibrated
    (κ : Planar.TwoEndedCut) (a : Plane) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ realCarrier κ)
    (x : Plane) (hx : x ∈ RealVerticalRay a d) :
    (x ∈ RealStrictLeft κ ↔ κ.farCount d ⌊a.1⌋ = κ.leftValue) ∧
    (x ∈ RealStrictRight κ ↔ κ.farCount d ⌊a.1⌋ = κ.leftValue + 1) := by
  have hp := realVerticalRay_parity κ a d hoff x hx
  constructor
  · constructor
    · rintro ⟨_, hpar⟩
      exact hp.symm.trans hpar
    · intro hpar
      exact ⟨hoff x hx, hp.trans hpar⟩
  · constructor
    · rintro ⟨_, hpar⟩
      exact hp.symm.trans hpar
    · intro hpar
      exact ⟨hoff x hx, hp.trans hpar⟩

/-- For an upward cut, the south tail is at X0 and the north tail at X1. -/
def verticalTailColumn (κ : Planar.TwoEndedCut) (d : AxisSign) : ℤ :=
  match d with
  | .negative => κ.X0
  | .positive => κ.X1

/-- The final Appendix B Fact, for either tail and every point of the ray.
It proves the stronger strict-shore conclusion because the ray is disjoint. -/
theorem appendixB_verticalRayFact
    (κ : Planar.TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (a : Plane) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ realCarrier κ) :
    (a.1 < (verticalTailColumn κ d : ℝ) →
      RealVerticalRay a d ⊆ RealStrictLeft κ) ∧
    ((verticalTailColumn κ d : ℝ) < a.1 →
      RealVerticalRay a d ⊆ RealStrictRight κ) := by
  classical
  have hlv : κ.leftValue = 0 := (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩
  have hfar :
      κ.farCount d ⌊a.1⌋ =
        Planar.ind (verticalTailColumn κ d ≤ ⌊a.1⌋) := by
    cases d <;>
      simp [Planar.TwoEndedCut.farCount, verticalTailColumn,
        hd0, hd1, Planar.ind] <;> split_ifs with hh <;> simp [hh]
  constructor
  · intro hwest x hx
    apply (realVerticalRay_calibrated κ a d hoff x hx).1.mpr
    rw [hfar, hlv]
    have hfloor : ⌊a.1⌋ < verticalTailColumn κ d :=
      floor_lt_int hwest
    simp [Planar.ind, not_le_of_gt hfloor]
  · intro heast x hx
    apply (realVerticalRay_calibrated κ a d hoff x hx).2.mpr
    rw [hfar, hlv]
    have hfloor : verticalTailColumn κ d ≤ ⌊a.1⌋ :=
      Int.le_floor.mpr heast.le
    simp [Planar.ind, hfloor]

theorem appendixB_verticalRayFact_closed
    (κ : Planar.TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (a : Plane) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ realCarrier κ) :
    (a.1 < (verticalTailColumn κ d : ℝ) →
      RealVerticalRay a d ⊆ RealClosedLeft κ) ∧
    ((verticalTailColumn κ d : ℝ) < a.1 →
      RealVerticalRay a d ⊆ RealClosedRight κ) := by
  obtain ⟨hL, hR⟩ := appendixB_verticalRayFact κ hd0 hd1 a d hoff
  exact ⟨fun h x hx => Or.inr (hL h hx), fun h x hx => Or.inr (hR h hx)⟩

/-- Direct specialization of the existing discrete G1.18 calibration. -/
theorem g1_18_cal_to_real_points
    (κ : Planar.TwoEndedCut)
    (b : Planar.Point) (d : AxisSign)
    (hd : d = κ.d0 ∨ d = κ.d1)
    (k : ℕ) (hk : k = 0 ∨ k = 1)
    (q : ℕ → Planar.Point)
    (hq : ∀ n, q n = (b.1, b.2 + d.coefficient * (n : ℤ)))
    (hoff : ∀ n, k ≤ n → ¬κ.OnCut (q n))
    (n : ℕ) (hn : k ≤ n) :
    (realPoint (q n) ∈ RealStrictLeft κ ↔
      κ.farCount d b.1 = κ.leftValue) ∧
    (realPoint (q n) ∈ RealStrictRight κ ↔
      κ.farCount d b.1 = κ.leftValue + 1) := by
  have h := κ.g1_18_cal b d hd k hk q hq hoff n hn
  exact
    ⟨(strictLeft_realPoint_iff κ (p := q n)).symm.trans h.2.1,
      (strictRight_realPoint_iff κ (p := q n)).symm.trans h.2.2⟩

theorem realVerticalRay_calibrated_lattice_base
    (κ : Planar.TwoEndedCut) (b : Planar.Point) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay (pointToReal b) d, x ∉ realCarrier κ)
    (x : Plane) (hx : x ∈ RealVerticalRay (pointToReal b) d) :
    (x ∈ RealStrictLeft κ ↔ κ.farCount d b.1 = κ.leftValue) ∧
    (x ∈ RealStrictRight κ ↔ κ.farCount d b.1 = κ.leftValue + 1) := by
  simpa only [pointToReal_fst, Int.floor_intCast] using
    realVerticalRay_calibrated κ (pointToReal b) d hoff x hx

theorem appendixB_curve_verticalRayFact
    (κ : Planar.TwoEndedCut) (c : ℝ → Plane)
    (hrange : Set.range c = realCarrier κ)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    (xL xR : ℝ)
    (haL : WestReference κ (xL, 0))
    (haR : EastReference κ (xR, 0))
    (a : Plane) (d : AxisSign)
    (hoff : ∀ x ∈ RealVerticalRay a d, x ∉ Set.range c) :
    (a.1 < (verticalTailColumn κ d : ℝ) →
      RealVerticalRay a d ⊆ CurveStrictLeft c xL) ∧
    ((verticalTailColumn κ d : ℝ) < a.1 →
      RealVerticalRay a d ⊆ CurveStrictRight c xR) := by
  rw [curveStrictLeft_eq_realStrictLeft κ c hrange hd0 hd1 xL haL,
    curveStrictRight_eq_realStrictRight κ c hrange hd0 hd1 xR haR]
  exact appendixB_verticalRayFact κ hd0 hd1 a d
    (by simpa only [hrange] using hoff)

end

end Tile.Geometry.RealPlane
