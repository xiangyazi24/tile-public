/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Workspace
import Tile.Geometry.RealPlane.TwoEndedReal

/-!
# Real workspace of an MRW20 shield

Compiled by the controller on lean/mrw20-real (merge of lean/mrw20-int and lean/realplane):
mw17-sync-check, 22 theorems, axioms propext, Classical.choice, Quot.sound. Draft Pro the source analysis.
TwoEndedReal imports Tile.Geometry.RealPlane.Join.

Definition 8 and Claims 3.2 and 3.3 are realized on the scale-four grid
used by IsShield.cut. A tile position x is therefore embedded as
realPoint (scale4Position x).

The complementary components are the STRICT shores. The workspace is
the CLOSED right shore, obtained by adjoining the carrier. This uses
the corrected Theorem B.3 (MRW20-S28/S30/S32/S33/S34).

Claim 3.3 uses the existing repaired IsShield and ProduciblePath:
MRW20-S02 includes the segments joining the first path tile to adjacent
seed tiles among the visibility obstacles; visibility uses open rays.
-/

namespace Tile.MRW20

open Set Topology
open Geometry Geometry.Planar ATAM ATAM.Paths
open Geometry.Planar.TwoEndedCut.RealBridge

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ}

/-! ## Definition 8: the real cut and the closed right workspace -/

/-- The real carrier of the existing shield cut, in its microgrid coordinates. -/
noncomputable def IsShield.realCut (h : IsShield S P i j k) :
    Set RealPlane.Plane :=
  realCarrier h.cut

/-- The workspace is the real closed right shore of the oriented cut. -/
noncomputable def IsShield.realWorkspace (h : IsShield S P i j k) :
    Set RealPlane.Plane :=
  RealClosedRight h.cut

/-- The carrier is the union of the two closed rays and the finite core
segments used to represent the five pieces in Definition 8. -/
theorem IsShield.realCut_eq_geometricCarrier (h : IsShield S P i j k) :
    h.realCut = geometricCarrier h.cut :=
  realCarrier_eq_geometricCarrier h.cut

/-- The workspace includes the cut as well as the strict right component. -/
theorem IsShield.realWorkspace_eq_cut_union_strictRight
    (h : IsShield S P i j k) :
    h.realWorkspace = h.realCut ∪ RealStrictRight h.cut :=
  rfl

theorem IsShield.realCut_subset_realWorkspace (h : IsShield S P i j k) :
    h.realCut ⊆ h.realWorkspace := by
  intro x hx
  exact Or.inl hx

/-- Exact incidence on primal lattice points. -/
theorem IsShield.realPoint_mem_realCut_iff
    (h : IsShield S P i j k) (p : Point) :
    realPoint p ∈ h.realCut ↔ h.cut.OnCut p := by
  change realPoint p ∈ realCarrier h.cut ↔ h.cut.OnCut p
  exact realPoint_mem_realCarrier_iff h.cut p

/-- The real workspace restricts exactly to the discrete workspace. -/
theorem IsShield.mem_workspace_iff_realWorkspace
    (h : IsShield S P i j k) (p : Point) :
    p ∈ h.workspace ↔ realPoint p ∈ h.realWorkspace := by
  change h.cut.ClosedRight p ↔ realPoint p ∈ RealClosedRight h.cut
  exact closedRight_realPoint_iff h.cut

/-- The same correspondence for original tile positions. -/
theorem IsShield.tile_mem_workspace_iff_realWorkspace
    (h : IsShield S P i j k) (x : Position 2) :
    scale4Position x ∈ h.workspace ↔
      realPoint (scale4Position x) ∈ h.realWorkspace :=
  h.mem_workspace_iff_realWorkspace (scale4Position x)

/-- Dual cells are represented by their centers, not their lower-left vertices.
A cell center is off the carrier, so closed-right and strict-right agree there. -/
theorem IsShield.rightCell_iff_cellCenter_mem_realWorkspace
    (h : IsShield S P i j k) (c : Cell) :
    h.cut.RightCell c ↔ RealPlane.cellCenter c ∈ h.realWorkspace := by
  change h.cut.sideParity c = h.cut.leftValue + 1 ↔
    (RealPlane.cellCenter c ∈ realCarrier h.cut ∨
      RealPlane.cellCenter c ∈ RealStrictRight h.cut)
  constructor
  · intro hc
    have hoff := cellCenter_off_realCarrier h.cut c
    exact Or.inr ⟨hoff, (realParity_cellCenter h.cut c hoff).trans hc⟩
  · rintro (hcut | ⟨hoff, hpar⟩)
    · exact (cellCenter_off_realCarrier h.cut c hcut).elim
    · exact (realParity_cellCenter h.cut c hoff).symm.trans hpar

/-! ## Claim 3.2: a proper simple real curve and exactly two components -/

/-- The ordered directions required to calibrate the real left and right shores. -/
theorem IsShield.realCut_directions (h : IsShield S P i j k) :
    h.cut.d0 = AxisSign.negative ∧ h.cut.d1 = AxisSign.positive :=
  ⟨rfl, rfl⟩

/-- The explicit witness used by twoEndedPolyline_realization in Join.lean. Keeping
this witness explicit also lets us apply twoEndedPolyline_isProperMap. -/
noncomputable def IsShield.realParam (h : IsShield S P i j k) :
    ℝ → RealPlane.Plane :=
  RealPlane.gridInterpolation h.cut.cutPt

theorem IsShield.realParam_range (h : IsShield S P i j k) :
    Set.range h.realParam = h.realCut := by
  change Set.range (RealPlane.gridInterpolation h.cut.cutPt) =
    RealPlane.gridEdgeCarrier h.cut.isCutEdge
  exact (RealPlane.range_gridInterpolation h.cut.cutPt).trans
    (RealPlane.twoEndedGridCarrier_eq_segments h.cut).symm

/-- The incoming tail comes from the south at unit speed. -/
theorem IsShield.realParam_incoming (h : IsShield S P i j k)
    (t : ℝ) (ht : t ≤ 0) :
    h.realParam t = ((h.cut.X0 : ℝ), (h.cut.y0 : ℝ) + t) := by
  change RealPlane.gridInterpolation h.cut.cutPt t = _
  rw [RealPlane.gridInterpolation_cutPt_nonpos h.cut t ht]
  have hd : h.cut.d0 = AxisSign.negative := h.realCut_directions.1
  simp only [hd, AxisSign.coefficient, Int.cast_neg, Int.cast_one,
    neg_one_mul, sub_neg_eq_add]

/-- The outgoing tail goes to the north at unit speed. -/
theorem IsShield.realParam_outgoing (h : IsShield S P i j k)
    (t : ℝ) (ht : (h.cut.m : ℝ) ≤ t) :
    h.realParam t =
      ((h.cut.X1 : ℝ), (h.cut.y1 : ℝ) + (t - (h.cut.m : ℝ))) := by
  change RealPlane.gridInterpolation h.cut.cutPt t = _
  rw [RealPlane.gridInterpolation_cutPt_ge h.cut t ht]
  have hd : h.cut.d1 = AxisSign.positive := h.realCut_directions.2
  simp only [hd, AxisSign.coefficient, Int.cast_one, one_mul]

/-- Real Claim 3.2: the cut has a proper continuous injective parametrization,
and its strict shores satisfy the corrected real-plane Theorem B.3.

The unequal directions from discrete claim32 alone do not fix the
east/west calibration. The actual shield directions are south then north. -/
theorem IsShield.real_claim32 (h : IsShield S P i j k) :
    (∃ γ : ℝ → RealPlane.Plane,
      Continuous γ ∧ Function.Injective γ ∧
        IsProperMap γ ∧ Set.range γ = h.realCut) ∧
    CorrectedBThree h.cut (westAnchor h.cut) (eastAnchor h.cut) := by
  refine ⟨?_, theoremBThreeCorrected h.cut
    h.realCut_directions.1 h.realCut_directions.2
    (westAnchor_reference h.cut) (eastAnchor_reference h.cut)⟩
  refine ⟨h.realParam, ?_, ?_, ?_, h.realParam_range⟩
  · exact RealPlane.gridInterpolation_continuous h.cut.cutPt
  · exact RealPlane.gridInterpolation_injective h.cut.cutPt
      h.cut.cutPt_unitStep h.claim32.1
  · exact RealPlane.twoEndedPolyline_isProperMap h.cut

/-- The two complementary shores are distinct. -/
theorem IsShield.realCut_shores_ne (h : IsShield S P i j k) :
    RealStrictLeft h.cut ≠ RealStrictRight h.cut := by
  have hb := h.real_claim32.2
  intro heq
  obtain ⟨x, hx⟩ := hb.left_nonempty
  have hr : x ∈ RealStrictRight h.cut := heq ▸ hx
  exact Set.disjoint_left.mp hb.strict_shores_disjoint hx hr

/-- Exact classification of the connected components of the complement.
The reverse implication supplies a component for each shore; together with
realCut_shores_ne, this gives exactly two components. -/
theorem IsShield.realCut_component_iff (h : IsShield S P i j k)
    (K : Set RealPlane.Plane) :
    (∃ x ∈ h.realCutᶜ, connectedComponentIn h.realCutᶜ x = K) ↔
      K = RealStrictLeft h.cut ∨ K = RealStrictRight h.cut := by
  have hb := h.real_claim32.2
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hb.component_classification x hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hb.left_nonempty
      refine ⟨x, ?_, hb.left_component x hx⟩
      change x ∈ (realCarrier h.cut)ᶜ
      rw [hb.complement_partition]
      exact Or.inl hx
    · obtain ⟨x, hx⟩ := hb.right_nonempty
      refine ⟨x, ?_, hb.right_component x hx⟩
      change x ∈ (realCarrier h.cut)ᶜ
      rw [hb.complement_partition]
      exact Or.inr hx

/-- The closed workspace is exactly the complement of the strict left shore. -/
theorem IsShield.realWorkspace_eq_compl_realStrictLeft
    (h : IsShield S P i j k) :
    h.realWorkspace = (RealStrictLeft h.cut)ᶜ := by
  classical
  have hb := h.real_claim32.2
  ext x
  change (x ∈ realCarrier h.cut ∨ x ∈ RealStrictRight h.cut) ↔
    x ∉ RealStrictLeft h.cut
  constructor
  · rintro (hon | hr) hl
    · rcases hl with ⟨hoff, _⟩
      exact hoff hon
    · exact Set.disjoint_left.mp hb.strict_shores_disjoint hl hr
  · intro hn
    by_cases hon : x ∈ realCarrier h.cut
    · exact Or.inl hon
    · have hs : x ∈ RealStrictLeft h.cut ∪ RealStrictRight h.cut := by
        rw [← hb.complement_partition]
        exact hon
      rcases hs with hl | hr
      · exact (hn hl).elim
      · exact Or.inr hr

theorem IsShield.realWorkspace_isClosed (h : IsShield S P i j k) :
    IsClosed h.realWorkspace := by
  rw [h.realWorkspace_eq_compl_realStrictLeft]
  exact (realStrictLeft_isOpen h.cut).isClosed_compl

/-- A workspace containing the cut cannot itself be a component of the
cut complement: it is not even a subset of that complement. -/
theorem IsShield.realWorkspace_not_subset_cutComplement
    (h : IsShield S P i j k) :
    ¬ h.realWorkspace ⊆ h.realCutᶜ := by
  intro hsub
  have hx : realPoint (h.cut.cutPt 0) ∈ h.realCut :=
    (h.realPoint_mem_realCut_iff (h.cut.cutPt 0)).mpr ⟨0, rfl⟩
  exact (hsub (h.realCut_subset_realWorkspace hx)) hx

/-- Concrete counterexample to calling a closed shore a component of the
complement (S30/S33): for the upward line c(t) = (0,t), its closed right
shore contains the origin, which also lies on the line. -/
theorem verticalClosedShore_not_subset_complement :
    ¬ ({z : RealPlane.Plane | (0 : ℝ) ≤ z.1} ⊆
      ({z : RealPlane.Plane | z.1 = 0})ᶜ) := by
  intro hsub
  have hright : ((0, 0) : RealPlane.Plane) ∈
      {z : RealPlane.Plane | (0 : ℝ) ≤ z.1} := by
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hoff := hsub hright
  exact hoff rfl

/-! ## Claim 3.3, with the visibility repair MRW20-S02 -/

/-- The stronger strict-left form of real Claim 3.3. -/
theorem IsShield.real_claim33_strictLeft
    (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support,
      realPoint (scale4Position x) ∈ RealStrictLeft h.cut) ∧
    ∀ n ≤ i,
      realPoint (scale4Position (pathPos P n)) ∈ RealStrictLeft h.cut := by
  constructor
  · intro x hx
    exact (strictLeft_realPoint_iff h.cut).mp ((h.claim33 hP).1 x hx)
  · intro n hn
    exact (strictLeft_realPoint_iff h.cut).mp ((h.claim33 hP).2 n hn)

/-- Real Claim 3.3: every seed and prefix tile position is outside the
closed right workspace. This transfers the existing discrete Claim 3.3. -/
theorem IsShield.real_claim33
    (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    (∀ x ∈ S.seed.support,
      realPoint (scale4Position x) ∉ h.realWorkspace) ∧
    ∀ n ≤ i,
      realPoint (scale4Position (pathPos P n)) ∉ h.realWorkspace := by
  constructor
  · intro x hx hreal
    exact (h.claim33_not_workspace hP).1 x hx
      ((h.mem_workspace_iff_realWorkspace (scale4Position x)).mpr hreal)
  · intro n hn hreal
    exact (h.claim33_not_workspace hP).2 n hn
      ((h.mem_workspace_iff_realWorkspace
        (scale4Position (pathPos P n))).mpr hreal)

/-- Real Claim 3.3 in the printed set-inclusion form.

The set inside the image is dom(seed) union the positions of P_0,...,P_i.
The shield inequalities ensure all these prefix indices are valid.
-/
theorem IsShield.real_claim33_subset
    (h : IsShield S P i j k) (hP : ProduciblePath S P) :
    ((fun x => realPoint (scale4Position x)) ''
      (S.seed.support ∪ {x | ∃ n ≤ i, pathPos P n = x})) ⊆
        (h.realWorkspace)ᶜ := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with hx | ⟨n, hn, rfl⟩
  · exact (h.real_claim33 hP).1 x hx
  · exact (h.real_claim33 hP).2 n hn

end Tile.MRW20
