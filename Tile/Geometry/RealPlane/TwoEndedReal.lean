/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang

Real-plane two sides of a two-ended cut: MRW20 Theorem B.3 in the corrected form required by
errata MRW20-S28/S30/S32/S33/S34 (`theoremBThreeCorrected`): the complement of the real carrier
(two closed vertical rays joined by the lattice core) is the disjoint union of the strict left and
right shores, each open, path-connected, nonempty, exactly one connected component, and the set of
points joined to a west (east) off-carrier reference point. Built on Join.lean. Drafts Pro
the source analysis, the source analysis; controller fixes: two subtype-membership `simpa` steps
replaced by `exact`.
-/

import Tile.Geometry.Planar.TwoEndedCutContact
import Tile.Geometry.RealPlane.Join
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic

namespace Tile
namespace Geometry
namespace Planar
namespace TwoEndedCut
namespace RealBridge

open Set Topology
open scoped BigOperators unitInterval
open RealPlane

abbrev RPoint := RealPlane.Plane

/-! ## The carrier -/

/-- The finite union of real segments represented by the micro core. -/
noncomputable def coreCarrier (κ : TwoEndedCut) : Set RPoint :=
  ⋃ i : Fin κ.m,
    segment ℝ (pointToReal (κ.core.pt i.1))
      (pointToReal (κ.core.pt (i.1 + 1)))

/-- The closed start ray, finite core, and closed end ray. -/
noncomputable def geometricCarrier (κ : TwoEndedCut) : Set RPoint :=
  (closedVerticalRay (κ.core.pt 0) κ.d0 ∪ coreCarrier κ) ∪
    closedVerticalRay (κ.core.pt κ.m) κ.d1

/-- The incidence presentation as the union of real cut-edge segments. -/
noncomputable def realCarrier (κ : TwoEndedCut) : Set RPoint :=
  gridEdgeCarrier κ.isCutEdge

abbrev OffCarrier (κ : TwoEndedCut) := {x : RPoint // x ∉ realCarrier κ}

noncomputable def realPoint (p : Point) : RPoint := pointToReal p

/-- Path joining in the real complement. -/
def RealJoined (κ : TwoEndedCut) (x y : RPoint) : Prop :=
  JoinedIn (realCarrier κ)ᶜ x y

/-- The incidence and geometric carrier presentations agree. -/
theorem realCarrier_eq_geometricCarrier (κ : TwoEndedCut) :
    realCarrier κ = geometricCarrier κ := by
  simpa [realCarrier, geometricCarrier, coreCarrier] using
    RealPlane.twoEndedGridCarrier_eq_geometric κ

/-- The finite middle is closed. -/
theorem coreCarrier_isClosed (κ : TwoEndedCut) : IsClosed (coreCarrier κ) := by
  unfold coreCarrier
  exact isClosed_iUnion_of_finite fun i =>
    RealPlane.segment_isClosed _ _

/-- The whole polygonal carrier is closed. -/
theorem realCarrier_isClosed (κ : TwoEndedCut) : IsClosed (realCarrier κ) := by
  rw [realCarrier_eq_geometricCarrier]
  exact ((RealPlane.closedVerticalRay_isClosed _ _).union
    (coreCarrier_isClosed κ)).union (RealPlane.closedVerticalRay_isClosed _ _)

/-- Continuous injective PL realization of the carrier. -/
theorem cutPt_realization_continuous (κ : TwoEndedCut) :
    ∃ γ : ℝ → RPoint, Continuous γ ∧ Function.Injective γ ∧
      Set.range γ = realCarrier κ := by
  obtain ⟨γ, hcont, hinj, hrange⟩ := RealPlane.twoEndedPolyline_realization κ
  refine ⟨γ, hcont, hinj, ?_⟩
  rw [realCarrier_eq_geometricCarrier]
  simpa [geometricCarrier, coreCarrier] using hrange

/-- Lattice points of the real carrier are exactly the cut points. -/
theorem realPoint_mem_realCarrier_iff (κ : TwoEndedCut) (p : Point) :
    realPoint p ∈ realCarrier κ ↔ κ.OnCut p := by
  rw [realPoint, realCarrier, RealPlane.pointToReal_mem_gridEdgeCarrier_iff]
  constructor
  · rintro ⟨e, he, hp⟩
    have hend := κ.cutEdge_endpoints he
    rcases hp with hp | hp
    · simpa only [hp] using hend.1
    · simpa only [hp] using hend.2
  · rintro ⟨z, hz⟩
    obtain ⟨e, he⟩ := UnitEdge.exists_traverses (κ.cutPt_unitStep z)
    refine ⟨e, ⟨z, he⟩, ?_⟩
    rcases he with ⟨hb, ht⟩ | ⟨hb, ht⟩
    · exact Or.inl (hb.symm.trans hz)
    · exact Or.inr (hb.symm.trans hz)

/-- A dual-cell centre is always off the carrier. -/
theorem cellCenter_off_realCarrier (κ : TwoEndedCut) (c : Cell) :
    cellCenter c ∉ realCarrier κ := by
  simpa only [realCarrier] using
    RealPlane.cellCenter_not_mem_gridEdgeCarrier κ.isCutEdge c

/-! ## Real parity -/

/-- Extend cell parity to the complement using the upper-right floor cell. -/
noncomputable def realParity (κ : TwoEndedCut) : OffCarrier κ → ZMod 2 :=
  fun x => κ.sideParity (floorCell x.1)

/-- Agreement at every dual-cell centre. -/
theorem realParity_cellCenter (κ : TwoEndedCut) (c : Cell)
    (hc : cellCenter c ∉ realCarrier κ) :
    realParity κ ⟨cellCenter c, hc⟩ = κ.sideParity c := by
  change κ.sideParity (floorCell (cellCenter c)) = κ.sideParity c
  rw [RealPlane.floorCell_cellCenter]

/-- Agreement at every off-cut lattice point. -/
theorem realParity_realPoint (κ : TwoEndedCut) {p : Point}
    (hp : ¬κ.OnCut p) :
    realParity κ ⟨realPoint p,
      by intro h; exact hp ((realPoint_mem_realCarrier_iff κ p).mp h)⟩ =
      κ.pointParity p := by
  change κ.sideParity (floorCell (pointToReal p)) = κ.sideParity p
  rw [RealPlane.floorCell_pointToReal]

/-- The real parity is locally constant on the complement. -/
theorem realParity_isLocallyConstant (κ : TwoEndedCut) :
    IsLocallyConstant (realParity κ) := by
  exact RealPlane.floorLabel_isLocallyConstant_gridEdgeCarrier
    κ.isCutEdge κ.sideParity (fun e he => κ.flank_parity_eq_of_not e he)

/-- Continuous map to the discrete two-point parity space. -/
theorem continuous_realParity (κ : TwoEndedCut) : Continuous (realParity κ) :=
  (realParity_isLocallyConstant κ).continuous

/-! ## Strict and closed shores -/

noncomputable def RealStrictLeft (κ : TwoEndedCut) : Set RPoint :=
  {x | ∃ hx : x ∉ realCarrier κ, realParity κ ⟨x, hx⟩ = κ.leftValue}

noncomputable def RealStrictRight (κ : TwoEndedCut) : Set RPoint :=
  {x | ∃ hx : x ∉ realCarrier κ, realParity κ ⟨x, hx⟩ = κ.leftValue + 1}

noncomputable def RealClosedLeft (κ : TwoEndedCut) : Set RPoint :=
  realCarrier κ ∪ RealStrictLeft κ

noncomputable def RealClosedRight (κ : TwoEndedCut) : Set RPoint :=
  realCarrier κ ∪ RealStrictRight κ

@[simp] theorem mem_realStrictLeft_iff (κ : TwoEndedCut) (x : RPoint) :
    x ∈ RealStrictLeft κ ↔
      ∃ hx : x ∉ realCarrier κ, realParity κ ⟨x, hx⟩ = κ.leftValue := Iff.rfl

@[simp] theorem mem_realStrictRight_iff (κ : TwoEndedCut) (x : RPoint) :
    x ∈ RealStrictRight κ ↔
      ∃ hx : x ∉ realCarrier κ, realParity κ ⟨x, hx⟩ = κ.leftValue + 1 := Iff.rfl

/-- Image form used to transport openness from the complement subtype. -/
theorem realStrictLeft_eq_image (κ : TwoEndedCut) :
    RealStrictLeft κ =
      ((↑) : OffCarrier κ → RPoint) '' {x | realParity κ x = κ.leftValue} := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨⟨x, hx⟩, hp, rfl⟩
  · rintro ⟨x, hp, rfl⟩
    exact ⟨x.2, hp⟩

/-- Image form for the right shore. -/
theorem realStrictRight_eq_image (κ : TwoEndedCut) :
    RealStrictRight κ =
      ((↑) : OffCarrier κ → RPoint) '' {x | realParity κ x = κ.leftValue + 1} := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨⟨x, hx⟩, hp, rfl⟩
  · rintro ⟨x, hp, rfl⟩
    exact ⟨x.2, hp⟩

/-- The strict left shore is open. -/
theorem realStrictLeft_isOpen (κ : TwoEndedCut) : IsOpen (RealStrictLeft κ) := by
  rw [realStrictLeft_eq_image]
  have hopen : IsOpen (realCarrier κ)ᶜ := (realCarrier_isClosed κ).isOpen_compl
  have hmap : IsOpenMap ((↑) : OffCarrier κ → RPoint) := by
    exact hopen.isOpenMap_subtype_val
  exact hmap _ ((realParity_isLocallyConstant κ).isOpen_fiber κ.leftValue)

/-- The strict right shore is open. -/
theorem realStrictRight_isOpen (κ : TwoEndedCut) : IsOpen (RealStrictRight κ) := by
  rw [realStrictRight_eq_image]
  have hopen : IsOpen (realCarrier κ)ᶜ := (realCarrier_isClosed κ).isOpen_compl
  have hmap : IsOpenMap ((↑) : OffCarrier κ → RPoint) := by
    exact hopen.isOpenMap_subtype_val
  exact hmap _ ((realParity_isLocallyConstant κ).isOpen_fiber (κ.leftValue + 1))

/-- Every off-carrier point has one of the two parity labels. -/
theorem real_compl_eq_strict_shores
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) :
    (realCarrier κ)ᶜ = RealStrictLeft κ ∪ RealStrictRight κ := by
  ext x
  constructor
  · intro hx
    have hlabels : ∀ a b : ZMod 2, a = b ∨ a = b + 1 := by decide
    rcases hlabels (realParity κ ⟨x, hx⟩) κ.leftValue with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

/-- The two strict shores are disjoint. -/
theorem real_strict_shores_disjoint (κ : TwoEndedCut) :
    Disjoint (RealStrictLeft κ) (RealStrictRight κ) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx, hl⟩ ⟨hx', hr⟩
  have hne : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  exact hne κ.leftValue (hl.symm.trans hr)

/-! ## Real paths from the dual graph -/

/-- Every off-carrier point joins the centre of its floor cell. -/
theorem exists_joined_cellCenter (κ : TwoEndedCut) {x : RPoint}
    (hx : x ∉ realCarrier κ) :
    ∃ c : Cell, RealJoined κ x (cellCenter c) := by
  refine ⟨floorCell x, ?_⟩
  exact RealPlane.joined_floorCellCenter_gridEdgeCarrier κ.isCutEdge hx

/-- Realize a dual adjacency by crossing its non-cut edge. -/
theorem joined_cellCenters_of_dualAdj (κ : TwoEndedCut) {c c' : Cell}
    (h : κ.DualAdj c c') : RealJoined κ (cellCenter c) (cellCenter c') := by
  obtain ⟨e, hne, hflank⟩ := κ.dualAdj_edge h
  have hj : RealJoined κ (cellCenter e.flankLo) (cellCenter e.flankHi) := by
    exact RealPlane.joined_cellCenters_across_gridEdgeCarrier κ.isCutEdge e hne
  rcases hflank with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hj
  · exact JoinedIn.symm hj

/-- Realize a finite dual walk by concatenating the centre paths. -/
theorem joined_cellCenters_of_dualReach (κ : TwoEndedCut) {c c' : Cell}
    (h : κ.DualReach c c') : RealJoined κ (cellCenter c) (cellCenter c') := by
  induction h with
  | refl => exact JoinedIn.refl (cellCenter_off_realCarrier κ c)
  | tail hreach hadj ih =>
      exact JoinedIn.trans ih (joined_cellCenters_of_dualAdj κ hadj)

/-- A real avoiding path has constant parity. -/
theorem realJoined_imp_realParity_eq
    (κ : TwoEndedCut) {x y : OffCarrier κ}
    (h : RealJoined κ x.1 y.1) : realParity κ x = realParity κ y := by
  have hsub : Joined x y := by
    exact (joinedIn_iff_joined (F := (realCarrier κ)ᶜ) x.2 y.2).mp h
  let γ : Path x y := hsub.somePath
  have hlocal : IsLocallyConstant (realParity κ ∘ γ) :=
    (realParity_isLocallyConstant κ).comp_continuous γ.continuous
  have heq :=
    hlocal.apply_eq_of_preconnectedSpace (0 : unitInterval) (1 : unitInterval)
  simpa only [Function.comp_def, Path.source, Path.target] using heq

/-- Main continuous/discrete correspondence. -/
theorem realJoined_iff_realParity_eq
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    (x y : OffCarrier κ) :
    RealJoined κ x.1 y.1 ↔ realParity κ x = realParity κ y := by
  constructor
  · exact realJoined_imp_realParity_eq κ
  · intro hxy
    change κ.sideParity (floorCell x.1) =
      κ.sideParity (floorCell y.1) at hxy
    have hxcenter :
        RealJoined κ x.1 (cellCenter (floorCell x.1)) := by
      exact RealPlane.joined_floorCellCenter_gridEdgeCarrier κ.isCutEdge x.2
    have hycenter :
        RealJoined κ y.1 (cellCenter (floorCell y.1)) := by
      exact RealPlane.joined_floorCellCenter_gridEdgeCarrier κ.isCutEdge y.2
    have hdual : κ.DualReach (floorCell x.1) (floorCell y.1) :=
      ((κ.g1_10 hmix).1 (floorCell x.1) (floorCell y.1)).mp hxy
    exact JoinedIn.trans hxcenter
      (JoinedIn.trans (joined_cellCenters_of_dualReach κ hdual)
        (JoinedIn.symm hycenter))

/-- Lattice-endpoint specialization of the main correspondence. -/
theorem realJoined_realPoint_iff_pointParity
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    {p q : Point} (hp : ¬κ.OnCut p) (hq : ¬κ.OnCut q) :
    RealJoined κ (realPoint p) (realPoint q) ↔
      κ.pointParity p = κ.pointParity q := by
  let xp : OffCarrier κ :=
    ⟨realPoint p, by intro h; exact hp ((realPoint_mem_realCarrier_iff κ p).mp h)⟩
  let xq : OffCarrier κ :=
    ⟨realPoint q, by intro h; exact hq ((realPoint_mem_realCarrier_iff κ q).mp h)⟩
  have hpcal : realParity κ xp = κ.pointParity p :=
    realParity_realPoint κ hp
  have hqcal : realParity κ xq = κ.pointParity q :=
    realParity_realPoint κ hq
  calc
    RealJoined κ (realPoint p) (realPoint q) ↔
        realParity κ xp = realParity κ xq :=
      realJoined_iff_realParity_eq κ hmix xp xq
    _ ↔ κ.pointParity p = κ.pointParity q := by rw [hpcal, hqcal]

/-! ## Path components and connected components -/

/-- A parity fibre is the path component of each of its points. -/
theorem pathComponentIn_eq_realStrictLeft
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    {x : RPoint} (hx : x ∈ RealStrictLeft κ) :
    pathComponentIn (realCarrier κ)ᶜ x = RealStrictLeft κ := by
  rcases hx with ⟨hxoff, hxpar⟩
  ext y
  change JoinedIn (realCarrier κ)ᶜ x y ↔ y ∈ RealStrictLeft κ
  constructor
  · intro hy
    have hyoff : y ∉ realCarrier κ := JoinedIn.target_mem hy
    have hpar := (realJoined_iff_realParity_eq κ hmix
      ⟨x, hxoff⟩ ⟨y, hyoff⟩).mp hy
    exact ⟨hyoff, hpar.symm.trans hxpar⟩
  · rintro ⟨hyoff, hypar⟩
    exact (realJoined_iff_realParity_eq κ hmix
      ⟨x, hxoff⟩ ⟨y, hyoff⟩).mpr (hxpar.trans hypar.symm)

/-- Right-fibre analogue. -/
theorem pathComponentIn_eq_realStrictRight
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    {x : RPoint} (hx : x ∈ RealStrictRight κ) :
    pathComponentIn (realCarrier κ)ᶜ x = RealStrictRight κ := by
  rcases hx with ⟨hxoff, hxpar⟩
  ext y
  change JoinedIn (realCarrier κ)ᶜ x y ↔ y ∈ RealStrictRight κ
  constructor
  · intro hy
    have hyoff : y ∉ realCarrier κ := JoinedIn.target_mem hy
    have hpar := (realJoined_iff_realParity_eq κ hmix
      ⟨x, hxoff⟩ ⟨y, hyoff⟩).mp hy
    exact ⟨hyoff, hpar.symm.trans hxpar⟩
  · rintro ⟨hyoff, hypar⟩
    exact (realJoined_iff_realParity_eq κ hmix
      ⟨x, hxoff⟩ ⟨y, hyoff⟩).mpr (hxpar.trans hypar.symm)

/-- The left label occurs in the real complement. -/
theorem realStrictLeft_nonempty
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) :
    (RealStrictLeft κ).Nonempty := by
  obtain ⟨c, hc⟩ := (κ.g1_10 hmix).2.1
  have hoff := cellCenter_off_realCarrier κ c
  refine ⟨cellCenter c, hoff, ?_⟩
  exact (realParity_cellCenter κ c hoff).trans hc

/-- The right label occurs in the real complement. -/
theorem realStrictRight_nonempty
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) :
    (RealStrictRight κ).Nonempty := by
  obtain ⟨c, hc⟩ := (κ.g1_10 hmix).2.2
  have hoff := cellCenter_off_realCarrier κ c
  refine ⟨cellCenter c, hoff, ?_⟩
  exact (realParity_cellCenter κ c hoff).trans hc

/-- The left parity fibre is path-connected. -/
theorem realStrictLeft_isPathConnected
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) :
    IsPathConnected (RealStrictLeft κ) := by
  obtain ⟨x, hxoff, hxpar⟩ := realStrictLeft_nonempty κ hmix
  rw [← pathComponentIn_eq_realStrictLeft κ hmix (x := x) ⟨hxoff, hxpar⟩]
  exact isPathConnected_pathComponentIn hxoff

/-- The right parity fibre is path-connected. -/
theorem realStrictRight_isPathConnected
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1) :
    IsPathConnected (RealStrictRight κ) := by
  obtain ⟨x, hxoff, hxpar⟩ := realStrictRight_nonempty κ hmix
  rw [← pathComponentIn_eq_realStrictRight κ hmix (x := x) ⟨hxoff, hxpar⟩]
  exact isPathConnected_pathComponentIn hxoff

/-- Relative path and connected components agree in an open subset of the plane. -/
theorem connectedComponentIn_eq_pathComponentIn_of_isOpen
    {F : Set RPoint} (hF : IsOpen F) {x : RPoint} (hx : x ∈ F) :
    connectedComponentIn F x = pathComponentIn F x := by
  letI : LocallyPathConnectedSpace F := hF.locallyPathConnectedSpace
  rw [connectedComponentIn_eq_image hx, ← pathComponent_eq_connectedComponent]
  ext y
  change (∃ yF : F, Joined (⟨x, hx⟩ : F) yF ∧ (yF : RPoint) = y) ↔
    JoinedIn F x y
  constructor
  · rintro ⟨yF, hjoin, rfl⟩
    exact (joinedIn_iff_joined hx yF.2).mpr hjoin
  · intro hjoin
    have hy : y ∈ F := JoinedIn.target_mem hjoin
    exact ⟨⟨y, hy⟩, (joinedIn_iff_joined hx hy).mp hjoin, rfl⟩

/-- The strict left shore is the connected component of each of its points. -/
theorem connectedComponentIn_eq_realStrictLeft
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    {x : RPoint} (hx : x ∈ RealStrictLeft κ) :
    connectedComponentIn (realCarrier κ)ᶜ x = RealStrictLeft κ := by
  rcases hx with ⟨hxoff, hxpar⟩
  rw [connectedComponentIn_eq_pathComponentIn_of_isOpen
    (realCarrier_isClosed κ).isOpen_compl hxoff]
  exact pathComponentIn_eq_realStrictLeft κ hmix ⟨hxoff, hxpar⟩

/-- The strict right shore is the connected component of each of its points. -/
theorem connectedComponentIn_eq_realStrictRight
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    {x : RPoint} (hx : x ∈ RealStrictRight κ) :
    connectedComponentIn (realCarrier κ)ᶜ x = RealStrictRight κ := by
  rcases hx with ⟨hxoff, hxpar⟩
  rw [connectedComponentIn_eq_pathComponentIn_of_isOpen
    (realCarrier_isClosed κ).isOpen_compl hxoff]
  exact pathComponentIn_eq_realStrictRight κ hmix ⟨hxoff, hxpar⟩

/-! ## Restriction to the lattice predicates -/

/-- Exact real/lattice restriction for strict left. -/
theorem strictLeft_realPoint_iff (κ : TwoEndedCut) {p : Point} :
    κ.StrictLeft p ↔ realPoint p ∈ RealStrictLeft κ := by
  constructor
  · rintro ⟨hp, hpar⟩
    have hr : realPoint p ∉ realCarrier κ := by
      intro h
      exact hp ((realPoint_mem_realCarrier_iff κ p).mp h)
    refine ⟨hr, ?_⟩
    exact (realParity_realPoint κ hp).trans hpar
  · rintro ⟨hr, hpar⟩
    have hp : ¬κ.OnCut p := by
      intro h
      exact hr ((realPoint_mem_realCarrier_iff κ p).mpr h)
    exact ⟨hp, (realParity_realPoint κ hp).symm.trans hpar⟩

/-- Exact real/lattice restriction for strict right. -/
theorem strictRight_realPoint_iff (κ : TwoEndedCut) {p : Point} :
    κ.StrictRight p ↔ realPoint p ∈ RealStrictRight κ := by
  constructor
  · rintro ⟨hp, hpar⟩
    have hr : realPoint p ∉ realCarrier κ := by
      intro h
      exact hp ((realPoint_mem_realCarrier_iff κ p).mp h)
    refine ⟨hr, ?_⟩
    exact (realParity_realPoint κ hp).trans hpar
  · rintro ⟨hr, hpar⟩
    have hp : ¬κ.OnCut p := by
      intro h
      exact hr ((realPoint_mem_realCarrier_iff κ p).mpr h)
    exact ⟨hp, (realParity_realPoint κ hp).symm.trans hpar⟩

/-- Boundary-inclusive left shore. -/
theorem closedLeft_realPoint_iff (κ : TwoEndedCut) {p : Point} :
    κ.ClosedLeft p ↔ realPoint p ∈ RealClosedLeft κ := by
  unfold TwoEndedCut.ClosedLeft RealClosedLeft
  rw [Set.mem_union, realPoint_mem_realCarrier_iff, ← strictLeft_realPoint_iff]

/-- Boundary-inclusive right shore. -/
theorem closedRight_realPoint_iff (κ : TwoEndedCut) {p : Point} :
    κ.ClosedRight p ↔ realPoint p ∈ RealClosedRight κ := by
  unfold TwoEndedCut.ClosedRight RealClosedRight
  rw [Set.mem_union, realPoint_mem_realCarrier_iff, ← strictRight_realPoint_iff]

/-! ## South-to-north orientation -/

/-- A reference point strictly west of every cut point. -/
def WestReference (κ : TwoEndedCut) (a : RPoint) : Prop :=
  a ∉ realCarrier κ ∧ ∀ z : ℤ, a.1 < (realPoint (κ.cutPt z)).1

/-- A reference point strictly east of every cut point. -/
def EastReference (κ : TwoEndedCut) (a : RPoint) : Prop :=
  a ∉ realCarrier κ ∧ ∀ z : ℤ, (realPoint (κ.cutPt z)).1 < a.1

private theorem not_onCut_of_column_lt_all (κ : TwoEndedCut) {x y : ℤ}
    (h : ∀ z : ℤ, x < (κ.cutPt z).1) (n : ℕ) :
    ¬κ.OnCut (x, y + (n : ℤ)) := by
  rintro ⟨z, hz⟩
  have hx := congrArg Prod.fst hz
  have := h z
  dsimp only at hx
  omega

private theorem not_onCut_of_column_gt_all (κ : TwoEndedCut) {x y : ℤ}
    (h : ∀ z : ℤ, (κ.cutPt z).1 < x) (n : ℕ) :
    ¬κ.OnCut (x, y + (n : ℤ)) := by
  rintro ⟨z, hz⟩
  have hx := congrArg Prod.fst hz
  have := h z
  dsimp only at hx
  omega

/-- West is left for the south-to-north orientation. -/
theorem westReference_mem_realStrictLeft
    (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {a : RPoint}
    (ha : WestReference κ a) :
    a ∈ RealStrictLeft κ := by
  let p : Point := floorCell a
  let q : ℕ → Point := fun n => (p.1, p.2 + (n : ℤ))
  have hcol : ∀ z : ℤ, p.1 < (κ.cutPt z).1 := by
    intro z
    change ⌊a.1⌋ < (κ.cutPt z).1
    apply RealPlane.floor_lt_int
    simpa only [realPoint, RealPlane.pointToReal_fst] using ha.2 z
  have hpx : p.1 < κ.X1 := by
    have h := hcol (κ.m : ℤ)
    rw [κ.cutPt_nat le_rfl] at h
    simpa only [TwoEndedCut.X1] using h
  have hoff : ∀ n, 0 ≤ n → ¬κ.OnCut (q n) := by
    intro n _
    exact not_onCut_of_column_lt_all κ hcol n
  have hcal := κ.g1_18_up hd0 hd1 p 0 (Or.inl rfl) q
    (fun n => rfl) hoff 0 le_rfl
  have hs : κ.StrictLeft p := by
    simpa [q] using hcal.2.1.mpr hpx
  refine ⟨ha.1, ?_⟩
  change κ.sideParity (floorCell a) = κ.leftValue
  simpa only [p, TwoEndedCut.pointParity] using hs.2

/-- East is right, calibrating one column beyond the floor cell. -/
theorem eastReference_mem_realStrictRight
    (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {a : RPoint}
    (ha : EastReference κ a) :
    a ∈ RealStrictRight κ := by
  let p : Point := floorCell a
  let pE : Point := (p.1 + 1, p.2)
  let q : ℕ → Point := fun n => (pE.1, pE.2 + (n : ℤ))
  have hcol : ∀ z : ℤ, (κ.cutPt z).1 < pE.1 := by
    intro z
    change (κ.cutPt z).1 < ⌊a.1⌋ + 1
    apply RealPlane.int_lt_floor_add_one
    simpa only [realPoint, RealPlane.pointToReal_fst] using ha.2 z
  have hpx : κ.X1 ≤ pE.1 := by
    have h := hcol (κ.m : ℤ)
    rw [κ.cutPt_nat le_rfl] at h
    simpa only [TwoEndedCut.X1] using h.le
  have hoff : ∀ n, 0 ≤ n → ¬κ.OnCut (q n) := by
    intro n _
    exact not_onCut_of_column_gt_all κ hcol n
  have hcal := κ.g1_18_up hd0 hd1 pE 0 (Or.inl rfl) q
    (fun n => rfl) hoff 0 le_rfl
  have hs : κ.StrictRight pE := by
    simpa [q] using hcal.2.2.mpr hpx
  let e : UnitEdge := .vertical pE
  have hne : ¬κ.isCutEdge e := by
    intro he
    rcases (κ.cutEdge_endpoints he).1 with ⟨z, hz⟩
    have hx : (κ.cutPt z).1 = pE.1 := congrArg Prod.fst hz
    exact (ne_of_lt (hcol z)) hx
  have hpar : κ.sideParity pE = κ.sideParity p := by
    have h := κ.flank_parity_eq_of_not e hne
    simpa [e, pE, UnitEdge.flankHi, UnitEdge.flankLo] using h
  refine ⟨ha.1, ?_⟩
  change κ.sideParity (floorCell a) = κ.leftValue + 1
  exact hpar.symm.trans (by
    simpa only [TwoEndedCut.pointParity] using hs.2)

/-! ### Canonical off-curve anchors -/

/-- A finite horizontal bound for the core and both vertical tails. -/
noncomputable def horizontalRadius (κ : TwoEndedCut) : ℤ :=
  (∑ n ∈ Finset.range (κ.m + 1), |(κ.core.pt n).1|) + 1

private theorem core_x_bounds (κ : TwoEndedCut) {n : ℕ} (hn : n ≤ κ.m) :
    -horizontalRadius κ < (κ.core.pt n).1 ∧
      (κ.core.pt n).1 < horizontalRadius κ := by
  have hterm := Finset.single_le_sum
    (f := fun r => |(κ.core.pt r).1|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hlo := neg_abs_le (κ.core.pt n).1
  have hhi := le_abs_self (κ.core.pt n).1
  unfold horizontalRadius
  constructor <;> linarith

/-- Every cut point lies strictly within the horizontal radius. -/
theorem cutPt_x_bounds (κ : TwoEndedCut) (z : ℤ) :
    -horizontalRadius κ < (κ.cutPt z).1 ∧
      (κ.cutPt z).1 < horizontalRadius κ := by
  rcases κ.cls z with ⟨hz, e⟩ | ⟨n, rfl, hn, e⟩ | ⟨hz, e⟩
  · rw [e]
    simpa [TwoEndedCut.X0] using core_x_bounds κ (n := 0) (Nat.zero_le _)
  · rw [e]
    exact core_x_bounds κ hn
  · rw [e]
    simpa [TwoEndedCut.X1] using core_x_bounds κ (n := κ.m) le_rfl

noncomputable def westAnchorPoint (κ : TwoEndedCut) : Point := (-horizontalRadius κ, 0)
noncomputable def eastAnchorPoint (κ : TwoEndedCut) : Point := (horizontalRadius κ, 0)
noncomputable def westAnchor (κ : TwoEndedCut) : RPoint := realPoint (westAnchorPoint κ)
noncomputable def eastAnchor (κ : TwoEndedCut) : RPoint := realPoint (eastAnchorPoint κ)

/-- The canonical west anchor is off the carrier and strictly west of every cut point. -/
theorem westAnchor_reference (κ : TwoEndedCut) : WestReference κ (westAnchor κ) := by
  constructor
  · intro hmem
    have hon := (realPoint_mem_realCarrier_iff κ (westAnchorPoint κ)).mp hmem
    rcases hon with ⟨z, hz⟩
    have hx := congrArg Prod.fst hz
    have hb := (cutPt_x_bounds κ z).1
    simp only [westAnchorPoint] at hx
    omega
  · intro z
    have hb := (cutPt_x_bounds κ z).1
    simpa [westAnchor, westAnchorPoint, realPoint] using (show
      ((-horizontalRadius κ : ℤ) : ℝ) < ((κ.cutPt z).1 : ℝ) by exact_mod_cast hb)

/-- The canonical east anchor is off the carrier and strictly east of every cut point. -/
theorem eastAnchor_reference (κ : TwoEndedCut) : EastReference κ (eastAnchor κ) := by
  constructor
  · intro hmem
    have hon := (realPoint_mem_realCarrier_iff κ (eastAnchorPoint κ)).mp hmem
    rcases hon with ⟨z, hz⟩
    have hx := congrArg Prod.fst hz
    have hb := (cutPt_x_bounds κ z).2
    simp only [eastAnchorPoint] at hx
    omega
  · intro z
    have hb := (cutPt_x_bounds κ z).2
    simpa [eastAnchor, eastAnchorPoint, realPoint] using (show
      (((κ.cutPt z).1 : ℤ) : ℝ) < ((horizontalRadius κ : ℤ) : ℝ) by exact_mod_cast hb)

/-- The corrected B.3 reference points always exist. -/
theorem exists_west_east_references (κ : TwoEndedCut) :
    ∃ aL aR : RPoint, WestReference κ aL ∧ EastReference κ aR :=
  ⟨westAnchor κ, eastAnchor κ, westAnchor_reference κ, eastAnchor_reference κ⟩

/-- The western component is exactly the set joined to a west reference. -/
theorem realStrictLeft_eq_joinedFrom_westReference
    (κ : TwoEndedCut) (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {a : RPoint} (ha : WestReference κ a) :
    RealStrictLeft κ = {x | x ∉ realCarrier κ ∧ RealJoined κ a x} := by
  have hmix : κ.d0 ≠ κ.d1 := by
    rw [hd0, hd1]
    decide
  rcases westReference_mem_realStrictLeft κ hd0 hd1 ha with ⟨haoff, hapar⟩
  ext x
  constructor
  · rintro ⟨hxoff, hxpar⟩
    refine ⟨hxoff, ?_⟩
    exact (realJoined_iff_realParity_eq κ hmix
      ⟨a, haoff⟩ ⟨x, hxoff⟩).mpr (hapar.trans hxpar.symm)
  · rintro ⟨hxoff, hjoin⟩
    have hp := (realJoined_iff_realParity_eq κ hmix
      ⟨a, haoff⟩ ⟨x, hxoff⟩).mp hjoin
    exact ⟨hxoff, hp.symm.trans hapar⟩

/-- The eastern component is exactly the set joined to an east reference. -/
theorem realStrictRight_eq_joinedFrom_eastReference
    (κ : TwoEndedCut) (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {a : RPoint} (ha : EastReference κ a) :
    RealStrictRight κ = {x | x ∉ realCarrier κ ∧ RealJoined κ a x} := by
  have hmix : κ.d0 ≠ κ.d1 := by
    rw [hd0, hd1]
    decide
  rcases eastReference_mem_realStrictRight κ hd0 hd1 ha with ⟨haoff, hapar⟩
  ext x
  constructor
  · rintro ⟨hxoff, hxpar⟩
    refine ⟨hxoff, ?_⟩
    exact (realJoined_iff_realParity_eq κ hmix
      ⟨a, haoff⟩ ⟨x, hxoff⟩).mpr (hapar.trans hxpar.symm)
  · rintro ⟨hxoff, hjoin⟩
    have hp := (realJoined_iff_realParity_eq κ hmix
      ⟨a, haoff⟩ ⟨x, hxoff⟩).mp hjoin
    exact ⟨hxoff, hp.symm.trans hapar⟩

/-! ## Corrected Theorem B.3 -/

/-- The strict shores are the two components; the closed shores add the carrier. -/
structure CorrectedBThree (κ : TwoEndedCut) (aL aR : RPoint) : Prop where
  carrier_closed : IsClosed (realCarrier κ)
  west_reference : WestReference κ aL
  east_reference : EastReference κ aR
  complement_partition : (realCarrier κ)ᶜ = RealStrictLeft κ ∪ RealStrictRight κ
  strict_shores_disjoint : Disjoint (RealStrictLeft κ) (RealStrictRight κ)
  left_nonempty : (RealStrictLeft κ).Nonempty
  right_nonempty : (RealStrictRight κ).Nonempty
  left_open : IsOpen (RealStrictLeft κ)
  right_open : IsOpen (RealStrictRight κ)
  left_pathConnected : IsPathConnected (RealStrictLeft κ)
  right_pathConnected : IsPathConnected (RealStrictRight κ)
  left_component : ∀ x ∈ RealStrictLeft κ,
    connectedComponentIn (realCarrier κ)ᶜ x = RealStrictLeft κ
  right_component : ∀ x ∈ RealStrictRight κ,
    connectedComponentIn (realCarrier κ)ᶜ x = RealStrictRight κ
  component_classification : ∀ x ∈ (realCarrier κ)ᶜ,
    connectedComponentIn (realCarrier κ)ᶜ x = RealStrictLeft κ ∨
      connectedComponentIn (realCarrier κ)ᶜ x = RealStrictRight κ
  left_anchor_description :
    RealStrictLeft κ = {x | x ∉ realCarrier κ ∧ RealJoined κ aL x}
  right_anchor_description :
    RealStrictRight κ = {x | x ∉ realCarrier κ ∧ RealJoined κ aR x}
  closed_left_is_boundary_union : RealClosedLeft κ = realCarrier κ ∪ RealStrictLeft κ
  closed_right_is_boundary_union : RealClosedRight κ = realCarrier κ ∪ RealStrictRight κ

/-- Corrected MRW20 Theorem B.3 for a south-to-north two-ended cut. -/
theorem theoremBThreeCorrected
    (κ : TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive)
    {aL aR : RPoint} (haL : WestReference κ aL) (haR : EastReference κ aR) :
    CorrectedBThree κ aL aR := by
  have hmix : κ.d0 ≠ κ.d1 := by
    rw [hd0, hd1]
    decide
  refine
    { carrier_closed := realCarrier_isClosed κ
      west_reference := haL
      east_reference := haR
      complement_partition := real_compl_eq_strict_shores κ hmix
      strict_shores_disjoint := real_strict_shores_disjoint κ
      left_nonempty := realStrictLeft_nonempty κ hmix
      right_nonempty := realStrictRight_nonempty κ hmix
      left_open := realStrictLeft_isOpen κ
      right_open := realStrictRight_isOpen κ
      left_pathConnected := realStrictLeft_isPathConnected κ hmix
      right_pathConnected := realStrictRight_isPathConnected κ hmix
      left_component := fun x hx => connectedComponentIn_eq_realStrictLeft κ hmix hx
      right_component := fun x hx => connectedComponentIn_eq_realStrictRight κ hmix hx
      component_classification := ?_
      left_anchor_description := realStrictLeft_eq_joinedFrom_westReference κ hd0 hd1 haL
      right_anchor_description := realStrictRight_eq_joinedFrom_eastReference κ hd0 hd1 haR
      closed_left_is_boundary_union := rfl
      closed_right_is_boundary_union := rfl }
  intro x hx
  rw [real_compl_eq_strict_shores κ hmix] at hx
  rcases hx with hx | hx
  · exact Or.inl (connectedComponentIn_eq_realStrictLeft κ hmix hx)
  · exact Or.inr (connectedComponentIn_eq_realStrictRight κ hmix hx)

/-- Canonical-anchor corollary of corrected B.3. -/
theorem theoremBThreeCorrected_canonical
    (κ : TwoEndedCut)
    (hd0 : κ.d0 = .negative) (hd1 : κ.d1 = .positive) :
    CorrectedBThree κ (westAnchor κ) (eastAnchor κ) :=
  theoremBThreeCorrected κ hd0 hd1 (westAnchor_reference κ) (eastAnchor_reference κ)

/-! ## MW17 local left/right claims -/

/-- The centres of the oriented flanks belong to their corresponding global shores. -/
theorem local_left_right_agrees
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    {p q : Point} (hstep : κ.IsCutStep p q) :
    cellCenter (leftCell p q) ∈ RealStrictLeft κ ∧
      cellCenter (rightCell p q) ∈ RealStrictRight κ := by
  have hcal := κ.g1_8.1 p q hstep
  have hLoff := cellCenter_off_realCarrier κ (leftCell p q)
  have hRoff := cellCenter_off_realCarrier κ (rightCell p q)
  exact
    ⟨⟨hLoff, (realParity_cellCenter κ _ hLoff).trans hcal.1⟩,
      ⟨hRoff, (realParity_cellCenter κ _ hRoff).trans hcal.2⟩⟩

/-- Component form of the local flank statement. -/
theorem local_left_right_components
    (κ : TwoEndedCut) (hmix : κ.d0 ≠ κ.d1)
    {p q : Point} (hstep : κ.IsCutStep p q) :
    connectedComponentIn (realCarrier κ)ᶜ (cellCenter (leftCell p q)) =
        RealStrictLeft κ ∧
      connectedComponentIn (realCarrier κ)ᶜ (cellCenter (rightCell p q)) =
        RealStrictRight κ := by
  obtain ⟨hL, hR⟩ := local_left_right_agrees κ hmix hstep
  exact
    ⟨connectedComponentIn_eq_realStrictLeft κ hmix hL,
      connectedComponentIn_eq_realStrictRight κ hmix hR⟩

/-- Reversal preserves the real carrier. -/
theorem realCarrier_reverse (κ : TwoEndedCut) :
    realCarrier κ.reverse = realCarrier κ := by
  unfold realCarrier
  exact RealPlane.gridEdgeCarrier_congr fun e => κ.reverse_isCutEdge e

/-- Reversal swaps the real strict shores. -/
theorem realStrictLeft_reverse (κ : TwoEndedCut) :
    RealStrictLeft κ.reverse = RealStrictRight κ := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨?_, ?_⟩
    · simpa only [realCarrier_reverse] using hx
    · change κ.reverse.sideParity (floorCell x) = κ.reverse.leftValue at hp
      change κ.sideParity (floorCell x) = κ.leftValue + 1
      rwa [κ.sideParity_reverse, κ.leftValue_reverse] at hp
  · rintro ⟨hx, hp⟩
    refine ⟨?_, ?_⟩
    · simpa only [realCarrier_reverse] using hx
    · change κ.reverse.sideParity (floorCell x) = κ.reverse.leftValue
      rw [κ.sideParity_reverse, κ.leftValue_reverse]
      exact hp

/-- Reversal swaps the other strict shore as well. -/
theorem realStrictRight_reverse (κ : TwoEndedCut) :
    RealStrictRight κ.reverse = RealStrictLeft κ := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨?_, ?_⟩
    · simpa only [realCarrier_reverse] using hx
    · change κ.reverse.sideParity (floorCell x) = κ.reverse.leftValue + 1 at hp
      change κ.sideParity (floorCell x) = κ.leftValue
      rw [κ.sideParity_reverse, κ.leftValue_reverse,
        zmod2_add_one_add_one] at hp
      exact hp
  · rintro ⟨hx, hp⟩
    refine ⟨?_, ?_⟩
    · simpa only [realCarrier_reverse] using hx
    · change κ.reverse.sideParity (floorCell x) = κ.reverse.leftValue + 1
      rw [κ.sideParity_reverse, κ.leftValue_reverse,
        zmod2_add_one_add_one]
      exact hp

/-- Reversal swaps the boundary-inclusive shores. -/
theorem realClosedLeft_reverse (κ : TwoEndedCut) :
    RealClosedLeft κ.reverse = RealClosedRight κ := by
  unfold RealClosedLeft RealClosedRight
  rw [realCarrier_reverse, realStrictLeft_reverse]

/-- Reversal swaps the other boundary-inclusive shore. -/
theorem realClosedRight_reverse (κ : TwoEndedCut) :
    RealClosedRight κ.reverse = RealClosedLeft κ := by
  unfold RealClosedLeft RealClosedRight
  rw [realCarrier_reverse, realStrictRight_reverse]

end RealBridge
end TwoEndedCut
end Planar
end Geometry
end Tile
