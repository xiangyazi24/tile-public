/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.SemanticGeometry
public import Tile.Construction.Prefix.PathGeometry

@[expose] public section


/-!
# Coordinate bounds of the odd Q6SER station cells

The seven odd station geometries `Q6serGen.qgeom g` are the source station cells
`Tile.Construction.Passes.Lift.SemanticGeometry.positions` (`ordinary_geometry`, `tail_geometry`,
`trigger_geometry`). This module proves the coordinate facts the receiver and intake separations
read off them (`Fits`: height from `-1` to `25`, depth at most `11`, the north rows, the slab `13 ≤
y ≤ 21`, `-2 ≤ z ≤ 0` and the cell `(·, 18, 1)`) piece by piece from the source constructors:

* the reader cells, the native store and the native return with their north shift, the double
  store and the two single cells, by their formulas;
* the marker and the guide, by their source corners: each half-open segment stays in the box
  from its first step to its end (`axisSegment_inHalfBox`), checked on the corner pairs;
* the BACKWRITE detour, by the bounds of its 78 source segments (`segBounds_of_mem`,
  `segLow_of_mem`).

No cell of a station is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationCellBounds

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.SemanticGeometry
open Tile.Construction.Prefix.NativeReturn (Pt)
open Tile.Construction.Prefix.PathGeometry (firstStep axisSegment_inHalfBox
  polyline_drop_one_eq_pairSegments)

/-- The coordinate facts of an odd Q6SER station cell `(x, y, z)`. -/
def Fits (x y z : ℤ) : Prop :=
  -1 ≤ y ∧ z ≤ 11 ∧ y ≤ 25 ∧ (19 ≤ y → -1 ≤ z → -1 ≤ x ∧ x ≤ 30) ∧ (25 ≤ y → z ≤ -2) ∧
    (13 ≤ y → y ≤ 21 → -2 ≤ z → z ≤ 0 → 2 ≤ x ∧ x ≤ 4 ∧ y ≤ 19) ∧ ¬(y = 18 ∧ z = 1)

/-- `Fits` for a position. -/
def CellFits (u : Position 3) : Prop := Fits (u 0) (u 1) (u 2)

/-- Every cell of a list fits. -/
def AllFits (L : List (Position 3)) : Prop := ∀ u ∈ L, CellFits u

theorem fits_pos {x y z : ℤ} (h : Fits x y z) : CellFits (pos x y z) := h

theorem fits_northShift {y a b c : ℤ} (h : Fits a (b + if y ≤ b then 1 else 0) c) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift y (pos a b c)) := h

theorem fits_point {q : Pt} (h : Fits q.1 q.2.1 q.2.2) : CellFits (pos q.1 q.2.1 q.2.2) :=
  fits_pos h

theorem allFits_append {A B : List (Position 3)} (hA : AllFits A) (hB : AllFits B) :
    AllFits (A ++ B) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hA u hu
  · exact hB u hu

theorem allFits_ite {c : Prop} [Decidable c] {A : List (Position 3)} (hA : AllFits A) :
    AllFits (if c then A else []) := by
  split
  · exact hA
  · intro u hu
    simp at hu

theorem allFits_singleton {u : Position 3} (h : CellFits u) : AllFits [u] := by
  intro v hv
  rw [List.mem_singleton] at hv
  subst hv
  exact h

/-! ## Segment boxes -/

/-- A sufficient condition, on the box from `f` to `b`, for all of its cells to fit. -/
def boxFitsB (f b : Pt) : Bool :=
  decide (-1 ≤ min f.2.1 b.2.1) && decide (max f.2.2 b.2.2 ≤ 11) && decide (max f.2.1 b.2.1 ≤ 25) &&
    (decide (max f.2.1 b.2.1 < 19) || decide (max f.2.2 b.2.2 < -1) ||
      (decide (-1 ≤ min f.1 b.1) && decide (max f.1 b.1 ≤ 30))) &&
    (decide (max f.2.1 b.2.1 < 25) || decide (max f.2.2 b.2.2 ≤ -2)) &&
    (decide (max f.2.1 b.2.1 < 13) || decide (21 < min f.2.1 b.2.1) ||
      decide (max f.2.2 b.2.2 < -2) || decide (0 < min f.2.2 b.2.2) ||
      (decide (2 ≤ min f.1 b.1) && decide (max f.1 b.1 ≤ 4) && decide (max f.2.1 b.2.1 ≤ 19))) &&
    (decide (max f.2.1 b.2.1 < 18) || decide (18 < min f.2.1 b.2.1) ||
      decide (max f.2.2 b.2.2 < 1) || decide (1 < min f.2.2 b.2.2))

/-- A cell of a half-open source segment fits when the box from its first step to its end does. -/
theorem fits_of_segment {a b q : Pt} (hq : q ∈ Tile.Construction.Prefix.Guide.axisSegment a b)
    (h : boxFitsB (firstStep a b) b = true) : Fits q.1 q.2.1 q.2.2 := by
  have hr := axisSegment_inHalfBox a b q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox] at hr
  simp only [boxFitsB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  generalize firstStep a b = f at hr h
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ := hr
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold Fits
  refine ⟨by omega, by omega, by omega, fun ha hb => ?_, fun ha => ?_, fun ha hb hc hd => ?_, ?_⟩
  · rcases h3 with (h3 | h3) | ⟨h3, h3'⟩ <;> omega
  · rcases h4 with h4 | h4 <;> omega
  · rcases h5 with (((h5 | h5) | h5) | h5) | ⟨⟨h5, h5'⟩, h5''⟩ <;> omega
  · rintro ⟨hy, hz⟩
    rcases h6 with ((h6 | h6) | h6) | h6 <;> omega

/-! ## The polyline pieces -/

/-- The guide cells after LO are the half-open segments of its source corners. -/
theorem guide_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.guideCorners.zip
      Tile.Construction.Prefix.PathGeometry.guideCorners.tail, boxFitsB (firstStep ab.1 ab.2) ab.2 =
          true := by
    decide
  have hg : Tile.Construction.Prefix.Guide.guidePoints = (7, 1, 0) ::
      Tile.Construction.Prefix.Guide.guidePoints.drop 1 := rfl
  rw [hg, List.mem_cons] at hq
  rcases hq with rfl | hq
  · change Fits 7 1 0
    unfold Fits
    omega
  · have hd : Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
        (Tile.Construction.Prefix.PathGeometry.guideCorners.zip
          Tile.Construction.Prefix.PathGeometry.guideCorners.tail).flatMap
            (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) :=
      polyline_drop_one_eq_pairSegments Tile.Construction.Prefix.PathGeometry.guideCorners
    rw [hd] at hq
    obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
    exact fits_of_segment hq (hb ab hab)

/-- The marker cells are the half-open segments of its source corners after LO. -/
theorem marker_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail,
      boxFitsB (firstStep ab.1 ab.2) ab.2 = true := by
    decide
  have hm : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
    rw [← polyline_drop_one_eq_pairSegments]
    rfl
  rw [hm] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  exact fits_of_segment hq (hb ab hab)

/-- The eight BACKWRITE pieces are the half-open segments of the 79 source waypoints. -/
private theorem backwrite_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- The BACKWRITE cells fit, by the bounds of the source segments. -/
theorem backwrite_points_fit (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  rw [backwrite_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox,
    Tile.Construction.Prefix.PathGeometry.firstStep] at hr
  obtain ⟨hneg, -, hy25, -, -⟩ := Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab
  obtain ⟨hlow, hy1⟩ := Tile.Construction.Prefix.Backwrite.segLow_of_mem hab
  generalize Tile.Geometry.Segments.firstStep ab.1 ab.2 = f at hr hneg hy25 hlow hy1
  obtain ⟨hx0, hx1, hy0, hy1', hz0, hz1⟩ := hr
  unfold Fits
  rcases hlow with hl | hl <;> omega

/-! ## The pieces of a station -/

theorem reader_fits (b : Bool) :
    AllFits (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)) := by
  intro u hu
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  cases b <;>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tile.Construction.Prefix.PrefixStructuralReader.readerPos,
        Tile.Construction.Prefix.PrefixStructuralReader.branchY, Bool.false_eq_true,
      ↓reduceIte] <;>
    exact fits_pos (by unfold Fits; omega)

/-- A native store cell after the north shift. -/
theorem rawStore_fits (b w : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w) q) := by
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.rawStore, List.mem_append,
      List.mem_cons, List.mem_map,
    List.mem_finRange, true_and, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals apply fits_northShift
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · have hi := i.isLt
    cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Tile.Construction.Prefix.Store.northRunCount, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      unfold Fits <;> (try split_ifs) <;> omega
  all_goals
    cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
      unfold Fits <;> omega

theorem store_fits (b w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.store b
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.store, List.mem_flatMap] at hu
  obtain ⟨q, hq, hu⟩ := hu
  have hraw := rawStore_fits b w q hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
    · exact hraw
  · simp only [List.mem_singleton] at hu
    subst hu
    exact hraw

/-- An entry of a run `List.range n` read as integers lies in `[0, n)`. -/
theorem castRange_bound {n : ℕ} {k : ℤ} (h : k ∈ ((List.range n : List ℕ) : List ℤ)) :
    0 ≤ k ∧ k < n := by
  simp only [List.mem_flatMap, List.bind_eq_flatMap, List.pure_def, List.mem_singleton,
    List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- A point of the odd native return. -/
theorem oddReturn_fits (w : Bool) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.NativeReturn.oddReturnPoints w) :
    Fits q.1 (q.2.1 + if Tile.Construction.Prefix.Store.sourceStoreY w ≤ q.2.1 then 1 else 0)
        q.2.2 := by
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold Tile.Construction.Prefix.NativeReturn.oddReturnPoints at hq
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at hq hY ⊢
  simp only [List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;>
      omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_singleton] at hq
    subst hq
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;> omega

theorem returning_fits (w : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.returning w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.returning, List.mem_flatMap,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, hu⟩ := hu
  have hq : Tile.Construction.Prefix.NativeReturn.returnPoint true w i ∈
      Tile.Construction.Prefix.NativeReturn.oddReturnPoints w :=
    List.getElem_mem i.isLt
  have hfit := oddReturn_fits w _ hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact fits_northShift hfit
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
  · simp only [List.mem_singleton] at hu
    subst hu
    exact fits_northShift hfit

/-- A point of the double store at height `y`. -/
theorem double_point (y : ℤ) (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.1 = y ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at hq
  rcases hq with ((((⟨k, hk, rfl⟩ | (rfl | rfl)) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) <;>
    dsimp only <;> refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> omega

theorem double_fits (w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.double
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.double, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  have hq : Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i ∈
      Tile.Construction.Prefix.Tail.doublePoints (Tile.Construction.Prefix.Store.sourceStoreY w +
          1) :=
    List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := double_point _ _ hq
  apply fits_point
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  generalize Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i = q
    at h1 h2 h3 h4 h5 ⊢
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at h3 hY
  unfold Fits
  omega

theorem marker_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.marker := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.marker, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (marker_points_fit _ (List.getElem_mem _))

theorem backwrite_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.backwrite := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite, List.mem_map,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (backwrite_points_fit _ (List.getElem_mem _))

theorem guide_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.guide := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.guide, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (guide_points_fit _ (List.getElem_mem _))

/-! ## The stations -/

/-- **Every cell of an odd station fits.** -/
theorem positions_fits (b w tail trigger : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  refine allFits_append (allFits_append (allFits_append (allFits_append (allFits_append
    (allFits_append (allFits_append (allFits_append (reader_fits b) (store_fits b w))
    (allFits_ite (double_fits w))) (returning_fits w)) (allFits_singleton ?_))
    (allFits_ite marker_fits)) (allFits_ite backwrite_fits)) guide_fits)
    (allFits_singleton (fits_pos (by unfold Fits; omega)))
  apply fits_northShift
  cases w <;>
    simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
    unfold Fits <;> omega

/-- **Every cell of the seven odd station geometries fits.** -/
theorem qgeom_fits {g : ℕ} (hg : g < 7) : AllFits (Q6serGen.qgeom g) := by
  have h7 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false false false =
        Q6serGen.qgeom 0 := ordinary_geometry false false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true false false =
        Q6serGen.qgeom 1 := ordinary_geometry true true
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true false false false =
        Q6serGen.qgeom 2 := ordinary_geometry true false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false true false false =
        Q6serGen.qgeom 3 := ordinary_geometry false true
    rw [← h]; exact positions_fits _ _ _ _
  · rw [← trigger_geometry]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false true false =
        Q6serGen.qgeom 5 := tail_geometry false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true true false =
        Q6serGen.qgeom 6 := tail_geometry true
    rw [← h]; exact positions_fits _ _ _ _

/-- The coordinate facts of a cell of an odd station geometry. -/
theorem qgeom_cell {g : ℕ} (hg : g < 7) {u : Position 3} (hu : u ∈ Q6serGen.qgeom g) :
    Fits (u 0) (u 1) (u 2) :=
  qgeom_fits hg u hu

end Tile.Construction.Prefix.StationCellBounds
