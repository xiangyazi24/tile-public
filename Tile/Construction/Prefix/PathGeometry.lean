/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Guide
public import Tile.Construction.Prefix.Backwrite
public import Tile.Construction.Prefix.Tail
public import Tile.Geometry.Segments

@[expose] public section


/-!
# Structural geometry of the Q6SER source polylines

The source interpolator excludes each segment's starting waypoint and includes
its endpoint. Keeping that convention through list concatenation lets the
post-LO routes use disjoint segment ranges instead of a census of source cells.
This module reasons about the existing `axisSegment` and `polyline` definitions;
it introduces no alternative runtime schedule.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)
open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Removing the initial waypoint leaves exactly the half-open segments between
successive source waypoints. The segment interpolator stays opaque in this
identity, so a long source path is joined at its waypoint boundaries. -/
theorem polyline_drop_one_eq_pairSegments (ps : List Pt) :
    (polyline ps).drop 1 =
      (ps.zip ps.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  induction ps with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest =>
          simpa only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero,
            List.tail_cons, List.zip_cons_cons, List.flatMap_cons] using
            congrArg (fun xs => axisSegment a b ++ xs) ih

/-! ## Segment facts (generic, from `Tile.Geometry.Segments`) -/

/-- The closed coordinate box spanned by two source waypoints (`Tile.Geometry.Segments.InBox`).
Source segments use a half-open subset of this box; `axisSegment_ne_start` records that cut. -/
abbrev InBox : Pt → Pt → Pt → Prop := Tile.Geometry.Segments.InBox

/-- Source interpolation stays in the endpoint box. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q :=
  Tile.Geometry.Segments.axisSegment_inBox a b q hq

/-- The first integer step selected by the source interpolator
(`Tile.Geometry.Segments.firstStep`). -/
abbrev firstStep : Pt → Pt → Pt := Tile.Geometry.Segments.firstStep

/-- Every interpolated cell lies in the box from the first unit step to the endpoint. -/
theorem axisSegment_inHalfBox (a b q : Pt) (hq : q ∈ axisSegment a b) :
    InBox (firstStep a b) b q :=
  Tile.Geometry.Segments.axisSegment_inHalfBox a b q hq

/-! ## Segment separation and the actual source paths -/

/-- The tight half-open cell boxes of two source segments are disjoint
(`Tile.Geometry.Segments.SegmentApart`). -/
abbrev SegmentApart : Pt × Pt → Pt × Pt → Prop := Tile.Geometry.Segments.SegmentApart

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup :=
  Tile.Geometry.Segments.pairSegments_nodup segments h

/-- The marker's original nine source corners, preceded by the LO waypoint.
Adding LO makes role zero the first half-open cell rather than dropping it. -/
def markerCorners : List Pt :=
  [(7,1,0), (7,1,-1), (7,1,-16), (-3,1,-16), (-3,18,-16),
   (-4,18,-16), (-4,0,-16), (8,0,-16), (8,0,-1), (8,1,-1)]

/-- The guide's thirteen original source waypoints, from LO through the fork. -/
def guideCorners : List Pt :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

/-- Exact marker source identity, retaining all ninety roles. Only the new
one-cell LO-to-role-zero segment is reduced; the other segments stay opaque. -/
private theorem marker_source_segments :
    Tile.Construction.Prefix.Tail.markerPoints =
      (markerCorners.zip markerCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  rfl

/-- The sixty-three guide roles and their fork are exactly the half-open source
segments after LO. This identity leaves the segment interpolator opaque. -/
private theorem guide_source_segments :
    Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  exact polyline_drop_one_eq_pairSegments guideCorners

/-- The eight original BACKWRITE pieces meet at shared source waypoints. Their
concatenation is the single seventy-eight-segment source path, not a cell table. -/
private theorem backwrite_source_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- Nine marker segment boxes are disjoint, including the preserved role-zero
segment. This finite check is over source corners, not ninety source cells. -/
private theorem marker_segments_apart :
    (markerCorners.zip markerCorners.tail).Pairwise SegmentApart := by decide

/-- Twelve guide segment boxes are disjoint, including the final fork. -/
private theorem guide_segments_apart :
    (guideCorners.zip guideCorners.tail).Pairwise SegmentApart := by decide

/-- Seventy-eight BACKWRITE segment boxes are disjoint. The checked objects are
source corner intervals; the 534 interpolated cells are never enumerated here. -/
private theorem backwrite_segments_apart :
    (Tile.Construction.Prefix.Backwrite.waypoints.zip
        Tile.Construction.Prefix.Backwrite.waypoints.tail).Pairwise
      SegmentApart := by decide

/-- The actual ninety-cell marker source path has no repeated position. This
supplies the prefix-freshness invariant for its post-LO route. -/
theorem markerPoints_nodup : Tile.Construction.Prefix.Tail.markerPoints.Nodup := by
  rw [marker_source_segments]
  exact pairSegments_nodup _ marker_segments_apart

/-- The actual guide roles and final fork have no repeated position after LO. -/
theorem guidePoints_drop_one_nodup : (Tile.Construction.Prefix.Guide.guidePoints.drop 1).Nodup := by
  rw [guide_source_segments]
  exact pairSegments_nodup _ guide_segments_apart

/-- The actual 534-cell BACKWRITE source path has no repeated position. This
supplies the prefix-freshness invariant for the trigger detour. -/
theorem backwritePoints_nodup : Tile.Construction.Prefix.Backwrite.backwritePoints.Nodup := by
  rw [backwrite_source_segments]
  exact pairSegments_nodup _ backwrite_segments_apart

/-- The double source stays in its fixed x/z rectangle. Its three arithmetic
runs and three explicit turning cells establish this without role enumeration. -/
theorem doublePoints_rectangle (y : Int) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega
  · simp only [List.mem_singleton] at hq
    subst q
    norm_num
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := List.mem_range.mp hk
    dsimp
    omega

/-- Every marker cell is below the plane occupied by the preceding native
return and the non-double station prefix. -/
theorem marker_z_neg (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) : q.2.2 <
    0 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 := by decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- Every trigger-detour source cell has negative z. The trigger's no-tail
transition removes the double rectangle from its incoming occupied prefix. -/
theorem backwrite_z_neg (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.2.2 < 0 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 :=
    fun _ hab => (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).1
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- The marker turns across the double path's x range only below its z range.
This separates all ninety marker cells from either written-bit double path. -/
theorem marker_avoids_double_rectangle (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    q.1 < 2 ∨ 4 < q.1 ∨ q.2.2 < -14 ∨ -1 < q.2.2 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 < 2 ∨
      4 < min (firstStep ab.1 ab.2).1 ab.2.1 ∨
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < -14 ∨
      -1 < min (firstStep ab.1 ab.2).2.2 ab.2.2.2 := by decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hb := hb ab hab
  simp only [InBox, Tile.Geometry.Segments.InBox] at hr
  rcases hb with hb | hb | hb | hb <;> omega

/-- All guide cells and the fork lie at x at least eight and nonnegative z.
These bounds separate them from native return and either negative-z detour. -/
theorem guide_bounds (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints.drop 1) :
    8 ≤ q.1 ∧ 0 ≤ q.2.2 := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      8 ≤ min (firstStep ab.1 ab.2).1 ab.2.1 ∧
      0 ≤ min (firstStep ab.1 ab.2).2.2 ab.2.2.2 := by decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact ⟨le_trans (hb ab hab).1 hr.1, le_trans (hb ab hab).2 hr.2.2.2.2.1⟩

/-- Both explicit fork blockers are outside all guide source segment boxes.
The selected blocker is already present before the station starts. -/
theorem guide_avoids_blockers (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints.drop
    1) :
    q ≠ (31,1,1) ∧ q ≠ (31,2,0) := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      ¬ InBox (firstStep ab.1 ab.2) ab.2 (31,1,1) ∧
      ¬ InBox (firstStep ab.1 ab.2) ab.2 (31,2,0) := by
    decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  constructor
  · intro he
    exact (hb ab hab).1 (he ▸ hr)
  · intro he
    exact (hb ab hab).2 (he ▸ hr)

/-- Every marker cell lies at x between -4 and 8. Checked on the ten source
corners: each segment box, from its first step to its end, is in that range. -/
theorem marker_x_bounds (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    -4 ≤ q.1 ∧ q.1 ≤ 8 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      -4 ≤ min (firstStep ab.1 ab.2).1 ab.2.1 ∧ max (firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 := by
    decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact ⟨le_trans (hb ab hab).1 hr.1, le_trans hr.2.1 (hb ab hab).2⟩

/-- Every BACKWRITE cell lies at x at most 8, by its seventy-eight source corners. -/
theorem backwrite_x_le (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.1 ≤ 8 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.Backwrite.waypoints.zip
      Tile.Construction.Prefix.Backwrite.waypoints.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 ≤ 8 :=
    fun _ hab => (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.1
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans hr.2.1 (hb ab hab)

/-- Every BACKWRITE cell lies at height at most 25, by its seventy-eight source corners. -/
theorem backwrite_y_le (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    q.2.1 ≤ 25 := by
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans hr.2.2.2.1 (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.2.1

/-- Every BACKWRITE cell lies at x at least -98, by its seventy-eight source corners. -/
theorem backwrite_x_ge (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    -98 ≤ q.1 := by
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact le_trans (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.2.2.1 hr.1

/-- No BACKWRITE cell is one of `Tile.Construction.Prefix.Backwrite.offCells`. -/
theorem backwrite_off (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints)
    (c : Pt) (hc : c ∈ Tile.Construction.Prefix.Backwrite.offCells) : q ≠ c := by
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hoff := (Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab).2.2.2.2 c hc
  rintro rfl
  simp only [Tile.Construction.Prefix.Backwrite.boxOff, Bool.not_eq_true', decide_eq_false_iff_not]
      at hoff
  exact hoff hr

/-- The guide stays at x at most 31, and on the plane x = 31 it is either at
height at least six or at the fork row y = 1, z = 0. Checked on the twelve
source segments. -/
theorem guide_east (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints.drop 1) :
    q.1 ≤ 31 ∧ (q.1 = 31 → 6 ≤ q.2.2 ∨ (q.2.1 = 1 ∧ q.2.2 = 0)) := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      max (firstStep ab.1 ab.2).1 ab.2.1 ≤ 31 ∧
      (max (firstStep ab.1 ab.2).1 ab.2.1 < 31 ∨
        6 ≤ min (firstStep ab.1 ab.2).2.2 ab.2.2.2 ∨
        ((firstStep ab.1 ab.2).2.1 = 1 ∧ ab.2.2.1 = 1 ∧
          (firstStep ab.1 ab.2).2.2 = 0 ∧ ab.2.2.2 = 0)) := by decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  obtain ⟨hmax, hcase⟩ := hb ab hab
  simp only [InBox, Tile.Geometry.Segments.InBox] at hr
  refine ⟨by omega, fun hx => ?_⟩
  rcases hcase with h | h | ⟨h1, h2, h3, h4⟩
  · omega
  · left; omega
  · right; constructor <;> omega

end Tile.Construction.Prefix.PathGeometry

#print axioms Tile.Construction.Prefix.PathGeometry.polyline_drop_one_eq_pairSegments
#print axioms Tile.Construction.Prefix.PathGeometry.axisSegment_inBox

#print axioms Tile.Construction.Prefix.PathGeometry.axisSegment_inHalfBox

#print axioms Tile.Construction.Prefix.PathGeometry.pairSegments_nodup




#print axioms Tile.Construction.Prefix.PathGeometry.markerPoints_nodup

#print axioms Tile.Construction.Prefix.PathGeometry.guidePoints_drop_one_nodup

#print axioms Tile.Construction.Prefix.PathGeometry.backwritePoints_nodup

#print axioms Tile.Construction.Prefix.PathGeometry.marker_z_neg

#print axioms Tile.Construction.Prefix.PathGeometry.backwrite_z_neg

#print axioms Tile.Construction.Prefix.PathGeometry.marker_avoids_double_rectangle

#print axioms Tile.Construction.Prefix.PathGeometry.guide_bounds

#print axioms Tile.Construction.Prefix.PathGeometry.guide_avoids_blockers

#print axioms Tile.Construction.Prefix.PathGeometry.doublePoints_rectangle
