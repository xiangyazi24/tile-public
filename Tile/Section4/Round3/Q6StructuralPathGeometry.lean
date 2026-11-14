/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralGuide
public import Tile.Section4.Round3.Q6StructuralBackwrite
public import Tile.Section4.Round3.Q6StructuralTail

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

namespace Tile.Section4.Round3.Q6StructuralPathGeometry

open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt)
open Tile.Section4.Round3.Q6StructuralGuide (axisSegment polyline)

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

private theorem signedStep_injective (a d : Int) :
    Function.Injective
      (fun i : Nat => a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int)) := by
  intro i j h
  by_cases hd : 0 < d <;> simp [hd] at h
  all_goals omega

/-- A unit interpolation step lies between the source coordinate and its target.
The strict lower index bound also rules out the starting coordinate. -/
private theorem signedStep_bounds (a d : Int) (i : Nat) (hi : i < d.natAbs) :
    min a (a + d) ≤ a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≤ max a (a + d) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≠ a := by
  cases d with
  | ofNat n =>
      change i < n at hi
      have he : Int.ofNat n = (n : Int) := rfl
      rw [he]
      have hd : 0 < (n : Int) := by omega
      simp only [hd, ite_true, one_mul]
      constructor
      · exact le_trans (min_le_left _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_right _ _)
      · omega
  | negSucc n =>
      change i < n + 1 at hi
      have he : Int.negSucc n = -((n : Int) + 1) := rfl
      rw [he]
      have hd : ¬ 0 < -((n : Int) + 1) := by omega
      simp only [hd, ite_false, neg_one_mul]
      constructor
      · exact le_trans (min_le_right _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_left _ _)
      · omega

private theorem signedStep_halfBounds (a d : Int) (i : Nat) (hi : i < d.natAbs) :
    min (a + (if 0 < d then 1 else -1)) (a + d) ≤ a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≤ max (a + (if 0 < d then 1 else -1)) (a + d) ∧
    a + (if 0 < d then 1 else -1) * ((i + 1 : Nat) : Int) ≠ a := by
  cases d with
  | ofNat n =>
      change i < n at hi
      have he : Int.ofNat n = (n : Int) := rfl
      rw [he]
      have hd : 0 < (n : Int) := by omega
      simp only [hd, ite_true, one_mul]
      constructor
      · exact le_trans (min_le_left _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_right _ _)
      · omega
  | negSucc n =>
      change i < n + 1 at hi
      have he : Int.negSucc n = -((n : Int) + 1) := rfl
      rw [he]
      have hd : ¬ 0 < -((n : Int) + 1) := by omega
      simp only [hd, ite_false, neg_one_mul]
      constructor
      · exact le_trans (min_le_right _ _) (by omega)
      constructor
      · exact le_trans (by omega) (le_max_left _ _)
      · omega

/-- Every half-open source segment is injective as a list of cells. This is an
affine-coordinate argument and does not enumerate either endpoints or cells. -/
theorem axisSegment_nodup (a b : Pt) : (axisSegment a b).Nodup := by
  dsimp only [axisSegment]
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false]
    refine List.Nodup.map ?_ List.nodup_range
    intro i j h
    exact signedStep_injective a.1 (b.1 - a.1) (congrArg Prod.fst h)
  · simp only [hx, ite_false]
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.1 (b.2.1 - a.2.1)
        (congrArg (fun q : Pt => q.2.1) h)
    · simp only [hy, ite_true, ite_false]
      refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      exact signedStep_injective a.2.2 (b.2.2 - a.2.2)
        (congrArg (fun q : Pt => q.2.2) h)

/-- The closed coordinate box spanned by two source waypoints. Source segments
use a half-open subset of this box; `axisSegment_ne_start` records that cut. -/
def InBox (a b q : Pt) : Prop :=
  min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 ∧
  min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 ∧
  min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- The first integer step selected by the source interpolator. On nonempty
segments this is their first cell; it is used only to specify a tight range. -/
def firstStep (a b : Pt) : Pt :=
  if b.1 - a.1 != 0 then
    (a.1 + (if 0 < b.1 - a.1 then 1 else -1), a.2.1, a.2.2)
  else if b.2.1 - a.2.1 != 0 then
    (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1), a.2.2)
  else
    (a.1, a.2.1, a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1))

/-- Every interpolated cell lies in the box from the first unit step to the
endpoint. These tighter boxes separate adjacent segments without cell expansion. -/
theorem axisSegment_inHalfBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox (firstStep a b) b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_halfBounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    dsimp only [firstStep]
    simp only [hx, ite_true, ite_false]
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_halfBounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      dsimp only [firstStep]
      simp only [hx, hy, ite_true, ite_false]
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_halfBounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      dsimp only [firstStep]
      simp only [hx, hy, ite_true, ite_false]
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

/-- A half-open source segment never repeats its starting waypoint. This is
needed at adjacent segment cuts, where closed endpoint boxes can intersect. -/
theorem axisSegment_ne_start (a b q : Pt) (hq : q ∈ axisSegment a b) : q ≠ a := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    intro heq
    exact (signedStep_bounds a.1 (b.1 - a.1) i hi).2.2 (congrArg Prod.fst heq)
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi).2.2
        (congrArg (fun q : Pt => q.2.1) heq)
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      intro heq
      exact (signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi).2.2
        (congrArg (fun q : Pt => q.2.2) heq)

/-! ## Segment separation and the actual source paths -/

/-- Two closed integer boxes are separated along at least one coordinate.
This finite source-waypoint condition implies disjointness of all interpolated
cells, regardless of segment lengths. -/
def BoxesApart (a b c d : Pt) : Prop :=
  max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
  max a.2.1 b.2.1 < min c.2.1 d.2.1 ∨ max c.2.1 d.2.1 < min a.2.1 b.2.1 ∨
  max a.2.2 b.2.2 < min c.2.2 d.2.2 ∨ max c.2.2 d.2.2 < min a.2.2 b.2.2

instance (a b c d : Pt) : Decidable (BoxesApart a b c d) := by
  unfold BoxesApart
  infer_instance

/-- The tight half-open cell boxes of two source segments are disjoint. -/
def SegmentApart (ab cd : Pt × Pt) : Prop :=
  BoxesApart (firstStep ab.1 ab.2) ab.2 (firstStep cd.1 cd.2) cd.2

instance (ab cd : Pt × Pt) : Decidable (SegmentApart ab cd) := by
  unfold SegmentApart
  infer_instance

/-- A separation of segment boxes excludes every shared source cell. -/
theorem axisSegment_disjoint (ab cd : Pt × Pt) (h : SegmentApart ab cd) :
    List.Disjoint (axisSegment ab.1 ab.2) (axisSegment cd.1 cd.2) := by
  apply List.disjoint_left.mpr
  intro q hq hr
  have hq := axisSegment_inHalfBox ab.1 ab.2 q hq
  have hr := axisSegment_inHalfBox cd.1 cd.2 q hr
  unfold InBox at hq hr
  unfold SegmentApart BoxesApart at h
  rcases h with h | h | h | h | h | h <;> omega

/-- Pairwise source-segment separation plus each segment's affine injectivity
proves that the full interpolated path has no repeated cell. -/
theorem pairSegments_nodup (segments : List (Pt × Pt))
    (h : segments.Pairwise SegmentApart) :
    (segments.flatMap (fun ab => axisSegment ab.1 ab.2)).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨fun ab _ => axisSegment_nodup ab.1 ab.2,
    h.imp (fun {ab cd} hab => axisSegment_disjoint ab cd hab)⟩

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
    Q6StructuralTail.markerPoints =
      (markerCorners.zip markerCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  rfl

/-- The sixty-three guide roles and their fork are exactly the half-open source
segments after LO. This identity leaves the segment interpolator opaque. -/
private theorem guide_source_segments :
    Q6StructuralGuide.guidePoints.drop 1 =
      (guideCorners.zip guideCorners.tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  exact polyline_drop_one_eq_pairSegments guideCorners

/-- The eight original BACKWRITE pieces meet at shared source waypoints. Their
concatenation is the single seventy-eight-segment source path, not a cell table. -/
private theorem backwrite_source_segments :
    Q6StructuralBackwrite.backwritePoints =
      (Q6StructuralBackwrite.waypoints.zip Q6StructuralBackwrite.waypoints.tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  unfold Q6StructuralBackwrite.backwritePoints
  simp only [Q6StructuralBackwrite.part0, Q6StructuralBackwrite.part1,
    Q6StructuralBackwrite.part2, Q6StructuralBackwrite.part3,
    Q6StructuralBackwrite.part4, Q6StructuralBackwrite.part5,
    Q6StructuralBackwrite.part6, Q6StructuralBackwrite.part7,
    Q6StructuralBackwrite.part, polyline_drop_one_eq_pairSegments]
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
    (Q6StructuralBackwrite.waypoints.zip Q6StructuralBackwrite.waypoints.tail).Pairwise
      SegmentApart := by decide

/-- The actual ninety-cell marker source path has no repeated position. This
supplies the prefix-freshness invariant for its post-LO route. -/
theorem markerPoints_nodup : Q6StructuralTail.markerPoints.Nodup := by
  rw [marker_source_segments]
  exact pairSegments_nodup _ marker_segments_apart

/-- The actual guide roles and final fork have no repeated position after LO. -/
theorem guidePoints_drop_one_nodup : (Q6StructuralGuide.guidePoints.drop 1).Nodup := by
  rw [guide_source_segments]
  exact pairSegments_nodup _ guide_segments_apart

/-- The actual 534-cell BACKWRITE source path has no repeated position. This
supplies the prefix-freshness invariant for the trigger detour. -/
theorem backwritePoints_nodup : Q6StructuralBackwrite.backwritePoints.Nodup := by
  rw [backwrite_source_segments]
  exact pairSegments_nodup _ backwrite_segments_apart

/-- The double source stays in its fixed x/z rectangle. Its three arithmetic
runs and three explicit turning cells establish this without role enumeration. -/
theorem doublePoints_rectangle (y : Int) (q : Pt)
    (hq : q ∈ Q6StructuralTail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Q6StructuralTail.doublePoints, List.mem_append] at hq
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
theorem marker_z_neg (q : Pt) (hq : q ∈ Q6StructuralTail.markerPoints) : q.2.2 < 0 := by
  have hb : ∀ ab ∈ markerCorners.zip markerCorners.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 := by decide
  rw [marker_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- Every trigger-detour source cell has negative z. The trigger's no-tail
transition removes the double rectangle from its incoming occupied prefix. -/
theorem backwrite_z_neg (q : Pt) (hq : q ∈ Q6StructuralBackwrite.backwritePoints) :
    q.2.2 < 0 := by
  have hb : ∀ ab ∈ Q6StructuralBackwrite.waypoints.zip Q6StructuralBackwrite.waypoints.tail,
      max (firstStep ab.1 ab.2).2.2 ab.2.2.2 < 0 := by decide
  rw [backwrite_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  exact lt_of_le_of_lt hr.2.2.2.2.2 (hb ab hab)

/-- The marker turns across the double path's x range only below its z range.
This separates all ninety marker cells from either written-bit double path. -/
theorem marker_avoids_double_rectangle (q : Pt)
    (hq : q ∈ Q6StructuralTail.markerPoints) :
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
  unfold InBox at hr
  rcases hb with hb | hb | hb | hb <;> omega

/-- All guide cells and the fork lie at x at least eight and nonnegative z.
These bounds separate them from native return and either negative-z detour. -/
theorem guide_bounds (q : Pt) (hq : q ∈ Q6StructuralGuide.guidePoints.drop 1) :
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
theorem guide_avoids_blockers (q : Pt) (hq : q ∈ Q6StructuralGuide.guidePoints.drop 1) :
    q ≠ (31,1,1) ∧ q ≠ (31,2,0) := by
  have hb : ∀ ab ∈ guideCorners.zip guideCorners.tail,
      ¬ InBox (firstStep ab.1 ab.2) ab.2 (31,1,1) ∧
      ¬ InBox (firstStep ab.1 ab.2) ab.2 (31,2,0) := by
    unfold InBox
    decide
  rw [guide_source_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  constructor
  · intro he
    exact (hb ab hab).1 (he ▸ hr)
  · intro he
    exact (hb ab hab).2 (he ▸ hr)

private theorem getElem_prefix_fresh {xs : List Pt} (h : xs.Nodup)
    {i : Nat} (hi : i < xs.length) : xs[i] ∉ xs.take i := by
  intro hm
  rw [List.mem_take_iff_getElem] at hm
  obtain ⟨j, hj, he⟩ := hm
  have hij : j = i := h.getElem_inj_iff.mp he
  omega

/-- A marker role is fresh relative to all earlier marker source roles. This is
an unconditional source-indexed premise for the marker interior LocalSteps. -/
theorem marker_prefix_fresh (i : Fin 90) :
    Q6StructuralTail.markerPoint i ∉ Q6StructuralTail.markerPoints.take i.val := by
  exact getElem_prefix_fresh markerPoints_nodup
    (by simpa [Q6StructuralTail.marker_length] using i.isLt)

/-- A BACKWRITE role is fresh relative to all earlier trigger-detour roles. -/
theorem backwrite_prefix_fresh (i : Fin 534) :
    Q6StructuralBackwrite.backwritePoint i ∉
      Q6StructuralBackwrite.backwritePoints.take i.val := by
  exact getElem_prefix_fresh backwritePoints_nodup
    (by simpa [Q6StructuralBackwrite.backwrite_length] using i.isLt)

/-- A patched guide role's position is fresh relative to earlier guide roles.
The already placed LO is outside this strict guide prefix. -/
theorem guide_prefix_fresh (i : Fin 63) :
    Q6StructuralGuide.thisPoint i ∉
      (Q6StructuralGuide.guidePoints.drop 1).take i.val := by
  have hi : i.val < (Q6StructuralGuide.guidePoints.drop 1).length := by
    simp only [List.length_drop, Q6StructuralGuide.guide_length]
    omega
  have h := getElem_prefix_fresh guidePoints_drop_one_nodup hi
  simpa only [List.getElem_drop, Q6StructuralGuide.thisPoint,
    Q6StructuralGuide.sourcePoint, Nat.add_comm] using h

end Tile.Section4.Round3.Q6StructuralPathGeometry

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.polyline_drop_one_eq_pairSegments
#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.axisSegment_nodup
#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.axisSegment_inBox
#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.axisSegment_ne_start

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.axisSegment_inHalfBox

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.axisSegment_disjoint

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.pairSegments_nodup




#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.markerPoints_nodup

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.guidePoints_drop_one_nodup

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.backwritePoints_nodup

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.marker_prefix_fresh

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.backwrite_prefix_fresh

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.guide_prefix_fresh

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.marker_z_neg

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.backwrite_z_neg

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.marker_avoids_double_rectangle

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.guide_bounds

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.guide_avoids_blockers

#print axioms Tile.Section4.Round3.Q6StructuralPathGeometry.doublePoints_rectangle
