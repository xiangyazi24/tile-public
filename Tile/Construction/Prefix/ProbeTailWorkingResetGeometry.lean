/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeTailSealGeometry
public import Tile.Construction.Prefix.WorkingReset

@[expose] public section


/-! Source waypoint geometry for the five working-reset paths. The waypoint
checks concern half-open segment boxes and their adjacent endpoints; indices
along the expanded paths remain symbolic. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeTailWorkingResetGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.Guide (polyline axisSegment)
open Tile.Construction.Prefix.PathGeometry
open Tile.Construction.Prefix.PolylineAdjacency
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.WorkingReset (producer finalDirection)

/-- One outward neighbour beyond the last source role. -/
def exitPoint : ResetPhase → Pt
  | .tail => (0,8,5)
  | .lowerFirst | .lowerMiddle => (-2,8,5)
  | .west => (-32,8,5)
  | .head => (0,18,-2)

/-- A pre-producer waypoint makes half-open segment expansion start at the
actual producer. Every subsequent waypoint comes from the source route. -/
def corners : ResetPhase → List Pt
  | .tail => [(0,0,0),(0,1,0),(0,2,0),(0,2,5),(1,2,5),(1,8,5),(0,8,5)]
  | .lowerFirst => [(0,8,6),(0,8,5),(0,8,4),(0,9,4),(-1,9,4),(-1,9,9),
      (-1,18,9),(-1,18,1),(0,18,1),(1,18,1),(1,18,-1),(-1,18,-1),
      (-1,8,-1),(-1,8,5),(-2,8,5)]
  | .lowerMiddle => [(0,8,6),(0,8,5),(0,8,4),(0,9,4),(-1,9,4),(-1,9,9),
      (-1,19,9),(-1,19,0),(0,19,0),(0,19,-1),(-1,19,-1),(-1,8,-1),
      (-1,8,5),(-2,8,5)]
  | .west => [(0,8,5),(-1,8,5),(-31,8,5),(-32,8,5)]
  | .head => [(0,8,4),(0,8,5),(0,8,6),(-2,8,6),(-2,8,11),
      (-2,24,11),(-2,24,4),(-2,25,4),(0,25,4),(2,25,4),
      (2,25,-1),(0,25,-1),(0,18,-1),(0,18,-2)]

private theorem west_points_segment :
    points .west = axisSegment (-1,8,5) (-31,8,5) := by
  simp [points, axisSegment]
  intro k hk
  omega

/-- The augmented waypoint expansion is the actual source path. -/
theorem source_segments (p : ResetPhase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap
        (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p with
  | west =>
    rw [west_points_segment]
    simp only [corners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.append_nil, List.append_assoc]
    rfl
  | _ =>
    simp only [corners, points, Tile.Construction.Prefix.Stitch.tailCorners,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners,
          Tile.Construction.Prefix.Stitch.lowerMiddleCorners,
      Tile.Construction.Prefix.Stitch.headCorners, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Pairwise boxes are checked only at the source waypoints. -/
theorem segments_apart (p : ResetPhase) :
    ((corners p).zip (corners p).tail).Pairwise SegmentApart := by
  cases p <;> decide

/-- Endpoint joins are checked only at the source waypoints. -/
theorem segments_good (p : ResetPhase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

theorem extended_nodup (p : ResetPhase) :
    (producer p :: (points p ++ [exitPoint p])).Nodup := by
  rw [source_segments]
  exact pairSegments_nodup _ (segments_apart p)

theorem extended_chain (p : ResetPhase) :
    Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailWorkingResetGeometry
#print axioms Tile.Construction.Prefix.ProbeTailWorkingResetGeometry.extended_nodup
#print axioms Tile.Construction.Prefix.ProbeTailWorkingResetGeometry.extended_chain
