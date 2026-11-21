/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PolylineAdjacency
public import Tile.Construction.Prefix.SealLN
public import Tile.Construction.Prefix.ProbeTailRoutePt

@[expose] public section


/-!
# Seal non-backtracking from source waypoint geometry

A simple grid chain cannot have equal backward and forward directions at an
interior cell. We apply this general fact to the seal path augmented with its
producer and final outward neighbour. Simplicity is proved from disjoint
half-open segment boxes; adjacency comes from the existing affine segment API.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeTailSealGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.Guide (polyline axisSegment)
open Tile.Construction.Prefix.PathGeometry
open Tile.Construction.Prefix.PolylineAdjacency
open Tile.Construction.Prefix.ProbeTailRoutePt (cp)
open Tile.Construction.Prefix.SealLN (Phase points producer)

/-- The coordinate embedding retains every component of the source point. -/
private theorem cp_injective : Function.Injective cp := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  simp only [cp, pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- At three consecutive distinct cells of a unit grid chain, the middle
cell's backward and forward directions differ. No finite index check is used. -/
theorem chain_no_backtrack (xs : List Pt) (hn : xs.Nodup) (hc : Chain xs)
    (j : Nat) (hj : j + 2 < xs.length) :
    toward (xs[j+1]'(by omega)) (xs[j]'(by omega)) ≠
      toward (xs[j+1]'(by omega)) (xs[j+2]'hj) := by
  intro he
  have hleft := chain_indexed xs hc j (by omega)
  have hright := chain_indexed xs hc (j+1) (by omega)
  have hforward : nbr (cp (xs[j]'(by omega)))
      (toward (xs[j]'(by omega)) (xs[j+1]'(by omega))) = cp (xs[j+1]'(by omega)) :=
    hleft.geometry
  have hback : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j]'(by omega))) = cp (xs[j]'(by omega)) := by
    rw [hleft.2.2.2, ← hforward]
    exact nbr_nbr_opposite _ _
  have hnext : nbr (cp (xs[j+1]'(by omega)))
      (toward (xs[j+1]'(by omega)) (xs[j+2]'hj)) = cp (xs[j+2]'hj) :=
    hright.geometry
  rw [he] at hback
  have hp : (xs[j]'(by omega)) = xs[j+2]'hj :=
    cp_injective (hback.symm.trans hnext)
  have hi : j = j + 2 := hn.getElem_inj_iff.mp hp
  omega

/-- The final outward neighbour is exactly one `zp` step from the last source corner. -/
def exitPoint : Phase → Pt
  | .cap => (-2,1,-2)
  | .west => (-34,1,-2)
  | .head => (-1,1,1)

/-- Source waypoints with one pre-producer step and the final outward step.
The pre-producer waypoint makes the half-open expansion start at the producer. -/
def corners : Phase → List Pt
  | .cap => [(31,-17,14),(31,-16,14),(31,-15,14),(31,-15,-3),
      (32,-15,-3),(32,0,-3),(32,0,1),(32,1,1),(31,1,1),(31,0,1),
      (31,-1,1),(31,-1,-3),(-2,-1,-3),(-2,1,-3),(-2,1,-2)]
  | .west => [(-2,1,-3),(-2,1,-2),(-2,1,-1),(-2,2,-1),(-2,2,0),
      (-1,2,0),(-1,2,-2),(-3,2,-2),(-3,2,-3),(-34,2,-3),(-34,1,-3),(-34,1,-2)]
  | .head => [(-1,1,-2),(-2,1,-2),(-3,1,-2),(-3,0,-2),(-1,0,-2),
      (-1,0,0),(-1,1,0),(-1,1,1)]

/-- The half-open expansion is exactly the original source path with its two neighbours. -/
theorem source_segments (p : Phase) :
    producer p :: (points p ++ [exitPoint p]) =
      ((corners p).zip (corners p).tail).flatMap (fun ab => axisSegment ab.1 ab.2) := by
  rw [← polyline_drop_one_eq_pairSegments]
  cases p <;>
    simp only [corners, points, producer, exitPoint, polyline,
      List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append,
      List.append_nil, List.append_assoc] <;> rfl

/-- Only the fourteen, eleven, or seven waypoint boxes are compared here. -/
theorem segments_apart (p : Phase) :
    ((corners p).zip (corners p).tail).Pairwise SegmentApart := by
  cases p <;> decide

/-- The existing segment endpoint API checks joins at source corners. -/
theorem segments_good (p : Phase) :
    GoodSegments ((corners p).zip (corners p).tail) := by
  cases p <;> decide

/-- The augmented source path has no repeated cell, by affine segment injectivity. -/
theorem extended_nodup (p : Phase) : (producer p :: (points p ++ [exitPoint p])).Nodup := by
  rw [source_segments]
  exact pairSegments_nodup _ (segments_apart p)

/-- The augmented source path is a unit grid chain, by symbolic segment adjacency. -/
theorem extended_chain (p : Phase) : Chain (producer p :: (points p ++ [exitPoint p])) := by
  rw [source_segments]
  exact flatMap_axisSegment_chain _ (segments_good p)

end Tile.Construction.Prefix.ProbeTailSealGeometry
#print axioms Tile.Construction.Prefix.ProbeTailSealGeometry.chain_no_backtrack
#print axioms Tile.Construction.Prefix.ProbeTailSealGeometry.extended_nodup
#print axioms Tile.Construction.Prefix.ProbeTailSealGeometry.extended_chain
