/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G10RealSlot8Route
public import Tile.Section4.Round3.R5ChainTableEqsLiftPass

@[expose] public section


/-!
# The complete ordered typed TDN route

The local block identities are assembled by the same descending suffix
indices as the legacy route.  This proves an arbitrary-word geometry
identity; it does not inspect or enumerate a tile stock.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G10RealSlot8RouteOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-- Annotation retains the complete ordered position list. -/
theorem annotated_cells (pr : ScaleR5.Pt) (ms : List R5Lift1RouteJ.MoveR) :
    (R5TdnRouteJ.annotateR pr ms).map R5TdnRouteJ.EntR.c = ms.map (fun m => R5Lift1J.P3 m.1) := by
  induction ms generalizing pr with
  | nil => rfl
  | cons m ms ih => simp only [R5TdnRouteJ.annotateR, List.map_cons, ih]

/-- A block shifted along the row has the shifted list of source cells. -/
theorem block_cells {L : Type} (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L)
    (x : ℤ) (es : List R5TdnRouteJ.EntR) :
    (es.map (R5TdnRouteJ.mvS M (x, 0, 0))).map (fun m => R5Lift1J.P3 m.1) =
      R5ChainTableEqsLift.sxL x (es.map R5TdnRouteJ.EntR.c) := by
  simp only [List.map_map, R5ChainTableEqsLift.sxL]
  apply List.map_congr_left
  intro e he
  change (e.c.1 + x, e.c.2.1 + 0, e.c.2.2 + 0) =
    (e.c.1 + x, e.c.2.1, e.c.2.2)
  simp only [add_zero]

/-- Suffix lengths, in source station order, are the descending range. -/
theorem suffix_indices (w : List Bool) :
    (R5ChainTdmBox.sufStations w).map Prod.snd = (List.range w.length).reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [R5ChainTdmBox.sufStations, List.map_cons, List.length_cons,
        List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ih]

/-- Exact ordered route cells, in the station frame with the first station
at x=0.  Prefix and head include their forks/gate, but never the next LU. -/
theorem route_cells {L : Type} (M : PhysicalTile 3 R5Lift1RouteJ.LR → PhysicalTile 3 L)
    (p b : Bool) (w : List Bool) :
    (R5TdnRouteJ.routeBody M (w.length + 1)).map (fun m => R5Lift1J.P3 m.1) =
      R5ChainTableEqsLift.sxL (32 * (w.length : ℤ)) (PassDriverTdnKTables.prefixCells p) ++
      R5ChainTableEqsLiftPass.segsOf (PassDriverTdnKTables.segCells p) w.length (b :: w) ++
      PassDriverTdnKTables.headCells p := by
  have hT : R5TdnRouteJ.eT.map R5TdnRouteJ.EntR.c = PassDriverTdnKTables.prefixCells p :=
    (annotated_cells _ _).trans (G10RealSlot8Route.prefix_cells p)
  have hH : R5TdnRouteJ.eH.map R5TdnRouteJ.EntR.c = PassDriverTdnKTables.headCells p :=
    (annotated_cells _ _).trans (G10RealSlot8Route.head_cells p)
  have hS (first : Bool) : (R5TdnRouteJ.eLo first ++ R5TdnRouteJ.eW).map R5TdnRouteJ.EntR.c =
      PassDriverTdnKTables.segCells p first := by
    unfold R5TdnRouteJ.eLo R5TdnRouteJ.eW
    rw [List.map_append, annotated_cells, annotated_cells, ← List.map_append]
    exact G10RealSlot8Route.segment_cells p first
  have hseg : (R5TdnRouteJ.segG R5TdnRouteJ.eLo R5TdnRouteJ.eW M (w.length + 1) (w.length + 1)).map
      (fun m => R5Lift1J.P3 m.1) =
        R5ChainTableEqsLiftPass.segsOf (PassDriverTdnKTables.segCells p) w.length (b :: w) := by
    unfold R5TdnRouteJ.segG
    rw [List.map_flatMap]
    have h := congrArg
      (List.flatMap (fun k : ℕ => R5ChainTableEqsLift.sxL (32 * (k : ℤ))
        (PassDriverTdnKTables.segCells p (decide (k = w.length)))))
      (suffix_indices (b :: w))
    simp only [List.flatMap_map, List.length_cons] at h
    simp only [R5TdnRouteJ.sh32, block_cells, hS, Nat.add_right_cancel_iff]
    exact h.symm
  simp only [R5TdnRouteJ.routeBody, List.map_append, R5TdnRouteJ.sh32]
  rw [block_cells, hT, block_cells, hH, hseg]
  simp only [R5TdnRouteJ.sh32, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Int.ofNat_zero, mul_zero, R5ChainTableEqsLift.sxL]
  have hzero : R5ChainLiftOutBox.sx 0 = id := by
    funext c
    change (c.1 + 0, c.2.1, c.2.2) = c
    simp only [add_zero]
  rw [hzero, List.map_id]
  exact (List.append_assoc _ _ _).symm

end Tile.Section4.Round3.G10RealSlot8RouteOrder

#print axioms Tile.Section4.Round3.G10RealSlot8RouteOrder.route_cells
