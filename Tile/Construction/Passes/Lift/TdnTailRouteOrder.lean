/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.TdnTailRoute
public import Tile.Construction.Chain.TableEqsLiftPass

@[expose] public section


/-!
# The complete ordered typed TDN route

The local block identities are assembled by the same descending suffix
indices as the legacy route.  This proves an arbitrary-word geometry
identity; it does not inspect or enumerate a tile stock.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailRouteOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Annotation retains the complete ordered position list. -/
theorem annotated_cells (pr : Tile.Construction.Model.Scale.Pt)
    (ms : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR) :
    (Tile.Construction.Passes.Tdn.RouteJ.annotateR pr ms).map
        Tile.Construction.Passes.Tdn.RouteJ.EntR.c = ms.map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  induction ms generalizing pr with
  | nil => rfl
  | cons m ms ih => simp only [Tile.Construction.Passes.Tdn.RouteJ.annotateR, List.map_cons, ih]

/-- A block shifted along the row has the shifted list of source cells. -/
theorem block_cells {L : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L)
    (x : ℤ) (es : List Tile.Construction.Passes.Tdn.RouteJ.EntR) :
    (es.map (Tile.Construction.Passes.Tdn.RouteJ.mvS M (x, 0, 0))).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Chain.TableEqsLift.sxL x (es.map
          Tile.Construction.Passes.Tdn.RouteJ.EntR.c) := by
  simp only [List.map_map, Tile.Construction.Chain.TableEqsLift.sxL]
  apply List.map_congr_left
  intro e he
  change (e.c.1 + x, e.c.2.1 + 0, e.c.2.2 + 0) =
    (e.c.1 + x, e.c.2.1, e.c.2.2)
  simp only [add_zero]

/-- Suffix lengths, in source station order, are the descending range. -/
theorem suffix_indices (w : List Bool) :
    (Tile.Construction.Chain.TdmBox.sufStations w).map Prod.snd =
        (List.range w.length).reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [Tile.Construction.Chain.TdmBox.sufStations, List.map_cons, List.length_cons,
        List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ih]

/-- The segments over a word, read in source station order, are the segments over the
descending suffix lengths. -/
theorem segsOf_range (Q : Bool → List (ℤ × ℤ × ℤ)) (n : ℕ) (v : List Bool) :
    Tile.Construction.Chain.TableEqsLiftPass.segsOf Q n v =
      (List.range v.length).reverse.flatMap fun k : ℕ =>
        Tile.Construction.Chain.TableEqsLift.sxL (32 * (k : ℤ)) (Q (decide (k = n))) := by
  unfold Tile.Construction.Chain.TableEqsLiftPass.segsOf
  rw [← suffix_indices v, List.flatMap_map]

/-- Exact ordered route cells, in the station frame with the first station
at x=0.  Prefix and head include their forks/gate, but never the next LU. -/
theorem route_cells {L : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L)
    (p b : Bool) (w : List Bool) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M (w.length + 1)).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Chain.TableEqsLift.sxL (32 * (w.length : ℤ))
          (Tile.Construction.Passes.Tdn.KTables.prefixCells p) ++
      Tile.Construction.Chain.TableEqsLiftPass.segsOf (Tile.Construction.Passes.Tdn.KTables.segCells
          p) w.length (b :: w) ++
      Tile.Construction.Passes.Tdn.KTables.headCells p := by
  have hT : Tile.Construction.Passes.Tdn.RouteJ.eT.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.prefixCells p :=
    (annotated_cells _ _).trans (Tile.Construction.Passes.Lift.TdnTailRoute.prefix_cells p)
  have hH : Tile.Construction.Passes.Tdn.RouteJ.eH.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.headCells p :=
    (annotated_cells _ _).trans (Tile.Construction.Passes.Lift.TdnTailRoute.head_cells p)
  have hS (first : Bool) : (Tile.Construction.Passes.Tdn.RouteJ.eLo
      first ++ Tile.Construction.Passes.Tdn.RouteJ.eW).map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.segCells p first := by
    unfold Tile.Construction.Passes.Tdn.RouteJ.eLo Tile.Construction.Passes.Tdn.RouteJ.eW
    rw [List.map_append, annotated_cells, annotated_cells, ← List.map_append]
    exact Tile.Construction.Passes.Lift.TdnTailRoute.segment_cells p first
  have hseg : (Tile.Construction.Passes.Tdn.RouteJ.segG Tile.Construction.Passes.Tdn.RouteJ.eLo
      Tile.Construction.Passes.Tdn.RouteJ.eW M (w.length + 1) (w.length + 1)).map
      (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
        Tile.Construction.Chain.TableEqsLiftPass.segsOf
            (Tile.Construction.Passes.Tdn.KTables.segCells p) w.length (b :: w) := by
    unfold Tile.Construction.Passes.Tdn.RouteJ.segG
    rw [List.map_flatMap, segsOf_range]
    simp only [List.length_cons, Tile.Construction.Passes.Tdn.RouteJ.sh32, block_cells, hS,
        Nat.add_right_cancel_iff]
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.map_append,
      Tile.Construction.Passes.Tdn.RouteJ.sh32]
  rw [block_cells, hT, block_cells, hH, hseg]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_zero,
    Tile.Construction.Chain.TableEqsLift.sxL]
  have hzero : Tile.Construction.Chain.LiftOutBox.sx 0 = id := by
    funext c
    change (c.1 + 0, c.2.1, c.2.2) = c
    simp only [add_zero]
  rw [hzero, List.map_id]
  exact (List.append_assoc _ _ _).symm

end Tile.Construction.Passes.Lift.TdnTailRouteOrder

#print axioms Tile.Construction.Passes.Lift.TdnTailRouteOrder.route_cells
