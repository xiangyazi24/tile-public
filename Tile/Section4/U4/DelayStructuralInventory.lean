/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralRoute

@[expose] public section


/-!
The operational native DELAY family is the physical six-face image of its
station and keyed route constructors.  The sixteen local demo seed-only
types are a separate fixture and are not included in this U4 leaf.
This definition alone makes no whole-platform fibre or forcing claim.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralRouteRoles

def delayFamily : Family DelayStructuralCore.Label :=
  stationFamily.union routeFamily

theorem mem_delayFamily_stock_iff
    (t : PhysicalTile 3 DelayStructuralCore.Label) :
    t ∈ delayFamily.stock ↔
      t ∈ stationFamily.stock ∨ t ∈ routeFamily.stock := by
  simp only [delayFamily, Family.stock_union, Finset.mem_union]

theorem delayFamily_fibre_union (e : Direction 3)
    (p : GluePort DelayStructuralCore.Label) :
    delayFamily.fibre e p =
      stationFamily.fibre e p ∪ routeFamily.fibre e p := by
  simp only [delayFamily, Family.fibre_union]

end Tile.Section4.U4.DelayStructuralInventory
