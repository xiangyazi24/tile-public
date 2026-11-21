/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Route

@[expose] public section


/-!
The operational native DELAY family is the physical six-face image of its
station and keyed route constructors.  The sixteen local demo seed-only
types are a separate fixture and are not included in this U4 leaf.
This definition alone makes no whole-platform fibre or forcing claim.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.StructuralRouteRoles

def delayFamily : Tile.Construction.Family.Family Tile.Construction.Passes.Delay.Core.Label :=
  stationFamily.union routeFamily

theorem mem_delayFamily_stock_iff
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    t ∈ delayFamily.stock ↔
      t ∈ stationFamily.stock ∨ t ∈ routeFamily.stock := by
  simp only [delayFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

theorem delayFamily_fibre_union (e : Direction 3)
    (p : GluePort Tile.Construction.Passes.Delay.Core.Label) :
    delayFamily.fibre e p =
      stationFamily.fibre e p ∪ routeFamily.fibre e p := by
  simp only [delayFamily, Tile.Construction.Family.Family.fibre_union]

end Tile.Construction.Passes.Delay.Inventory
