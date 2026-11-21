/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.GuideFork
public import Tile.Construction.Passes.Tdn.Route

@[expose] public section


/-! The R5 F0 TDN component contains the twelve copy passes and their keyed
return routes. LAND/Q6D receivers belong to a separate family. -/
set_option autoImplicit false
namespace Tile.Construction.Family.F0Tdn
open Tile.ATAM Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Station
open Tile.Construction.Passes.Tdn.GuideFork
open Tile.Construction.Passes.Tdn.Route

/-- The source-native station, guide, fork and route physical-role image. -/
@[irreducible] def componentFamily : Family String :=
  ((shearedStationFamily.union guideFamily).union forkFamily).union shearedRouteFamily

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]
#print axioms component_stock
end Tile.Construction.Family.F0Tdn
