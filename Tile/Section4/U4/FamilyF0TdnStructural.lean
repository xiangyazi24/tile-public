/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TdnStructuralGuideFork
public import Tile.Section4.U4.TdnStructuralRoute

@[expose] public section


/-! The R5 F0 TDN component contains the twelve copy passes and their keyed
return routes. LAND/Q6D receivers belong to a separate family. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FamilyF0TdnStructural
open Tile.ATAM Tile.Checker.TreeStock
open Tile.Section4.U4.TdnStructuralStation
open Tile.Section4.U4.TdnStructuralGuideFork
open Tile.Section4.U4.TdnStructuralRoute

/-- The source-native station, guide, fork and route physical-role image. -/
@[irreducible] def componentFamily : Family String :=
  ((shearedStationFamily.union guideFamily).union forkFamily).union shearedRouteFamily

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Family.stock_union]
#print axioms component_stock
end Tile.Section4.U4.FamilyF0TdnStructural
