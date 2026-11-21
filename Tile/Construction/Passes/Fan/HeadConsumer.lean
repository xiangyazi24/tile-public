/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.HeadRanges
public import Tile.Construction.Passes.Fan.HeadForkSteps
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Probe.WindowRunEffect

@[expose] public section


/-! Source-native three-bay FAN head pass. The upstream state has exactly the
source head corridor vacant, its parent occupied, and all gates vacant. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.HeadBays
open Tile.Construction.Passes.Fan.HeadSegments
open Tile.Construction.Passes.Fan.HeadRanges
open Tile.Construction.Passes.Fan.HeadForkSteps

theorem gatePosition_ne_headPosition (k : Bay)
    (i : Fin (headPoints (-1)).length) :
    gatePosition k ≠ headPosition i := by
  intro h
  have hp : gatePoint k = point (headPoints (-1)) i := by
    apply ptPos_injective
    simpa [gatePoint,gatePosition_eq,headPosition] using h
  exact gatePoint_not_headPoints k (by
    rw [hp]
    exact List.getElem_mem i.isLt)

end Tile.Construction.Passes.Fan.HeadConsumer
