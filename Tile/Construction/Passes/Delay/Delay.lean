/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.ExitReceivers
public import Tile.Construction.Passes.Delay.StationRoute
public import Tile.Construction.Passes.Delay.Word

@[expose] public section


/-! The DELAY pass consumer on the typed source inventory. Control, physical
station routes and receiver fibres come from source constructors; the generic
pass theorem consumes their obligations through the canonical port index. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.Delay
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Inventory
open Tile.Construction.Passes.Delay.Word (run)

abbrev luTile := Tile.Construction.Passes.Delay.Driver.luTile
abbrev exitGuard := Tile.Construction.Passes.Delay.Driver.exitGuard
abbrev readGuard := Tile.Construction.Passes.Delay.Driver.readGuard
abbrev delayDriver := Tile.Construction.Passes.Delay.Driver.driver
abbrev geom := Tile.Construction.Passes.Delay.Positions.stationPositions

end Tile.Construction.Passes.Delay.Delay
