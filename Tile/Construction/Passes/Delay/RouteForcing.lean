/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Delay
public import Tile.Construction.Passes.Shift
public import Tile.Construction.Passes.Delay.RouteDriver
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteEffect
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! Physical DELAY route forcing and the structural reset-segment driver. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.RouteForcing
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Inventory

/-- A physical route placed at offset `v`. -/
def piece {PieceLabel : Type*} (v : Position 3)
    (route : List (PhysicalMove 3 PieceLabel)) : List (PhysicalMove 3 PieceLabel) :=
  route.map (fun e => translateMove v e)

/-- Source reset driver, with an actual control state as key witness. -/
abbrev routeDriver := Tile.Construction.Passes.Delay.RouteDriver.routeDriver

end Tile.Construction.Passes.Delay.RouteForcing
