/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.DriverRoute

@[expose] public section


/-! The FAN station reset head is the first release-tail tile itself. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.Driver
open Tile.Construction.Passes.Fan.StructuralTranslate

/-- At the source's last station column, the tail begins with the same tile
that the station pass declares as its final reset handoff. -/
theorem resetHead_tailFirst (p : Parity) :
    (tailPiece p 31).head? = some (pos 31 2 0, resetHeadTile p) := by
  cases p <;> decide

#print axioms resetHead_tailFirst

end Tile.Construction.Passes.Fan.ReleaseHandoff
