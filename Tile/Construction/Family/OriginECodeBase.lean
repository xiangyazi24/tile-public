/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.OriginEProbeData
public import Tile.Construction.Family.Frames

@[expose] public section

set_option autoImplicit false
namespace Tile.Construction.Family.OriginECodeBase
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree
open Tile.Checker.TreeStock
open Tile.Construction.Family.OriginEProbeData

/-- The native six-face row before spelling its glue labels. -/
def codedTileAt (i : Nat) : PhysicalTile 3 (Fin labelCount) :=
  ((nativeRowsTree.get? i).getD blankRow).toPhysical labelCount

def codedTile (i : Fin 17842) : PhysicalTile 3 (Fin labelCount) := codedTileAt i.val

end Tile.Construction.Family.OriginECodeBase
