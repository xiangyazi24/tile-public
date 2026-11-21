/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.Stock

@[expose] public section


/-!
# Logarithmic row lookups for the kernel route checks

`rawRouteCheck` reads `inventoryTileAt` (a lookup in the 7886-row list `tileRows`) and
`receiverIndices` (a bucket computed from the row codes, `Tile.Construction.Passes.Fup.Stock`).  `fastTileAt` is
`inventoryTileAt` (kept as a name for its users until the typed walk replaces them).  `routeCheckWith` is the route check with the two lookups
as parameters; `rawRouteCheck` is it at `inventoryTileAt` and `receiverIndices`
(`rawRouteCheck_eq_with`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A stock row (the encoded generator stock `Tile.Construction.Passes.Fup.G4Rows.tileRowsG` since the stage-1 swap; the
literal row parts and their index trees are gone). -/
noncomputable def fastTileAt (i : Nat) : PhysicalTile := inventoryTileAt i

theorem fastTileAt_eq : fastTileAt = inventoryTileAt := rfl

end Tile.Construction.Passes.Fup.PieceGenerated
