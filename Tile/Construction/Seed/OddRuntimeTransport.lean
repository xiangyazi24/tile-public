/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.Inventory
public import Tile.Construction.Family.SeedTdn12Runtime

@[expose] public section


/-! Odd macroseed frames turn in the opposite sense to the installed frame of the same
index: branch `k` turns by `qt k = rhoPow (sideIdx k)`.  After the seed odd-branch
repair (option a1) its runtime tag is `sideIdx k`, so its keys are the standard
frame-`sideIdx k` images of their sources (`runtime_tile_odd_corrected_frame`); no
half-turn and no catalog extension is needed.  This file does not add tiles to the
installed catalog. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.OddRuntimeTransport
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue
open Tile.Construction.Seed.Inventory Tile.Construction.Family.F0TaggedCore Tile.Checker.TreeStock

/-! The exact source role envelope is pass 12, even parity, both bit
stations, both seven-link station bridges, the 63 guide cells, the fork,
and every keyed sheared route role. Across first/last flags all route roles
occur. Connecting this source envelope to numeric branch entries still needs
a forward and reverse importer certificate; no generated-list equality is
used or asserted here. -/

namespace SourceRole
export Tile.Construction.Family.SeedTdn12Runtime.SourceRole (station stationBridge guide fork route)
end SourceRole

/-- Macroseed geometry and the served side's tag `sideIdx k` on a source tile. -/
def sourceImage (k : Fin 4) (u : PhysicalTile 3 String) : PhysicalTile 3 String :=
  GlueLift.liftTile (fun l => render (l, Tile.Construction.Seed.MacroSeedLane.sideIdx k))
      (rotateTile (qt k) u)

end Tile.Construction.Seed.OddRuntimeTransport
