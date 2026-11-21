/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PrivateBondTable
public import Tile.Checker.ReceiverExtension
public import Tile.Gadgets.Competition.PinwheelQuadrant
public import Tile.Gadgets.Competition.SerialUnionFrontier
public import Tile.Construction.Probe.Instance
public import Tile.Construction.Race.Checks
public import Tile.Construction.Prefix.ReaderRetFrame
public import Tile.Construction.Race.Race55SourcePorts

@[expose] public section


/-!
# Legacy race spelling and the source-primary installed RACE55 family

`Tile.Construction.Race.Generated` numbers the 1088 sorted glue strings used by its
1081-row stock. `RaceSpellingData.labels` contains those strings in that same
order, as rebuilt from the pinned generator. The v7f race leaf deletes 257
demo-seed rows but does not renumber the labels on its remaining rows.
The legacy `spell` API remains available to numeric race consumers. The
installed family instead uses the semantic roles and direct constructor
spellings of `Race55Source`; no equality with the numeric stock is asserted.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.Spelling

open Tile.ATAM

/-- The source-primary frame-zero RACE55 family. Outer frozen frames derive
from this same value; legacy numeric consumers continue to use `spell`. -/
def raceStringFamily : Tile.Construction.Family.Family String := Race55Source.stringFamily

#print axioms raceStringFamily

end Tile.Construction.Race.Spelling
