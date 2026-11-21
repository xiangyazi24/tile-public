/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Construction.Probe.RowsAllCuts
public import Tile.Construction.Passes.RegionalCrossBlock
public import Tile.Construction.Probe.WindowRunAppend
public import Tile.Construction.Probe.WindowRunEffect
public import Tile.Construction.Passes.Regional

@[expose] public section


/-!
# The complete regional PROBE chronology

The all-cuts induction stops at the entry of the terminal row. This module
executes that last probe pass and appends it to the chain and continuing
probe/reset rounds. Its final exit is left unplaced. Projection applies to
this entire chronology, so intermediate handoffs may remain in the window.
The boundary rely is explicit and is not supplied by canonical execution.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RowsRegionalComplete

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen Tile.Construction.Passes.Driver
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowFrame Tile.Construction.Probe.RowLedger
open Tile.Construction.Probe.RowsAllCuts Tile.Construction.Probe.CrossBlock
open Tile.Construction.Chain.Chain

/-- Chain, all continuing rounds, and the last probe pass, with no terminal
reset and no placement of the final exit. -/
def completeSchedule (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    List S.Placement :=
  entrySchedule S n m ds (val ds) ++
    (rowDriver n m ds (val ds)).passSchedule S pInitial
      (probeWord (rowWord ds (val ds)))

end Tile.Construction.Probe.RowsRegionalComplete
