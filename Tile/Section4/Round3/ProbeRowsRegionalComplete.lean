/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Section4.Round3.ProbeRowsAllCuts
public import Tile.Section4.Round3.PassRegional
public import Tile.Section4.Round3.WindowRunAppend
public import Tile.Section4.Round3.WindowRunEffect
public import Tile.Section4.Round3.PassDriverRegionalPass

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

namespace Tile.Section4.Round3.ProbeRowsRegionalComplete

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.ProbeRowFrame Tile.Section4.Round3.ProbeRowLedger
open Tile.Section4.Round3.ProbeRowsAllCuts Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.PassDriverChain

/-- Chain, all continuing rounds, and the last probe pass, with no terminal
reset and no placement of the final exit. -/
def completeSchedule (S : System 3 Label) (n m : ℕ) (ds : List Bool) :
    List S.Placement :=
  entrySchedule S n m ds (val ds) ++
    (rowDriver n m ds (val ds)).passSchedule S pInitial
      (probeWord (rowWord ds (val ds)))

end Tile.Section4.Round3.ProbeRowsRegionalComplete
