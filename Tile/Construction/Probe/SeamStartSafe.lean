/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PrivateBondTable
public import Tile.Checker.ForcedPrefixReceiverTransport
public import Tile.Checker.ReceiverExtension
public import Tile.Checker.RouteTransport
public import Tile.Gadgets.Competition.PinwheelQuadrant
public import Tile.Gadgets.Competition.SerialUnionFrontier
public import Tile.Construction.Probe.Instance
public import Tile.Construction.Race.Checks
public import Tile.Construction.Probe.RowsAllCuts
public import Tile.Construction.Prefix.ReaderRetFrame
public import Tile.ATAM.PointwiseInvariant

@[expose] public section


/-!
# The terminal PROBE6 forks

`forkRows` lists the two terminal PROBE6 fork rows of the Q6SER stock (the `pDone true`
station at `(31, 1, 0)`, even then odd).  Below each fork hangs the old terminal bridge column
`R1_BRIDGE_0/1/2` (`fork → R1_BRIDGE_0 → R1_BRIDGE_1 → R1_BRIDGE_2`, each arrow a `+y` bond).
The schedule-entry face checks (`Tile.Construction.Chain.ProbeTailNonblankFaces`,
`Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts`) exempt these two rows.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamStartSafe

/-- The terminal PROBE6 forks (`pDone true` station, `(31,1,0)`), even and odd. -/
def forkRows : List ℕ := [96643, 105508]

end Tile.Construction.Probe.SeamStartSafe
