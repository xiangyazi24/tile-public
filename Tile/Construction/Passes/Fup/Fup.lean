/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Driver
public import Tile.Construction.Passes.Fup.Stock
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Construction.Passes.Fup.PieceGenerated
import Tile.Construction.Passes.Fup.TypedRows
import all Mathlib.Data.Finset.Insert
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.List.Basic
import all Init.Prelude

@[expose] public section


/-!
# One FUP station row as a pass driver (BOARD P11)

R5 (`.tilecc/rebuild/R5/FUP-PHYSICAL.md`, `design-round5/fup/fup_stock.py`): the
FUP physical stage is nine serial R1 passes `FUP.1 .. FUP.9` between the BF
PACE-final `OUT` handoff and FAN.  `FUP = lift.copy_driver("FUP", ...)` is a
single nine-state *identity* driver table (`delta[(s,b)] = (b,s)`, the source analysis):
within one pass the driver state never changes, so one FUP pass, for a fixed
station index `j` and generation parity `p`, is a `Tile.Construction.Passes.Driver.Driver 3 Label`
with a trivial one-element `State`.

Geometry (the source analysis, verified against an instrumented `fup_replay.py` trace,
`LW-STATUS-fup.md` 2026-09-28): in the station's own zero-origin frame,
* the launch is `(-1, 1, 1)`, its parent (positive) blocker `(-1, 1, 0)`;
* the read guard of bit `b` (occupied from an earlier pass, the *other*
  bit's read cell) is `readGuard b = if b then (2,0,0) else (2,2,0)`
  (`DelayGenerated.Templates.readGuard`, the same convention DELAY uses);
* the decision fork is `(31, 1, 0)`;
* a nonfinal station's exit is `(31, 1, 1)` (the next station's launch,
  one pitch down), guarded by the carried cell `(31, 2, 0)`;
* a final station's exit is `(31, 2, 0)` (the first tile of the pass's own
  return route, the "reset tail"), guarded by the carried cell `(31, 1, 1)`.

This module builds the driver for `FUP.1`, parity `e`, directly from the
generated station templates `j1EStationB0`/`j1EStationB1`
(`Tile.Construction.Passes.Fup.PieceGenerated`) and the stock's own `rawRouteCheck`
(`Tile.Construction.Passes.Fup.Stock`, itself derived from that generated file's `tileRows`
by `gen_round5_fup_stock_buckets.py`, not by re-running `fup_stock.py`).  The
final exit's tile is stock row `208`: the head of the generated route piece
`j1EFirst` (its own frame anchored at the first tile of the return route)
translated `+31` in `x` into the station frame — `(0,2,0) + (31,0,0) =
(31,2,0)`, confirmed against `j1EFirst`'s own last entry `(0,8,5)` matching
the source analysis's verified reset-fork endpoint `(31,8,5)`.

Since FUP has no key branching (unlike DELAY's `contOK`/`finalOK`), every
`(state, bit)` pair is `live`: any station may end a row, so `exit _ _ true`
does not depend on the bit read either.

* `fupDriver1E`: the `Tile.Construction.Passes.Driver.Driver 3 Label` for `FUP.1`, parity `e`.
* the station head and fork facts; the extent and route obligations of every
  state and parity are in `Tile.Construction.Passes.Fup.All`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Fup

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Fup.PieceGenerated

/-! ## The driver -/

/-- The read guard cell of bit `b`: the cell of the *other* bit's read tile,
occupied by an earlier pass. -/
def readGuardCell (b : Bool) : Cell := if b then (2, 0, 0) else (2, 2, 0)

/-- The exit guard cell: occupied at a nonfinal station on the reset cell, at
the final station on the next-LU cell. -/
def exitGuardCell (final : Bool) : Cell := if final then (31, 1, 1) else (31, 2, 0)

def readGuard (b : Bool) : Position 3 := cellPos (readGuardCell b)
def exitGuard (final : Bool) : Position 3 := cellPos (exitGuardCell final)

/-! ## The station facts, checked on the generated tables -/

/-! ## The obligations -/

/-! The route obligation of this `FUP.1`/`e` driver (`stationEntries_route`,
`fup_obligations1E`, `fup_pass_forced1E`, one whole-stock kernel route check of
10 GiB) was removed on 2026-11-07: no root reaches it and no module uses it.  Its
extent (`fupExtent`) and the station-template facts it read (`stationEntries_extent`,
`_lo_face`, `_hi_face`, `_cells_nodup`, each a kernel walk of the station table) were
removed on 2026-11-14 for the same reason.  The driver of every state and parity, with
its obligations and extent, is `Tile.Construction.Passes.Fup.All`. -/

end Tile.Construction.Passes.Fup.Fup
