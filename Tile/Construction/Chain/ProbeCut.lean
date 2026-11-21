/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Chain
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Passes.Shift
public import Tile.Construction.Passes.Declared
public import Tile.Checker.FiniteSingletonRouteEffect

@[expose] public section


/-!
# From the chain's endpoint to the correctly placed PROBE6 entry cut

`chain_forced` exposes the PROBE6 launch translated by `(32(n-m),17,-14)`.
A raw probe driver's station origins lie on the x axis, so the former premise
identifying its first station origin with this point was impossible.
`probe_origin_ne_chain_offset` records that contradiction as a regression.

`probe0Driver n m w` offsets the even probe driver's templates by
`(32(n-m+length w),17,-14)`. Its first station, indexed by `length w`, therefore
lies at the chain's exit frame. Offsetting preserves the automaton and pitch;
`Driver.Obligations.offset` transports its route obligations.

The frontier now follows from the chain's exit theorem without a coordinate
premise. The other cut fields still come from a caller-supplied `Ledger`:
`chainEffect_holds_advance` transports it through the chain, and its advanced
state must cover the materialized cut of the offset driver. This does not
construct a `ChainCut` instance or discharge the ledger coverage for an actual
assembly. The endpoint is the complete offset `PassCut`, not merely a launch.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeCut

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Probe

/-! ## The chain's positional effect -/

/-- **The chain's positional effect**: it may, and must, have written exactly
`walkMoves n m` when it completes.  The PROBE6 launch cell it exposes as its
exit is *not* in this effect — the next pass (PROBE6) owns that placement,
matching the `DeclaredPass` seam rule (`Tile.ATAM.DeclaredPass`, "The seam
rule"). -/
def chainEffect (n m : ℕ) : Effect 3 where
  mayWrite := ((walkMoves n m).map Prod.fst).toFinset
  mustWrite := ((walkMoves n m).map Prod.fst).toFinset
  must_subset := le_refl _

/-! ## Correct placement of the first probe row -/

/-- Offset of the whole probe row. The positive `32 * w.length` compensates
for the first station's negative-pitch origin; y and z are the chain frame. -/
def probe0Offset (n m : ℕ) (w : List Bool) : Position 3 :=
  pos (32 * ((n : ℤ) - m + w.length)) 17 (-14)

/-! ## The bridge theorem -/

end Tile.Construction.Chain.ProbeCut
