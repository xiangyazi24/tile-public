/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Race.Stock

@[expose] public section


/-!
# Kernel checks of the R5 centre-competition data

Definitions of the per-thread chain check (`chainCheckB`), the four side
routes, the demo seeds, and every kernel-evaluated fact about the generated
data that `Tile.Construction.Race.Race` consumes.  Kept apart so that the kernel runs are
done once.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.Race

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Construction.Race.Generated

/-! ## Seeds as manifests -/

/-! ## The per-thread chain check

A thread is a seed (a list of entries, all inside the start cells `occ`) and
a route (its placements in order).  `chainCheckB` inspects every face of every
seed and route tile against the stock's receiver index:

* a seed face looks at a start cell, has no receiver, or looks at the first
  route cell and is received exactly by the first route tile;
* the face of route tile `k` looks at a start cell, at an earlier route cell,
  has no receiver, or looks at route cell `k + 1` and is received exactly by
  route tile `k + 1`;
* the first route tile is received by some seed face, and route tile `k + 1`
  by some face of route tile `k`.

`exposure_of_chainCheck` turns this into the exact solo exposure of the thread
at every cell outside the start cells. -/

/-! ## The four sides -/

/-- The route of a side: its bridge, its claim, its return. -/
def route (j : Fin 4) (b : Bool) : List Entry :=
  Tile.Construction.Race.Generated.bridge j b ++
    Tile.Construction.Race.Generated.claim j b :: Tile.Construction.Race.Generated.ret j b

/-- The centre cell. -/
def centreCell : Cell := (0, 0, -14)

/-! The kernel checks of the generated data (`seed_cells` .. `route_last`, the eight
`chain_*` runs and `tree_all`, 40 GiB in one module) were removed on 2026-11-07: no
declaration on any root's path and no other module uses them (`reached-consts.tsv`: only
`centreCell` of this module is reached). See `docs/refactor/FUP-STRUCTURAL.md`. -/

end Tile.Construction.Race.Race
