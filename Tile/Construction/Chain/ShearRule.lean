/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated

@[expose] public section

/-!
# The sheared station and route corners, for any shear

A pass of the R5 copy family is one unsheared pass (`lift.lift_pass`: station, prefix, return
segments, head) sheared by `dz` in `z` above the cut `y = 13`: TDN/TDM by `dz = -7`, LIFT by
`dz = +7`, OUT's `bterm` return and TRAVEL unsheared.  On the turning points the shear is a
`dz` added to the corners above the cut, with a vertical bridge at the cut (`y = 13` upward,
`y = 12` downward).  This module states those corners once, with `dz` as a parameter:

* `stationTurnsD dz p b w`: the station of parity `p`, read bit `b`, written bit `w`;
* `segTurnsD x dz east`: a return segment whose lower path starts at `x` (`east`: the first one);
* `headTurnsD x dz`: the head, starting at `x`, last cell the gate `(x, 18, dz)`.

The TDN corners of `Tile.Construction.Passes.Tdn.TDNKGenerated.Rule` are the `dz = -7` instances
(`stationTurns_eq`, `segTurns_eq`, `headTurns_eq`); the LIFT pieces of `Tile.Construction.Chain.LiftOutBox` are
the polylines through the `dz = 7` instances.  The prefix (below the cut) is not sheared:
`Rule.tailCorners`.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.ShearRule

open Tile.Construction.Passes.Tdn.TDNKGenerated
open Tile.Construction.Passes.Tdn.TDNKGenerated.Rule (TCell storeX startY storeY guideTail)

/-- The turning points of the station of parity `p`, read bit `b`, written bit `w`, sheared
by `dz`. -/
def stationTurnsD (dz : ℤ) (p b w : Bool) : List TCell :=
  let x₀ := storeX p
  let ys := startY b
  let top := storeY w + 1
  let r : ℤ := if b then 2 else 0
  ([(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, r, 0), (1, r, 0), (1, ys, 0),
    (x₀, ys, 0), (x₀, ys, 2), (x₀, 13, 2), (x₀, 13, 2 + dz), (x₀, top, 2 + dz)] : List TCell) ++
  (if p then
    ([(-1, top, 1 + dz), (2, top, 1 + dz), (2, top, dz), (4, top, dz), (4, top, 3 + dz),
      (4, 20, 3 + dz), (5, 20, 3 + dz), (5, 12, 3 + dz), (5, 12, 3), (5, 1, 3),
      (5, 1, 0)] : List TCell)
  else
    ([(2, top, 2 + dz), (2, top, dz), (3, top, dz)] : List TCell) ++
      (if w then ([(3, 19, dz)] : List TCell) else []) ++
      ([(3, 19, 3 + dz), (3, 12, 3 + dz), (3, 12, 3), (3, 1, 3), (3, 1, 0)] : List TCell)) ++
  guideTail

/-- The turning points of a return segment whose lower path starts at `x`, sheared by `dz`
(`east`: the first segment); it ends at the fork `(x - 32, 8, 5)`. -/
def segTurnsD (x dz : ℤ) (east : Bool) : List TCell :=
  let y : ℤ := if east then 18 else 19
  let za : ℤ := if east then 1 else 0
  let xb : ℤ := if east then x + 1 else x
  [(x, 8, 4), (x, 9, 4), (x - 1, 9, 4), (x - 1, 9, 9), (x - 1, 13, 9), (x - 1, 13, 9 + dz),
   (x - 1, y, 9 + dz), (x - 1, y, za + dz), (xb, y, za + dz), (xb, y, -1 + dz),
   (x - 1, y, -1 + dz), (x - 1, 12, -1 + dz), (x - 1, 12, -1), (x - 1, 8, -1), (x - 1, 8, 5),
   (x - 32, 8, 5)]

/-- The turning points of the head starting at `x`, sheared by `dz`; the last is the gate. -/
def headTurnsD (x dz : ℤ) : List TCell :=
  [(x, 8, 6), (x - 2, 8, 6), (x - 2, 8, 11), (x - 2, 13, 11), (x - 2, 13, 11 + dz),
   (x - 2, 24, 11 + dz), (x - 2, 24, 4 + dz), (x - 2, 25, 4 + dz), (x + 2, 25, 4 + dz),
   (x + 2, 25, -1 + dz), (x, 25, -1 + dz), (x, 18, -1 + dz), (x, 18, dz)]

/-! ## The TDN corners are the `dz = -7` instances -/

end Tile.Construction.Chain.ShearRule
