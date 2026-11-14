/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5Lift1RouteJBase
public import Tile.Section4.U4.LiftCopyR5Family

@[expose] public section


/-!
# The typed labels of the FUP pass-`0` stock

`fup_stock.fup_pass` builds a FUP pass from the LIFT_1 station constructor at the copy
driver's state (`seam.native_and_guide` with the identity transition) and the LIFT_1 keyed
return route, sheared once.  The typed generators of those pieces are `R5Lift1J`
(stations, local labels `LL`, sheared by `shearMovesL`) and `R5Lift1RouteJ` (route blocks,
local labels `LR`).  A FUP pass-`0` label is a station label tagged in the context
`(p, idS, b)` (`R5Lift1J.tag`) or a route label tagged by its parity (`R5Lift1RouteJ.tagR`,
key `D`; the key is part of the context only).  The keyed route's first input
`reset-start` is the label the station fork exposes on `yp` (`fup_stock` spells both
`rlab("reset-start", pi, key)`), so `rtL` maps it to the station's tagged `reset`.

`dirFL` is the receiving face of a label: `dirG` for station labels, `dirR` for route labels.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupGen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.LiftLft1R5Control (State step written)
open Tile.Section4.Round3.R5Lift1J (Parity GLab tag dirG)
open Tile.Section4.Round3.R5Lift1RouteJ (LR GR tagR dirR)

/-- The copy driver's state: `LiftCopyR5Family.identityState` (an identity transition on
both bits). -/
abbrev idS : State := 0

theorem idS_eq : idS = Tile.Section4.U4.LiftCopyR5Family.identityState := rfl

/-- Typed labels of the FUP pass-`0` stock. -/
abbrev FLab := GLab ⊕ GR

/-- A station label of the context `(p, idS, b)`. -/
def stL (p : Parity) (b : Bool) (l : R5Lift1J.LL) : FLab := .inl (tag p idS b l)

/-- A route label of parity `p` (the route's `reset-start` is the station's `reset`). -/
def rtL (p : Parity) (l : LR) : FLab :=
  if l = .resetStart then .inl (tag p idS false .reset) else .inr (tagR p .D l)

/-- The receiving face of a label. -/
def dirFL : FLab → Direction 3
  | .inl g => dirG g
  | .inr r => dirR r

end Tile.Section4.Round3.PassDriverFupGen
