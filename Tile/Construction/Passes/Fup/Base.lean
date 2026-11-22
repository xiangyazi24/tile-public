/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lift1RouteJBase
public import Tile.Construction.Passes.Lift.CopyFamily

@[expose] public section


/-!
# The typed labels of the FUP pass-`0` stock

`fup_stock.fup_pass` builds a FUP pass from the LIFT_1 station constructor at the copy
driver's state (`seam.native_and_guide` with the identity transition) and the LIFT_1 keyed
return route, sheared once.  The typed generators of those pieces are
`Tile.Construction.Passes.Lift.Lift1J` (stations, local labels `LL`, sheared by `shearMovesL`) and
`Tile.Construction.Passes.Lift.Lift1RouteJ` (route blocks, local labels `LR`).  A FUP pass-`0` label
is a station label tagged in the context `(p, idS, b)` (`Tile.Construction.Passes.Lift.Lift1J.tag`)
or a route label tagged by its parity (`Tile.Construction.Passes.Lift.Lift1RouteJ.tagR`, key `D`;
the key is part of the context only).  The keyed route's first input `reset-start` is the label the
station fork exposes on `yp` (`fup_stock` spells both `rlab("reset-start", pi, key)`), so `rtL` maps
it to the station's tagged `reset`.

`dirFL` is the receiving face of a label: `dirG` for station labels, `dirR` for route labels.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TemplateTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State step written)
open Tile.Construction.Passes.Lift.Lift1J (Parity GLab tag dirG)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR tagR dirR)

/-- The copy driver's state: `Tile.Construction.Passes.Lift.CopyFamily.identityState` (an identity
transition on both bits). -/
abbrev idS : State := 0

theorem idS_eq : idS = Tile.Construction.Passes.Lift.CopyFamily.identityState := rfl

/-- Typed labels of the FUP pass-`0` stock. -/
abbrev FLab := GLab ⊕ GR

/-- A station label of the context `(p, idS, b)`. -/
def stL (p : Parity) (b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    FLab := .inl (tag p idS b l)

/-- A route label of parity `p` (the route's `reset-start` is the station's `reset`). -/
def rtL (p : Parity) (l : LR) : FLab :=
  if l = .resetStart then .inl (tag p idS false .reset) else .inr (tagR p .D l)

/-- The receiving face of a label. -/
def dirFL : FLab → Direction 3
  | .inl g => dirG g
  | .inr r => dirR r

end Tile.Construction.Passes.Fup.TemplateTables
