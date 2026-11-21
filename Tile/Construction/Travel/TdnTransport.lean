/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Driver
public import Tile.Checker.RouteTransport

@[expose] public section


/-!
# Pass drivers carried to a joint inventory (TRAVEL/TDN families, U4)

A pass driver (`Tile.Construction.Passes.Driver.Driver`) proved on a family stock `S` (its own labels)
runs in the joint system `U` of the inventory (joint labels) after renaming its
tiles by the family's lift `f` (`GlueLift.liftTile ι`).  The positional
obligations do not see tiles; the route obligation reads the stock only through
receiver sets, so it transports along `routeOK_transport` whenever the receivers
in `U` of every template tile are the renamed receivers in `S`
(`RouteTransport.incomingTiles_liftTile` from a face seal, or
`Tile.Construction.Family.Inventory.incomingTiles_eq_fibre` plus a family fibre law).

* `Driver.mapTiles f`: the renamed driver (same states, positions, blockers);
* `routeOK_transport'`: the route certificate for every route whose non-exit tiles
  have preserved receivers (the exit is checked for its position and label only);
* `Obligations.mapTiles`: the obligations of the renamed driver in `U`, against
  the canonical index of `U`.
-/

set_option autoImplicit false

namespace Tile.Construction.Travel.TdnTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver

variable {d : ℕ} {Label Label' : Type*} [DecidableEq Label] [DecidableEq Label']

omit [DecidableEq Label] [DecidableEq Label'] in
theorem translateMove_mapMove (f : PhysicalTile d Label → PhysicalTile d Label')
    (v : Position d) (m : PhysicalMove (d := d) (Label := Label)) :
    translateMove v (mapMove f m) = mapMove f (translateMove v m) := rfl

end Tile.Construction.Travel.TdnTransport
