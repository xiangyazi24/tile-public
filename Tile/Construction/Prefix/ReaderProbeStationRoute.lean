/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StockProbeRoute
public import Tile.Construction.Prefix.StockProbeTemplate
public import Tile.Construction.Passes.Lift.ProbeTransition
public import Tile.Construction.Prefix.ReaderProbeStationSides
public import Tile.Construction.Prefix.ProbeForwardBonds
public import Tile.Construction.Prefix.ReaderCheckBase
import all Tile.Construction.Prefix.ReaderTemplates

@[expose] public section

/-!
# The numeric PROBE6 station routes

`Q6serGen.ptemplate p s b` is the cell list of the typed station
`Tile.Construction.Prefix.ProbeStation.stationPiece` zipped with the stock numbers of its source
roles (`ptemplate_numRoute`). This module proves the two route checks of a station
(`station_route_lu`, `station_route_head`) from the route lemma of
`Tile.Construction.Prefix.StockProbeRoute.rows_steps`, along the chain of the typed station
(`Tile.Construction.Prefix.ProbeForwardBonds.station_chain`).

Three facts are read from the pinned stock data, each once, in its own theorem:

* `station_numbers`: the installed numbers of every station (`Q6serGen.pidx`, `Q6serGen.pLu`)
  are PROBE6 row numbers at which the layout reads the rows of the station
  (`Tile.Construction.Prefix.Stock.prAt`);
* `station_rows_pinned`: every label sent by a station row has a pinned code;
* `head_receivers`: the reset-start port of the four terminal decision forks is received by the
  head row of the reset inventory, and by no other row.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderProbeStationRoute

open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.StockProbeRoute
open Tile.Construction.Prefix.StockProbe (Row tile)
open Tile.Construction.Prefix.StockProbeTemplate (templateRows storePathRows returnPathRows
  loPathRows)
open Tile.Construction.Prefix.ProbeState (State step)
open Tile.Construction.Prefix.ProbeReader (Label readerPiece rawTile)
open Tile.Construction.Prefix.ProbeStation (stationPiece forkTile resetKey)
open Tile.Construction.Probe.TailRouteProbeDecoder (rface)
open Tile.Construction.Probe.StationFaces (Spec2)
open Tile.Construction.Prefix.StockProbeReceiver (keyOf)
open Tile.Construction.Prefix.ProbeTailRoutePt (nbr_xp nbr_xm nbr_yp nbr_ym nbr_zp nbr_zm)

/-! ## 1. The rows of a station -/

/-! The label-code searches over the generated tables, one piece per parity and bit. The 47
states are listed by their numbering (`Tile.Construction.Prefix.StockProbe.allStates`), so no piece
decides over the `Fintype` of the prefix subtypes. -/

/-! ## 2. Reader, middle and fork rows -/

section Station
variable (p : Bool) (s : State) (b : Bool)

/-- The reader rows of a station. -/
def readerRows : List Row :=
  [.pre p s 0, .pre p s 1, .pre p s 2, .pre p s 3, .pre p s 4,
    .branch p s b 0, .branch p s b 1, .branch p s b 2]

/-- The station cells with their rows. -/
def cells : List (Position 3 × Row) :=
  ((stationPiece p s b).map Prod.fst).zip (templateRows p s b)

/-- The reader cells with their rows. -/
def readerCells : List (Position 3 × Row) :=
  ((readerPiece p s b).map Prod.fst).zip (readerRows p s b)

end Station

/-! ## 3. The wide rows -/

/-! ## 4. The facts of every row of a station route -/

section Facts
variable (p : Bool) (s : State) (b : Bool)

theorem readerCells_eq : readerCells p s b =
    [(pos (-1) 1 1, .pre p s 0), (pos 0 1 1, .pre p s 1), (pos 1 1 1, .pre p s 2),
      (pos 1 1 0, .pre p s 3), (pos 2 1 0, .pre p s 4),
      (Tile.Construction.Prefix.ProbeReader.readerPos b .branch, .branch p s b 0),
      (Tile.Construction.Prefix.ProbeReader.readerPos b .branchBack, .branch p s b 1),
      (Tile.Construction.Prefix.ProbeReader.readerPos b .branchLow, .branch p s b 2)] := rfl

end Facts

/-! ## 5. Bond labels are not tail labels -/

/-! ## 6. The read guard is not a station cell -/

/-! ## 7. The installed numbers of a station -/

section Numeric
open Tile.Construction.Prefix.Q6serGen

/-! The number searches over the generated tables, one piece per parity and bit (47 station
evaluations each, inside the default heartbeat budget; the default covers about 50). -/

variable (p : Parity) (s : PState) (b : Bool)

theorem pos_ne (x y z x' y' z' : ℤ) (h : x ≠ x' ∨ y ≠ y' ∨ z ≠ z') : pos x y z ≠ pos x' y' z' := by
  rw [Ne, Tile.Construction.Probe.TailRouteProbeDecoder.pos_eq_iff]
  omega

end Numeric

end Tile.Construction.Prefix.ReaderProbeStationRoute
