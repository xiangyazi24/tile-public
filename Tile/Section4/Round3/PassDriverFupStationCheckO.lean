/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFupRouteShift
public import Tile.Section4.Round3.PassDriverFupGen
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Init.Data.Bool
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Cast
import all Init.Data.Array.DecidableEq
import all Init.Data.List.FinRange
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.GetElem
import all Init.Core

@[expose] public section


/-!
# FUP station route checks, parity `o` (BOARD P11)

The whole-inventory route check `rawRouteCheck` (`PassDriverFUPStock`) of
every FUP station template at parity `o`: all nine states `FUP.(j+1)`, both
read bits, both finalities, with blockers the read guard
`readGuardCell b`, the exit guard `exitGuardCell final` and the launch
parent `(-1,1,0)` (the source analysis geometry, verified against the `fup_replay.py`
trace).  Pass `0` is proved from the generator (`PassDriverFupGen.station_route0`: the
typed station of `R5Lift1J`, its face law, and the pinned numbering; no receiver bucket is
read); every other pass is pass `0` with its rows shifted and follows by
`PassDriverFupRouteShift.rawRouteCheck_shift_append`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFupStationCheckO

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFup
open Tile.Section4.Round3.PassDriverFupTables
open Tile.Section4.Round3.PassDriverFupRouteShift

private theorem walk_o_ff : PassDriverFupGen.stationWalkB true false false = true := by
  decide +kernel

private theorem walk_o_ft : PassDriverFupGen.stationWalkB true false true = true := by
  decide +kernel

private theorem walk_o_tf : PassDriverFupGen.stationWalkB true true false = true := by
  decide +kernel

private theorem walk_o_tt : PassDriverFupGen.stationWalkB true true true = true := by
  decide +kernel

private theorem walk_o (b final : Bool) : PassDriverFupGen.stationWalkB true b final = true := by
  cases b <;> cases final
  exacts [walk_o_ff, walk_o_ft, walk_o_tf, walk_o_tt]

/-- **The route check of every parity-`o` station.** -/
theorem route_o (j : Fin 9) (b final : Bool) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable j true b ++ [exitTable j true final]) = true := by
  rw [stationTable_shift, exitTable_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_station j true b final)
    (PassDriverFupGen.station_route0 true b final (walk_o b final))

end Tile.Section4.Round3.PassDriverFupStationCheckO
