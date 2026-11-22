/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.RouteShift
public import Tile.Construction.Passes.Fup.TemplateTables
public import Tile.Construction.Passes.Fup.IdentityWalk
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Passes.Fup.IdentityWalk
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

The whole-inventory route check `rawRouteCheck` (`Tile.Construction.Passes.Fup.Stock`) of
every FUP station template at parity `o`: all nine states `FUP.(j+1)`, both
read bits, both finalities, with blockers the read guard
`readGuardCell b`, the exit guard `exitGuardCell final` and the launch
parent `(-1,1,0)` (the source analysis geometry, verified against the `fup_replay.py`
trace).  Pass `0` is proved from the generator
(`Tile.Construction.Passes.Fup.TemplateTables.station_route0`: the typed station of
`Tile.Construction.Passes.Lift.Lift1J`, its face law, and the pinned numbering; no receiver bucket
is read; the walk is evaluated at the identity transition,
`Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq`, without the transition table); every
other pass is pass `0` with its rows shifted and follows by
`Tile.Construction.Passes.Fup.RouteShift.rawRouteCheck_shift_append`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StationCheckO

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteShift

private theorem idWalk_o_ff : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk true false
    false = true := by
  decide +kernel

private theorem walk_o_ff : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB true false
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_o_ff

private theorem idWalk_o_ft : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk true false
    true = true := by
  decide +kernel

private theorem walk_o_ft : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB true false
    true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_o_ft

private theorem idWalk_o_tf : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk true true
    false = true := by
  decide +kernel

private theorem walk_o_tf : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB true true
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_o_tf

private theorem idWalk_o_tt : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk true true
    true = true := by
  decide +kernel

private theorem walk_o_tt : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB true true
    true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_o_tt

private theorem walk_o (b final : Bool) : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB
    true b final = true := by
  cases b <;> cases final
  exacts [walk_o_ff, walk_o_ft, walk_o_tf, walk_o_tt]

/-- **The route check of every parity-`o` station.** -/
theorem route_o (j : Fin 9) (b final : Bool) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable j true b ++ [exitTable j true final]) = true := by
  rw [stationTable_shift, exitTable_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_station j true b final)
    (Tile.Construction.Passes.Fup.TemplateTables.station_route0 true b final (walk_o b final))

end Tile.Construction.Passes.Fup.StationCheckO
