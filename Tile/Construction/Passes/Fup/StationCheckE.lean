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
# FUP station route checks, parity `e` (BOARD P11)

The whole-inventory route check `rawRouteCheck` (`Tile.Construction.Passes.Fup.Stock`) of
every FUP station template at parity `e`: all nine states `FUP.(j+1)`, both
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

namespace Tile.Construction.Passes.Fup.StationCheckE

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteShift

private theorem idWalk_e_ff : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk false false
    false = true := by
  decide +kernel

private theorem walk_e_ff : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB false false
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_e_ff

private theorem idWalk_e_ft : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk false false
    true = true := by
  decide +kernel

private theorem walk_e_ft : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB false false
    true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_e_ft

private theorem idWalk_e_tf : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk false true
    false = true := by
  decide +kernel

private theorem walk_e_tf : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB false true
    false = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_e_tf

private theorem idWalk_e_tt : Tile.Construction.Passes.Fup.IdentityWalk.idStationWalk false true
    true = true := by
  decide +kernel

private theorem walk_e_tt : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB false true
    true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.stationWalkB_eq]
  exact idWalk_e_tt

private theorem walk_e (b final : Bool) : Tile.Construction.Passes.Fup.TemplateTables.stationWalkB
    false b final = true := by
  cases b <;> cases final
  exacts [walk_e_ff, walk_e_ft, walk_e_tf, walk_e_tt]

/-- **The route check of every parity-`e` station.** -/
theorem route_e (j : Fin 9) (b final : Bool) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable j false b ++ [exitTable j false final]) = true := by
  rw [stationTable_shift, exitTable_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_station j false b final)
    (Tile.Construction.Passes.Fup.TemplateTables.station_route0 false b final (walk_e b final))

end Tile.Construction.Passes.Fup.StationCheckE
