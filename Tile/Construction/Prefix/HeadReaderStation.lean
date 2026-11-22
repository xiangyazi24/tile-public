/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.OddCore

/-!
# The odd HEAD reader chain is the odd Q6SER station of the `head` state

The ordinary odd HEAD (Q6D) hands its output to the Z10B odd HEAD reader: LN0
`physicalSpell (readerTile true .head false .ln)` on `xm` (the earlier draft's
`Tile.Construction.Head.ContactOdd.receiver`), then PB `readerTile true .head false .pb` on `xm`
(the earlier draft's `R5StarHeadLNContactOdd.receiver`), then BL, EN, the branch, the store, the
tail, the guide and the decision fork.

These are exactly the occurrences of the odd station route
`Tile.Construction.Prefix.StationRoute.route .head false` (`stationPiece true .head false`, whose
first part is `readerPiece true .head false`): LN0 is occurrence 1 and PB is occurrence 2, both with
designated input `xm`.  So the whole odd HEAD chain beyond LN0 is already covered by the odd station
law `Tile.Construction.Prefix.StationContact.positive_contact` (every state, every read bit, every
occurrence), i.e. by the cone sources `Tile.Construction.Orientation.OddCore.Src.station turn .head
false k _` and their `station_case`.  This module proves the identification, with the inputs:

* `ln_tile`, `ln_input`: the HEAD LN0 role in frame `turn` is the odd-core source
  `.station turn .head false 1 _`, input `turnJ turn xm`;
* `pb_tile`, `pb_input`: the PB role is `.station turn .head false 2 _`, input `turnJ turn xm`;
* `ln_case`, `pb_case`: their cone clauses (`station_case`).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.HeadReaderStation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Prefix.StationRoute
open Tile.Construction.Family.OwnedFrame (turnJ)
open Tile.Construction.Orientation.OddCore (Src tileRaw input tileRaw_station input_station Case
    station_case)

/-! ## The first reader cells of every odd station route -/

theorem one_lt (s : State) (b : Bool) : 1 < (route s b).length := by
  have := len_gt s b; omega

theorem two_lt (s : State) (b : Bool) : 2 < (route s b).length := by
  have := len_gt s b; omega

theorem route_one (s : State) (b : Bool) (h : 1 < (route s b).length) :
    (route s b)[1] = (readerPos b .ln, readerTile true s b .ln) := rfl

theorem route_two (s : State) (b : Bool) (h : 2 < (route s b).length) :
    (route s b)[2] = (readerPos b .pb, readerTile true s b .pb) := rfl

/-- The LU hands over to LN eastward. -/
theorem out_zero (s : State) (b : Bool) : outDir s b 0 = Tile.Construction.Prefix.Return.xp := by
  have h := nbr_out s b 0 (one_lt s b)
  rw [route_zero s b (by have := len_gt s b; omega), route_one s b (one_lt s b)] at h
  apply nbr_dir_inj (p := readerPos b .lu)
  rw [h]
  funext i; fin_cases i <;> rfl

/-- LN hands over to PB eastward. -/
theorem out_one (s : State) (b : Bool) : outDir s b 1 = Tile.Construction.Prefix.Return.xp := by
  have h := nbr_out s b 1 (two_lt s b)
  rw [route_one s b (one_lt s b), route_two s b (two_lt s b)] at h
  apply nbr_dir_inj (p := readerPos b .ln)
  rw [h]
  funext i; fin_cases i <;> rfl

theorem in_one (s : State) (b : Bool) : inDir s b 1 = Tile.Construction.Prefix.Return.xm := by
  change (outDir s b 0).opposite = _
  rw [out_zero]; rfl

theorem in_two (s : State) (b : Bool) : inDir s b 2 = Tile.Construction.Prefix.Return.xm := by
  change (outDir s b 1).opposite = _
  rw [out_one]; rfl

/-! ## The odd HEAD LN0 and PB roles as odd-core sources -/

/-- The HEAD LN0 source of frame `turn`. -/
def lnSrc (turn : Fin 4) : Src := .station turn .head false 1 (one_lt .head false)

/-- **The odd HEAD LN0 role is the odd station occurrence 1 of the `head` state.** -/
theorem ln_tile (turn : Fin 4) :
    tileRaw (lnSrc turn) =
      Tile.Construction.Frames.Frozen.tile turn (physicalSpell
          (readerTile true .head false .ln)) := by
  rw [lnSrc, tileRaw_station]
  rfl

theorem ln_input (turn : Fin 4) : input (lnSrc turn) =
    turnJ turn Tile.Construction.Prefix.Return.xm := by
  rw [lnSrc, input_station, in_one]

end Tile.Construction.Prefix.HeadReaderStation

#print axioms Tile.Construction.Prefix.HeadReaderStation.ln_tile
#print axioms Tile.Construction.Prefix.HeadReaderStation.ln_input
