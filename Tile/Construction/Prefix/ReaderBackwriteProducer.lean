/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixReader
public import Tile.Construction.Probe.GuideProducer
public import Tile.Construction.Prefix.StationGeometryCells
import all Tile.Construction.Prefix.ReaderTemplates

@[expose] public section


/-!
# The Q6SER backwrite cell belongs to the trigger template

The route-B corner of the RET reader is supplied by the BACKWRITE detour of
the Q6SER trigger station (the station read in state `q_BODY_15_0_p00` with
bit `0`, station class `2`): its cell `(-96, 20, -15)` in the station frame
(role `Q6SER_BACKWRITE_366` of the generator).  Unlike the PROBE6 guide cell,
this cell belongs to one template only, so the production statement is per
station:

* `Driver.passSchedule_station_hits`: a cell of the template of one station
  of a row is placed at that station's origin;
* `backwrite_mem`: the trigger template contains `(-96, 20, -15)`.

The forced-prefix production theorem is in `Q6serBackwriteForced`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderBackwriteProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.PrefixReader
open Tile.Construction.Prefix.ReaderWord (qrun)

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **Template cells are placed at their station.**  For a station `t` of the
row `w` read from `s` (entered state, symbol, remaining suffix), every cell of
its template is placed, in the pass schedule of the row, translated to the
origin of the station with `t.2.2.length` symbols still to read. -/
theorem passSchedule_station_hits (D : Driver d Label) (S : System d Label) :
    ∀ (w : List Bool) (s : D.State) (t : D.State × Bool × List Bool),
      t ∈ D.stations s w → ∀ c ∈ (D.template t.1 t.2.1).map Prod.fst,
        ∃ pl ∈ D.passSchedule S s w,
          pl.position = Position.translate (D.origin t.2.2.length) c := by
  intro w
  induction w with
  | nil => intro s t ht; simp at ht
  | cons b w ih =>
      intro s t ht c hc
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons]
      rcases ht with rfl | ht
      · obtain ⟨m, hm, hmc⟩ := List.mem_map.mp hc
        refine ⟨Move.toPlacement S (translateMove (D.origin w.length) m),
          List.mem_append_left _ ?_, ?_⟩
        · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
            Tile.Construction.Passes.Driver.Driver.placed
          rw [List.map_map]
          exact List.mem_map.mpr ⟨m, hm, rfl⟩
        · simp [translateMove, hmc]
      · obtain ⟨pl, hmem, hpos⟩ := ih (D.step s b) t ht c hc
        exact ⟨pl, List.mem_append_right _ hmem, hpos⟩

end Hits

/-- The BACKWRITE cell `(-96, 20, -15)` of the Q6SER trigger station. -/
def backwriteCell : Position 3 := pos (-96) 20 (-15)

/-- **The trigger template contains the backwrite cell.** The trigger reads geometry `4`, the
trigger station path, and `(-96, 20, -15)` is cell `366` of its BACKWRITE link. -/
theorem backwrite_mem :
    backwriteCell ∈ (localMoves .q_BODY_15_0_p00 false).map Prod.fst := by
  have hlen := (stationSides_parts .q_BODY_15_0_p00 false).2.2.2.2.2.1
  rw [localMoves_fst]
  unfold qtemplate
  rw [List.map_fst_zip (le_of_eq hlen)]
  have hg : qgeoOf .q_BODY_15_0_p00 false = 4 := Eq.refl 4
  rw [hg, ← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
  have h366 : Tile.Construction.Prefix.Backwrite.backwritePoints[366]? = some (-96, 20, -15) := by
      decide
  unfold backwriteCell
  exact Tile.Construction.Prefix.StationGeometryCells.backwrite_index_mem _ _ _ _ h366


#print axioms passSchedule_station_hits
#print axioms backwrite_mem

end Tile.Construction.Prefix.ReaderBackwriteProducer
