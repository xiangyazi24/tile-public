/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossShallowDisjoint
public import Tile.Section4.Round3.P5ScheduleBounds

@[expose] public section


/-! # Chain lane and actual crossing cells are disjoint -/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossDisjoint

open Tile.Section4.Round3
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx chainRouteIdx)
open Tile.Section4.Round3.R5LaneR5 (laneCell)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.P5ScheduleEntryPieces (chainParts)

/-- The original chain generator cannot produce a crossing cell at any sender
macroblock, for any intake orientation. -/
theorem chain_not_cross
    {n : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) (R5PayloadScale.r5M n))
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro) :
    laneCell n e (keyPos x.1) ∉
      R5ServiceModel.crossCells n (R5ChainCrossSplit.passTemplates n) b := by
  by_cases hy : x.1.2.1 ≤ 8
  · exact R5ChainCrossShallowDisjoint.shallow_not_cross hx hy e b
  · have hM := R5PayloadScale.r5M_le_r5C n
    have hbound := ProbeScheduleIdx.chainIdx_bound
      (R5PayloadScale.r5C n) (R5PayloadScale.r5M n) hM x hx
    have hxroute : x ∈ chainRouteIdx
        (chainParts (R5PayloadScale.r5C n) (R5PayloadScale.r5M n)) := by
      simpa [ProbeScheduleIdx.chainIdx, P5ScheduleEntryPieces.chainParts] using hx
    have hyz := R5LaneExtra.chainRouteIdx_box _ x hxroute
    have hscale := P7RegionOwned.scale_facts n
    have hb : P7RegionOwned.InLaneBox n (R5PayloadScale.r5C n) 0 (keyPos x.1) := by
      refine ⟨R5PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      all_goals simp only [R5LaneExtra.keyPos_0, R5LaneExtra.keyPos_1,
        R5LaneExtra.keyPos_2] <;> omega
    have hydeep : 9 ≤ (keyPos x.1) 1 := by
      simp only [R5LaneExtra.keyPos_1]
      omega
    exact P7RegionOwned.deep_not_cross hb hydeep e
      (R5ChainCrossSplit.passTemplates n) b

end Tile.Section4.Round3.R5ChainCrossDisjoint

#print axioms Tile.Section4.Round3.R5ChainCrossDisjoint.chain_not_cross
