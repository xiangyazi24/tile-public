/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossShallowDisjoint
public import Tile.Construction.Probe.TailScheduleBounds

@[expose] public section


/-! # Chain lane and actual crossing cells are disjoint -/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossDisjoint

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)
open Tile.Construction.Intake.Lane (laneCell)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)

/-- The original chain generator cannot produce a crossing cell at any sender
macroblock, for any intake orientation. -/
theorem chain_not_cross
    {n : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro) :
    laneCell n e (keyPos x.1) ∉
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b := by
  by_cases hy : x.1.2.1 ≤ 8
  · exact Tile.Construction.Chain.CrossShallowDisjoint.shallow_not_cross hx hy e b
  · have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
    have hbound := Tile.Construction.Probe.ScheduleIdx.chainIdx_bound
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n) hM x
          hx
    have hxroute : x ∈ chainRouteIdx
        (chainParts (Tile.Construction.Model.PayloadScale.r5C n)
            (Tile.Construction.Model.PayloadScale.r5M n)) := by
      simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
          Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
    have hyz := Tile.Construction.Intake.LaneExtra.chainRouteIdx_box _ x hxroute
    have hscale := Tile.Construction.Chain.RegionOwned.scale_facts n
    have hb : Tile.Construction.Chain.RegionOwned.InLaneBox n
        (Tile.Construction.Model.PayloadScale.r5C n) 0 (keyPos x.1) := by
      refine ⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      all_goals simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
          Tile.Construction.Intake.LaneExtra.keyPos_1,
        Tile.Construction.Intake.LaneExtra.keyPos_2] <;> omega
    have hydeep : 9 ≤ (keyPos x.1) 1 := by
      simp only [Tile.Construction.Intake.LaneExtra.keyPos_1]
      omega
    exact Tile.Construction.Chain.RegionOwned.deep_not_cross hb hydeep e
      (Tile.Construction.Chain.CrossSplit.passTemplates n) b

end Tile.Construction.Chain.CrossDisjoint

#print axioms Tile.Construction.Chain.CrossDisjoint.chain_not_cross
