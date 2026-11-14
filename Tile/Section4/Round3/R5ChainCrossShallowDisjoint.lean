/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossFinalXYZ
public import Tile.Section4.Round3.R5ChainCrossLiteralNoMatch

@[expose] public section


/-! # Actual shallow chain cells avoid every crossing receiver -/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossShallowDisjoint

open Tile.Section4.Round3
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx chainRouteIdx)
open Tile.Section4.Round3.R5LaneR5 (laneCell)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.P5ScheduleEntryPieces (chainParts)

/-- Exact shallow disjointness for the original chain and crossing generators.
The sender macroblock and M remain arbitrary. -/
theorem shallow_not_cross
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro) :
    laneCell n e (keyPos x.1) ∉
      R5ServiceModel.crossCells n (R5ChainCrossSplit.passTemplates n) b := by
  intro hc
  obtain ⟨u, hu, hux, huy, hqz⟩ :=
    R5ChainCrossFinalXYZ.actual_final_xyz hx hy e b hc
  obtain ⟨m, k, c, hm, -, hphase, hU⟩ :=
    R5ChainCrossTdnPhysicalShape.tdnCells_physical_shape n hu
  have hxroute : x ∈ chainRouteIdx (chainParts (R5PayloadScale.r5C n) M) := by
    simpa [ProbeScheduleIdx.chainIdx, P5ScheduleEntryPieces.chainParts] using hx
  obtain ⟨part, hpart, t, ht, hcoord⟩ :=
    R5LaneExtra.mem_chainRouteIdx (chainParts (R5PayloadScale.r5C n) M) x hxroute
  rcases part with ⟨K, col⟩
  have hCL : (R5PayloadScale.r5C n : ℤ) + 2 = RetentionR5Home.Lz n := by
    have h := congrArg (fun z : ℕ => (z : ℤ)) (R5PayloadScale.r5C_add_two n)
    simpa [RetentionR5Home.Lz] using h
  have hm' : (m : ℤ) + 1 = (R5PayloadScale.r5C n : ℤ) + 2 := by omega
  have hty : t.2.1 ≤ 8 := by
    rw [hcoord] at hy
    simpa using hy
  have hyrel : c.2.1 = t.2.1 + 17 := by
    have hcy := congrArg (fun p : ScaleR5.Pt => p.2.1) hU
    change u.2.1 = c.2.1 at hcy
    have hqy : (keyPos x.1) 1 = t.2.1 := by rw [hcoord]; rfl
    omega
  have hzrel : t.2.2.1 = c.2.2 + 7 := by
    have hcz := congrArg (fun p : ScaleR5.Pt => p.2.2) hU
    change u.2.2 = c.2.2 at hcz
    have hqz' : (keyPos x.1) 2 = t.2.2.1 := by rw [hcoord]; rfl
    omega
  have hxrel : 32 * col + t.1 = c.1 - 32 * (k : ℤ) + 32 * (m : ℤ) := by
    have hcx := congrArg (fun p : ScaleR5.Pt => p.1) hU
    have hqx : (keyPos x.1) 0 = 32 * col + t.1 := by rw [hcoord]; rfl
    omega
  exact R5ChainCrossLiteralNoMatch.literal_no_match
    (R5PayloadScale.r5C n) M m k K col t c hpart ht hm' hty hyrel hzrel hxrel hphase

end Tile.Section4.Round3.R5ChainCrossShallowDisjoint

#print axioms Tile.Section4.Round3.R5ChainCrossShallowDisjoint.shallow_not_cross
