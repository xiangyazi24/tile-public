/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossFinalXYZ
public import Tile.Construction.Chain.CrossLiteralNoMatch

@[expose] public section


/-! # Actual shallow chain cells avoid every crossing receiver -/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossShallowDisjoint

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)
open Tile.Construction.Intake.Lane (laneCell)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)

/-- Exact shallow disjointness for the original chain and crossing generators.
The sender macroblock and M remain arbitrary. -/
theorem shallow_not_cross
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro) :
    laneCell n e (keyPos x.1) ∉
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b := by
  intro hc
  obtain ⟨u, hu, hux, huy, hqz⟩ :=
    Tile.Construction.Chain.CrossFinalXYZ.actual_final_xyz hx hy e b hc
  obtain ⟨m, k, c, hm, -, hphase, hU⟩ :=
    Tile.Construction.Chain.CrossTdnPhysicalShape.tdnCells_physical_shape n hu
  have hxroute : x ∈ chainRouteIdx (chainParts (Tile.Construction.Model.PayloadScale.r5C n) M) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  obtain ⟨part, hpart, t, ht, hcoord⟩ :=
    Tile.Construction.Intake.LaneExtra.mem_chainRouteIdx
        (chainParts (Tile.Construction.Model.PayloadScale.r5C n) M) x hxroute
  rcases part with ⟨K, col⟩
  have hCL : (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 =
      Tile.Construction.Chain.RetentionHome.Lz n := by
    have h := congrArg (fun z : ℕ => (z : ℤ)) (Tile.Construction.Model.PayloadScale.r5C_add_two n)
    simpa [Tile.Construction.Chain.RetentionHome.Lz] using h
  have hm' : (m : ℤ) + 1 = (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 := by omega
  have hty : t.2.1 ≤ 8 := by
    rw [hcoord] at hy
    simpa using hy
  have hyrel : c.2.1 = t.2.1 + 17 := by
    have hcy := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.1) hU
    change u.2.1 = c.2.1 at hcy
    have hqy : (keyPos x.1) 1 = t.2.1 := by rw [hcoord]; rfl
    omega
  have hzrel : t.2.2.1 = c.2.2 + 7 := by
    have hcz := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.2.2) hU
    change u.2.2 = c.2.2 at hcz
    have hqz' : (keyPos x.1) 2 = t.2.2.1 := by rw [hcoord]; rfl
    omega
  have hxrel : 32 * col + t.1 = c.1 - 32 * (k : ℤ) + 32 * (m : ℤ) := by
    have hcx := congrArg (fun p : Tile.Construction.Model.Scale.Pt => p.1) hU
    have hqx : (keyPos x.1) 0 = 32 * col + t.1 := by rw [hcoord]; rfl
    omega
  exact Tile.Construction.Chain.CrossLiteralNoMatch.literal_no_match
    (Tile.Construction.Model.PayloadScale.r5C n) M m k K col t c hpart ht hm' hty hyrel hzrel hxrel
        hphase

end Tile.Construction.Chain.CrossShallowDisjoint

#print axioms Tile.Construction.Chain.CrossShallowDisjoint.shallow_not_cross
