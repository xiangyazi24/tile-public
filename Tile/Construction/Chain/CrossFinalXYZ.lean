/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossFinalX
public import Tile.Construction.Chain.CrossFinalZ

@[expose] public section


/-! # One actual TDN source witness with all three coordinate relations -/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalXYZ

open Tile.Construction.Chain.RetentionHome (leg)
open Tile.Construction.Model.ServiceInstallLayout (slice destination)
open Tile.Construction.Intake.Lane (laneCell lanePt)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)
open Tile.Construction.Chain.Templates (tdnCells)

/-- The x, y, and z equations refer to the same generated TDN cell. -/
theorem actual_final_xyz
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    ∃ u ∈ tdnCells n,
      u.1 = (keyPos x.1) 0 ∧
      u.2.1 = (keyPos x.1) 1 + 17 ∧
      (keyPos x.1) 2 = 7 + u.2.2 := by
  obtain ⟨side, s, i, u, -, -, -, htdn, hp, hf, hs, hyrow⟩ :=
    Tile.Construction.Chain.CrossFinalTdnSource.actual_final_tdn_source hx hy e b hc
  have hb : b = e.1 :=
    Tile.Construction.Chain.CrossFaceNormalize.chain_cross_source hx hy e b hc
  have hcoord :
      Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n (Tile.Construction.Chain.RetentionCommit.face side s) (keyPos x.1) := by
    have h := hp
    unfold Tile.Construction.Intake.Lane.laneCell at h
    rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed b)
        (Tile.Construction.Chain.RetentionCommit.face side s), hf, hb,
      ← Tile.Construction.Model.ServiceInstallLayout.embed_destination e] at h
    have h' := congrArg
      (Tile.Construction.Model.ServiceModel.centred n (slice.embed (destination e))) h
    simpa only [Tile.Construction.Model.ServiceModel.centred_at, hf] using h'.symm
  have hxcoord := Tile.Construction.Chain.CrossFinalX.final_local_x n side s i u (keyPos x.1) hs
      hcoord
  have hz := congrFun hp 2
  have hslic : (slice.embed b) 2 = 0 := rfl
  rw [Tile.Construction.Chain.CrossStageDepth.laneCell_z,
      Tile.Construction.Intake.LaneExtra.keyPos_2,
    Tile.Construction.Chain.RetentionHome.place_z, hslic, mul_zero, zero_add,
    Tile.Construction.Chain.CrossFinalZ.final_site_z n s i u hs] at hz
  have hz' : (keyPos x.1) 2 = 7 + u.2.2 := by
    rw [Tile.Construction.Intake.LaneExtra.keyPos_2]
    omega
  exact ⟨u, htdn, hxcoord.symm, hyrow, hz'⟩

end Tile.Construction.Chain.CrossFinalXYZ

#print axioms Tile.Construction.Chain.CrossFinalXYZ.actual_final_xyz
