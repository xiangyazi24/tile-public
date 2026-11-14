/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossFinalX
public import Tile.Section4.Round3.R5ChainCrossFinalZ

@[expose] public section


/-! # One actual TDN source witness with all three coordinate relations -/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossFinalXYZ

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (leg)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice destination)
open Tile.Section4.Round3.R5LaneR5 (laneCell lanePt)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx)
open Tile.Section4.Round3.R5ChainTemplatesGen (tdnCells)

/-- The x, y, and z equations refer to the same generated TDN cell. -/
theorem actual_final_xyz
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      R5ServiceModel.crossCells n (R5ChainCrossSplit.passTemplates n) b) :
    ∃ u ∈ tdnCells n,
      u.1 = (keyPos x.1) 0 ∧
      u.2.1 = (keyPos x.1) 1 + 17 ∧
      (keyPos x.1) 2 = 7 + u.2.2 := by
  obtain ⟨side, s, i, u, -, -, -, htdn, hp, hf, hs, hyrow⟩ :=
    R5ChainCrossFinalTdnSource.actual_final_tdn_source hx hy e b hc
  have hb : b = e.1 :=
    R5ChainCrossFaceNormalize.chain_cross_source hx hy e b hc
  have hcoord :
      RetentionR5Commit.recv (ScaleR5.scaleR5 n)
        (RetentionR5Commit.face side s)
        (ScaleR5.rot ((leg n s).place i u) side) =
      lanePt n (RetentionR5Commit.face side s) (keyPos x.1) := by
    have h := hp
    unfold R5LaneR5.laneCell at h
    rw [RetentionR5Commit.place_eq_at,
      RetentionR5Commit.at_recv n (slice.embed b)
        (RetentionR5Commit.face side s), hf, hb,
      ← R5ServiceInstallLayout.embed_destination e] at h
    have h' := congrArg
      (R5ServiceModel.centred n (slice.embed (destination e))) h
    simpa only [R5ServiceModel.centred_at, hf] using h'.symm
  have hxcoord := R5ChainCrossFinalX.final_local_x n side s i u (keyPos x.1) hs hcoord
  have hz := congrFun hp 2
  have hslic : (slice.embed b) 2 = 0 := rfl
  rw [R5ChainCrossStageDepth.laneCell_z, R5LaneExtra.keyPos_2,
    RetentionR5Home.place_z, hslic, mul_zero, zero_add,
    R5ChainCrossFinalZ.final_site_z n s i u hs] at hz
  have hz' : (keyPos x.1) 2 = 7 + u.2.2 := by
    rw [R5LaneExtra.keyPos_2]
    omega
  exact ⟨u, htdn, hxcoord.symm, hyrow, hz'⟩

end Tile.Section4.Round3.R5ChainCrossFinalXYZ

#print axioms Tile.Section4.Round3.R5ChainCrossFinalXYZ.actual_final_xyz
