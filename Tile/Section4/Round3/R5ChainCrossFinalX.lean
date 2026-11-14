/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossFinalTdnSource

@[expose] public section


/-!
# Tangential coordinate at the final TDN notch

All three final TDN site frames and all four rotations preserve the local
horizontal coordinate after passing to the selected receiver face.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossFinalX

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (Site leg place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice destination)
open Tile.Section4.Round3.R5LaneR5 (laneCell lanePt)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx)
open Tile.Section4.Round3.R5ChainTemplatesGen (tdnCells)

/-- Exact tangential relation for a final TDN leg, in its own receiver face. -/
theorem final_local_x (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ)
    (u : ScaleR5.Pt) (q : Tile.Geometry.Position 3)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2))
    (hcoord : RetentionR5Commit.recv (ScaleR5.scaleR5 n)
        (RetentionR5Commit.face side s)
        (ScaleR5.rot ((leg n s).place i u) side) =
      lanePt n (RetentionR5Commit.face side s) q) :
    q 0 = u.1 := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases side <;>
    simp [RetentionR5Commit.face, RetentionR5Commit.faceIdx,
      RetentionR5Commit.recv, RetentionR5Commit.dirOf,
      RetentionR5Home.leg, RetentionR5Home.Leg.place,
      ScaleR5.rot, ScaleR5.rot1, R5LaneR5.lanePt,
      R5ServiceInstallLayout.rotSide, R5ServiceInstallLayout.gX,
      R5ServiceInstallLayout.gY, ScaleR5.px] at hcoord <;>
    omega

/-- A retained actual final TDN producer cell has local x equal to the
original chain-index x. -/
theorem actual_final_x
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      R5ServiceModel.crossCells n (R5ChainCrossSplit.passTemplates n) b) :
    ∃ u ∈ tdnCells n,
      u.1 = (keyPos x.1) 0 ∧
      u.2.1 = (keyPos x.1) 1 + 17 := by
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
  have hxcoord := final_local_x n side s i u (keyPos x.1) hs hcoord
  exact ⟨u, htdn, hxcoord.symm, hyrow⟩

end Tile.Section4.Round3.R5ChainCrossFinalX

#print axioms Tile.Section4.Round3.R5ChainCrossFinalX.final_local_x
#print axioms Tile.Section4.Round3.R5ChainCrossFinalX.actual_final_x
