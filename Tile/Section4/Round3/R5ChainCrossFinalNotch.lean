/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossSelectedDepth

@[expose] public section


/-!
# Exact final-pass reduction for an actual shallow chain crossing

The original `crossCells` occurrence retains its generated source cell. Its
selected-face depth triggers the existing notch theorem, leaving exactly the
last TDN pass of each chain and fixing the source row height.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossFinalNotch

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (Site leg place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice destination)
open Tile.Section4.Round3.R5LaneR5 (laneCell lanePt)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx)
open Tile.Section4.Round3.RetentionR5Notch (depthOf)

/-- An actual shallow chain/crossCells occurrence uses exactly one final TDN
pass, and its source row is seventeen above the chain template row. -/
theorem actual_final_notch
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      R5ServiceModel.crossCells n (R5ChainCrossSplit.passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : ScaleR5.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ (R5ChainCrossSplit.passTemplates n).cells s i ∧
      laneCell n e (keyPos x.1) =
        place n (slice.embed b) side ((leg n s).place i u) ∧
      RetentionR5Commit.face side s = e.2 ∧
      ((s = .c0tdn ∧ i = 11) ∨
       (s = .c1tdn ∧ i = 8) ∨
       (s = .c3tdn ∧ i = 2)) ∧
      u.2.1 = (keyPos x.1) 1 + 17 := by
  obtain ⟨side, s, i, u, hlo, hhi, hu, hp, hf⟩ :=
    R5ChainCrossFaceSource.cross_source_face hx hy e b hc
  have hb : b = e.1 :=
    R5ChainCrossFaceNormalize.chain_cross_source hx hy e b hc
  have hne := hc.1.2
  have hout : ¬ RetentionR5Commit.InCube (ReprR5.halfScale n)
      (ScaleR5.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, RetentionR5Commit.place_eq_at]
    exact RetentionR5Commit.blockIndex_at n _ hin
  have hcoord :
      RetentionR5Commit.recv (ScaleR5.scaleR5 n)
        (RetentionR5Commit.face side s)
        (ScaleR5.rot ((leg n s).place i u) side) =
      lanePt n e.2 (keyPos x.1) := by
    have h := hp
    unfold R5LaneR5.laneCell at h
    rw [RetentionR5Commit.place_eq_at,
      RetentionR5Commit.at_recv n (slice.embed b)
        (RetentionR5Commit.face side s), hf, hb,
      ← R5ServiceInstallLayout.embed_destination e] at h
    have h' := congrArg
      (R5ServiceModel.centred n (slice.embed (destination e))) h
    simpa only [R5ServiceModel.centred_at, hf] using h'.symm
  rw [hf] at hcoord
  have hylo : 2 ≤ (keyPos x.1) 1 :=
    (R5ChainCrossFaceNormalize.chainIdx_shallow_xy hx hy).2.2.1
  have hd : 113 ≤ depthOf (ReprR5.halfScale n)
      (RetentionR5Commit.face side s)
      (RetentionR5Commit.recv (ScaleR5.scaleR5 n)
        (RetentionR5Commit.face side s)
        (ScaleR5.rot ((leg n s).place i u) side)) := by
    rw [hf, hcoord, R5ChainCrossSelectedDepth.selected_depth]
    omega
  obtain ⟨hsite, hdepth, -⟩ :=
    RetentionR5Notch.notch_is_tdn12 n side s i u hlo hhi
      ((R5ChainCrossSplit.passTemplates n).box s i u hu) hout hd
  rw [hf, hcoord, R5ChainCrossSelectedDepth.selected_depth] at hdepth
  refine ⟨side, s, i, u, hlo, hhi, hu, hp, hf, hsite, ?_⟩
  omega

end Tile.Section4.Round3.R5ChainCrossFinalNotch

#print axioms Tile.Section4.Round3.R5ChainCrossFinalNotch.actual_final_notch
