/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossSelectedDepth

@[expose] public section


/-!
# Exact final-pass reduction for an actual shallow chain crossing

The original `crossCells` occurrence retains its generated source cell. Its
selected-face depth triggers the existing notch theorem, leaving exactly the
last TDN pass of each chain and fixing the source row height.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalNotch

open Tile.Construction.Chain.RetentionHome (Site leg place)
open Tile.Construction.Model.ServiceInstallLayout (slice destination)
open Tile.Construction.Intake.Lane (laneCell lanePt)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)
open Tile.Construction.Native.RetentionNotch (depthOf)

/-- An actual shallow chain/crossCells occurrence uses exactly one final TDN
pass, and its source row is seventeen above the chain template row. -/
theorem actual_final_notch
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      Tile.Construction.Model.ServiceModel.crossCells n
          (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Tile.Construction.Model.Scale.Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
      u ∈ (Tile.Construction.Chain.CrossSplit.passTemplates n).cells s i ∧
      laneCell n e (keyPos x.1) =
        place n (slice.embed b) side ((leg n s).place i u) ∧
      Tile.Construction.Chain.RetentionCommit.face side s = e.2 ∧
      ((s = .c0tdn ∧ i = 11) ∨
       (s = .c1tdn ∧ i = 8) ∨
       (s = .c3tdn ∧ i = 2)) ∧
      u.2.1 = (keyPos x.1) 1 + 17 := by
  obtain ⟨side, s, i, u, hlo, hhi, hu, hp, hf⟩ :=
    Tile.Construction.Chain.CrossFaceSource.cross_source_face hx hy e b hc
  have hb : b = e.1 :=
    Tile.Construction.Chain.CrossFaceNormalize.chain_cross_source hx hy e b hc
  have hne := hc.1.2
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  have hcoord :
      Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n e.2 (keyPos x.1) := by
    have h := hp
    unfold Tile.Construction.Intake.Lane.laneCell at h
    rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed b)
        (Tile.Construction.Chain.RetentionCommit.face side s), hf, hb,
      ← Tile.Construction.Model.ServiceInstallLayout.embed_destination e] at h
    have h' := congrArg
      (Tile.Construction.Model.ServiceModel.centred n (slice.embed (destination e))) h
    simpa only [Tile.Construction.Model.ServiceModel.centred_at, hf] using h'.symm
  rw [hf] at hcoord
  have hylo : 2 ≤ (keyPos x.1) 1 :=
    (Tile.Construction.Chain.CrossFaceNormalize.chainIdx_shallow_xy hx hy).2.2.1
  have hd : 113 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Chain.RetentionCommit.face side s)
      (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side)) := by
    rw [hf, hcoord, Tile.Construction.Chain.CrossSelectedDepth.selected_depth]
    omega
  obtain ⟨hsite, hdepth, -⟩ :=
    Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi
      ((Tile.Construction.Chain.CrossSplit.passTemplates n).box s i u hu) hout hd
  rw [hf, hcoord, Tile.Construction.Chain.CrossSelectedDepth.selected_depth] at hdepth
  refine ⟨side, s, i, u, hlo, hhi, hu, hp, hf, hsite, ?_⟩
  omega

end Tile.Construction.Chain.CrossFinalNotch

#print axioms Tile.Construction.Chain.CrossFinalNotch.actual_final_notch
