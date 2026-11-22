/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossFaceNormalize

@[expose] public section


/-!
# Recover the actual source face of a shallow chain crossing

The crossing witness supplies a side, site, pass and generated cell. Its
receiver block index forces that source face to equal the selected lane face.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFaceSource

open Tile.Construction.Chain.RetentionHome (Site leg place vec)
open Tile.Construction.Model.ServiceInstallLayout (slice)
open Tile.Construction.Intake.Lane (laneCell)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)

private theorem face_of_vec_eq (f g : Fin 4)
    (h : vec (Tile.Construction.Chain.RetentionCommit.dirOf f) =
      vec (Tile.Construction.Chain.RetentionCommit.dirOf g)) : f = g := by
  fin_cases f <;> fin_cases g <;>
    simp [Tile.Construction.Chain.RetentionCommit.dirOf, vec] at h ⊢

/-- The actual source occurrence of a shallow chain crossing has the
lane-selected receiving face, for arbitrary sender block and all turns. -/
theorem cross_source_face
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
      Tile.Construction.Chain.RetentionCommit.face side s = e.2 := by
  have hb : b = e.1 :=
    Tile.Construction.Chain.CrossFaceNormalize.chain_cross_source hx hy e b hc
  have hbox := Tile.Construction.Chain.CrossFaceNormalize.chainIdx_shallow_inLaneBox hx hy
  obtain ⟨side, s, i, hlo, hhi, u, hu, hp⟩ := hc.1.1
  have hne := hc.1.2
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _ hin
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
    ((Tile.Construction.Chain.CrossSplit.passTemplates n).box s i u hu) hout
  have hsrc :
      Tile.Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (laneCell n e (keyPos x.1)) =
      slice.embed b + vec (Tile.Construction.Chain.RetentionCommit.dirOf
        (Tile.Construction.Chain.RetentionCommit.face side s)) := by
    rw [hp, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n (slice.embed b)
        (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
        (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  have hhome := Tile.Construction.Chain.RegionOwned.deep_home hbox e
  rw [hhome, Tile.Construction.Model.ServiceInstallLayout.embed_destination e, hb] at hsrc
  have hdir :
      vec (Tile.Construction.Chain.RetentionCommit.dirOf e.2) =
      vec (Tile.Construction.Chain.RetentionCommit.dirOf
          (Tile.Construction.Chain.RetentionCommit.face side s)) :=
    add_left_cancel hsrc
  exact ⟨side, s, i, u, hlo, hhi, hu, hp,
    (face_of_vec_eq e.2 (Tile.Construction.Chain.RetentionCommit.face side s) hdir).symm⟩

end Tile.Construction.Chain.CrossFaceSource

#print axioms Tile.Construction.Chain.CrossFaceSource.cross_source_face
