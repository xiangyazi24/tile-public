/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossFaceNormalize

@[expose] public section


/-!
# Recover the actual source face of a shallow chain crossing

The crossing witness supplies a side, site, pass and generated cell. Its
receiver block index forces that source face to equal the selected lane face.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossFaceSource

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (Site leg place vec)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)
open Tile.Section4.Round3.R5LaneR5 (laneCell)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx)

private theorem face_of_vec_eq (f g : Fin 4)
    (h : vec (RetentionR5Commit.dirOf f) =
      vec (RetentionR5Commit.dirOf g)) : f = g := by
  fin_cases f <;> fin_cases g <;>
    simp [RetentionR5Commit.dirOf, vec] at h ⊢

/-- The actual source occurrence of a shallow chain crossing has the
lane-selected receiving face, for arbitrary sender block and all turns. -/
theorem cross_source_face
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
      RetentionR5Commit.face side s = e.2 := by
  have hb : b = e.1 :=
    R5ChainCrossFaceNormalize.chain_cross_source hx hy e b hc
  have hbox := R5ChainCrossFaceNormalize.chainIdx_shallow_inLaneBox hx hy
  obtain ⟨side, s, i, hlo, hhi, u, hu, hp⟩ := hc.1.1
  have hne := hc.1.2
  have hout : ¬ RetentionR5Commit.InCube (ReprR5.halfScale n)
      (ScaleR5.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, RetentionR5Commit.place_eq_at]
    exact RetentionR5Commit.blockIndex_at n _ hin
  have hs := RetentionR5Commit.strip_of_outside n side s i u hlo hhi
    ((R5ChainCrossSplit.passTemplates n).box s i u hu) hout
  have hsrc :
      Tile.Blocks.blockIndex (ReprR5.blockScale n)
        (laneCell n e (keyPos x.1)) =
      slice.embed b + vec (RetentionR5Commit.dirOf
        (RetentionR5Commit.face side s)) := by
    rw [hp, RetentionR5Commit.place_eq_at,
      RetentionR5Commit.at_recv n (slice.embed b)
        (RetentionR5Commit.face side s)]
    exact RetentionR5Commit.blockIndex_at n _
      (RetentionR5Commit.inCube_of_inStrip
        (RetentionR5Commit.half_ge' n) hs)
  have hhome := P7RegionOwned.deep_home hbox e
  rw [hhome, R5ServiceInstallLayout.embed_destination e, hb] at hsrc
  have hdir :
      vec (RetentionR5Commit.dirOf e.2) =
      vec (RetentionR5Commit.dirOf (RetentionR5Commit.face side s)) :=
    add_left_cancel hsrc
  exact ⟨side, s, i, u, hlo, hhi, hu, hp,
    (face_of_vec_eq e.2 (RetentionR5Commit.face side s) hdir).symm⟩

end Tile.Section4.Round3.R5ChainCrossFaceSource

#print axioms Tile.Section4.Round3.R5ChainCrossFaceSource.cross_source_face
