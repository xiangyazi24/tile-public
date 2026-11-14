/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossFinalTdnSource
public import Tile.Section4.Round3.R5ChainCrossStageDepth

@[expose] public section


/-!
# Vertical coordinate of an actual final TDN crossing

Every last TDN pass has leg height seven, so the retained local generated
cell is seven below the chain frame cell if the physical cells coincide.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossFinalZ

open Tile.Section4.Round3
open Tile.Section4.Round3.RetentionR5Home (Site leg place)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)
open Tile.Section4.Round3.R5LaneR5 (laneCell)
open Tile.Section4.Round3.R5LaneExtra (keyPos)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx)
open Tile.Section4.Round3.R5ChainTemplatesGen (tdnCells)

/-- The three actual final TDN legs all have local height seven. -/
theorem final_site_z (n : ℕ) (s : Site) (i : ℤ)
    (u : ScaleR5.Pt)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2)) :
    ((leg n s).place i u).2.2 = 7 + u.2.2 := by
  rw [RetentionR5Home.leg_place_z]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [RetentionR5Home.leg]

/-- The original generated TDN cell of a shallow crossing satisfies both
exact local y and z relations to the chain entry. -/
theorem actual_final_yz
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Tile.ATAM.R5Service.Edge)
    (b : Tile.ATAM.R5Service.Macro)
    (hc : laneCell n e (keyPos x.1) ∈
      R5ServiceModel.crossCells n (R5ChainCrossSplit.passTemplates n) b) :
    ∃ u ∈ tdnCells n,
      u.2.1 = (keyPos x.1) 1 + 17 ∧
      (keyPos x.1) 2 = 7 + u.2.2 := by
  obtain ⟨side, s, i, u, -, -, -, htdn, hp, -, hs, hyrow⟩ :=
    R5ChainCrossFinalTdnSource.actual_final_tdn_source hx hy e b hc
  have hz := congrFun hp 2
  have hslic : (slice.embed b) 2 = 0 := rfl
  rw [R5ChainCrossStageDepth.laneCell_z, R5LaneExtra.keyPos_2,
    RetentionR5Home.place_z, hslic, mul_zero, zero_add,
    final_site_z n s i u hs] at hz
  have hz' : (keyPos x.1) 2 = 7 + u.2.2 := by
    rw [R5LaneExtra.keyPos_2]
    omega
  exact ⟨u, htdn, hyrow, hz'⟩

end Tile.Section4.Round3.R5ChainCrossFinalZ

#print axioms Tile.Section4.Round3.R5ChainCrossFinalZ.final_site_z
#print axioms Tile.Section4.Round3.R5ChainCrossFinalZ.actual_final_yz
