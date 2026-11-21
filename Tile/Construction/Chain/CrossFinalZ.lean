/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossFinalTdnSource
public import Tile.Construction.Chain.CrossStageDepth

@[expose] public section


/-!
# Vertical coordinate of an actual final TDN crossing

Every last TDN pass has leg height seven, so the retained local generated
cell is seven below the chain frame cell if the physical cells coincide.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalZ

open Tile.Construction.Chain.RetentionHome (Site leg place)
open Tile.Construction.Model.ServiceInstallLayout (slice)
open Tile.Construction.Intake.Lane (laneCell)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)
open Tile.Construction.Chain.Templates (tdnCells)

/-- The three actual final TDN legs all have local height seven. -/
theorem final_site_z (n : ℕ) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2)) :
    ((leg n s).place i u).2.2 = 7 + u.2.2 := by
  rw [Tile.Construction.Chain.RetentionHome.leg_place_z]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Tile.Construction.Chain.RetentionHome.leg]

end Tile.Construction.Chain.CrossFinalZ

#print axioms Tile.Construction.Chain.CrossFinalZ.final_site_z
