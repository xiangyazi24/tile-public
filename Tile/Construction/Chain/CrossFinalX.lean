/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossFinalTdnSource

@[expose] public section


/-!
# Tangential coordinate at the final TDN notch

All three final TDN site frames and all four rotations preserve the local
horizontal coordinate after passing to the selected receiver face.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossFinalX

open Tile.Construction.Chain.RetentionHome (Site leg place)
open Tile.Construction.Model.ServiceInstallLayout (slice destination)
open Tile.Construction.Intake.Lane (laneCell lanePt)
open Tile.Construction.Intake.LaneExtra (keyPos)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx)
open Tile.Construction.Chain.Templates (tdnCells)

/-- Exact tangential relation for a final TDN leg, in its own receiver face. -/
theorem final_local_x (n : ℕ) (side : Fin 4) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt) (q : Tile.Geometry.Position 3)
    (hs : (s = .c0tdn ∧ i = 11) ∨
      (s = .c1tdn ∧ i = 8) ∨
      (s = .c3tdn ∧ i = 2))
    (hcoord : Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
        (Tile.Construction.Chain.RetentionCommit.face side s)
        (Tile.Construction.Model.Scale.rot ((leg n s).place i u) side) =
      lanePt n (Tile.Construction.Chain.RetentionCommit.face side s) q) :
    q 0 = u.1 := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases side <;>
    simp [Tile.Construction.Chain.RetentionCommit.face,
        Tile.Construction.Chain.RetentionCommit.faceIdx,
      Tile.Construction.Chain.RetentionCommit.recv, Tile.Construction.Chain.RetentionCommit.dirOf,
      Tile.Construction.Chain.RetentionHome.leg, Tile.Construction.Chain.RetentionHome.Leg.place,
      Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
          Tile.Construction.Intake.Lane.lanePt,
      Tile.Construction.Model.ServiceInstallLayout.rotSide,
          Tile.Construction.Model.ServiceInstallLayout.gX,
      Tile.Construction.Model.ServiceInstallLayout.gY, Tile.Construction.Model.Scale.px]
          at hcoord <;>
    omega

end Tile.Construction.Chain.CrossFinalX

#print axioms Tile.Construction.Chain.CrossFinalX.final_local_x
