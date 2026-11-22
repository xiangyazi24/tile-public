/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossSiteKinds
public import Tile.Construction.Native.RegionShallow

@[expose] public section


/-!
# Height separation of the two TRAVEL crossing sites from P7 chain cells

The stage-4 and stage-5 crossing legs start at z=21; their standard template
box only extends eight cells downward. The fixed shallow chain pieces stay
at z<=11. The other three crossing sites are TDN and need separate checks.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossStageDepth

open Tile.Construction.Native.RegionShallow (allK mem_allK)
open Tile.Construction.Probe.ScheduleIdx (chainIdx IdxEntry)
open Tile.Construction.Prefix.Q6serGen (chainTmpl)
open Tile.Construction.Chain.RetentionHome (Site leg place)
open Tile.Construction.Model.ServiceInstallLayout (slice)
open Tile.Construction.Intake.Lane (laneCell)
open Tile.Construction.Intake.LaneExtra (keyPos)

/-- Every side of an intake preserves the chain cell's z-coordinate. -/
theorem laneCell_z (n : ℕ) (e : Tile.ATAM.R5Service.Edge)
    (q : Tile.Geometry.Position 3) :
    laneCell n e q 2 = Tile.Construction.Model.Repr.halfScale n + q 2 := by
  obtain ⟨b, s⟩ := e
  fin_cases s <;>
    simp [laneCell, Tile.Construction.Intake.Lane.lanePt,
        Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Model.ServiceInstallLayout.rotSide, slice,
      Tile.Construction.Encoding.GridLayout.slice,
      Tile.Blocks.SliceEmbedding.plane2In3, Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Chain.CrossStageDepth
