/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossFaceSource

@[expose] public section


/-!
# Exact depth of a shallow chain cell on its selected face

This is the four-turn arithmetic used by the existing notch certificate.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossSelectedDepth

open Tile.Section4.Round3
open Tile.Section4.Round3.R5LaneR5 (lanePt)
open Tile.Section4.Round3.RetentionR5Notch (depthOf)
open Tile.Section4.Round3.R5ServiceInstallLayout (rotSide gX gY)

/-- The selected face is exactly 114 plus the lane's local y coordinate deep. -/
theorem selected_depth (n : ℕ) (s : Fin 4) (q : Tile.Geometry.Position 3) :
    depthOf (ReprR5.halfScale n) s (lanePt n s q) = 114 + q 1 := by
  have hH := (P7RegionOwned.scale_facts n).1
  rw [hH]
  fin_cases s <;>
    simp [depthOf, lanePt, rotSide, gX, gY] <;> omega

end Tile.Section4.Round3.R5ChainCrossSelectedDepth

#print axioms Tile.Section4.Round3.R5ChainCrossSelectedDepth.selected_depth
