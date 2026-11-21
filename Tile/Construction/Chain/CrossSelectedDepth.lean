/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossFaceSource

@[expose] public section


/-!
# Exact depth of a shallow chain cell on its selected face

This is the four-turn arithmetic used by the existing notch certificate.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSelectedDepth

open Tile.Construction.Intake.Lane (lanePt)
open Tile.Construction.Native.RetentionNotch (depthOf)
open Tile.Construction.Model.ServiceInstallLayout (rotSide gX gY)

/-- The selected face is exactly 114 plus the lane's local y coordinate deep. -/
theorem selected_depth (n : ℕ) (s : Fin 4) (q : Tile.Geometry.Position 3) :
    depthOf (Tile.Construction.Model.Repr.halfScale n) s (lanePt n s q) = 114 + q 1 := by
  have hH := (Tile.Construction.Chain.RegionOwned.scale_facts n).1
  rw [hH]
  fin_cases s <;>
    simp [depthOf, lanePt, rotSide, gX, gY] <;> omega

end Tile.Construction.Chain.CrossSelectedDepth

#print axioms Tile.Construction.Chain.CrossSelectedDepth.selected_depth
