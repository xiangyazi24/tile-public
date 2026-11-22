/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Frames.Frozen
public import Tile.Construction.Native.RotationEquivariance
public import Tile.Geometry.QuarterTurn

@[expose] public section

/-!
# The turn of a frozen frame

`turnJ`, `turnJ_opp`, `tile_face`, `tile_face_opp`, moved out of
`Tile.Construction.Family.OwnedFrame` (same namespace, same full names).
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Frames.Frozen

/-- The turn of frame `j` (the lane frame's `σ` of the side `s` with `opp s = j`, pointwise
`QuarterTurn.rotateDirection (rhoPow j)`). -/
abbrev turnJ (j : Fin 4) : Equiv.Perm (Direction 3) :=
  FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame
