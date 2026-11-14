/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralDriverRoute

@[expose] public section


/-! The FAN station reset head is the first release-tail tile itself. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReleaseHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.U4.FanStructuralTranslate

def tailIndex0 (x : Int) : Fin (tailPoints x).length :=
  ⟨0, by rw [tailPoints_length]; decide⟩

/-- The tile at the beginning of every translated release tail is exactly
the station driver's reset handoff tile. -/
theorem tail0_tile_eq_resetHead (p : Parity) (x : Int) :
    serialTile (tailPoints x) (x,1,0) (.resetStart p .live)
      (fun k => .route p (.tailEdge k))
      (some (xm, .route p .tailFork)) (tailIndex0 x) = resetHeadTile p := by
  have h := tailTile_eq p x (tailIndex0 x)
  simpa only [tailIndex0, resetHeadTile, roleTile] using h

/-- At the source's last station column, the tail begins with the same tile
that the station pass declares as its final reset handoff. -/
theorem resetHead_tailFirst (p : Parity) :
    (tailPiece p 31).head? = some (pos 31 2 0, resetHeadTile p) := by
  cases p <;> decide

#print axioms resetHead_tailFirst
#print axioms tail0_tile_eq_resetHead

end Tile.Section4.U4.FanStructuralReleaseHandoff
