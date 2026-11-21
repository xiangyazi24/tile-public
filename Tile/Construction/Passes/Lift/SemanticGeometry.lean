/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.StationGeometry
public import Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderTemplates

@[expose] public section


/-! The seven numeric station geometries `Q6serGen.qgeom` are the source station cells
(`Tile.Construction.Passes.Lift.StationGeometry`): `qgeom` is built from `positions`, so each of the seven read/write/tail/trigger
cases is an equation between definitions, with no list evaluated. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.SemanticGeometry
open Tile.Geometry

/-- Source ordinary station geometry, for all read/write pairs. -/
theorem ordinary_geometry (b w : Bool) :
    positions b w false false = Tile.Construction.Prefix.Q6serGen.qgeom
      (if b then if w then 1 else 2 else if w then 3 else 0) := by
  cases b <;> cases w <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- Copying tail station geometry includes the double store and marker. -/
theorem tail_geometry (b : Bool) :
    positions b b true false = Tile.Construction.Prefix.Q6serGen.qgeom (if b then 6 else 5) := by
  cases b <;> first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

/-- The single trigger geometry inserts the source BACKWRITE polyline. -/
theorem trigger_geometry :
    positions false false false true = Tile.Construction.Prefix.Q6serGen.qgeom 4 := by
  first | exact positions_eq _ _ _ _ | (rw [positions_eq]; rfl)

#print axioms station_positions
#print axioms ordinary_geometry
#print axioms tail_geometry
#print axioms trigger_geometry
end Tile.Construction.Passes.Lift.SemanticGeometry
