/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Position
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126 frozen/Definitions/Def_Tile_Geometry_Position.lean.txt:27
Only self identifiers are fresh; dependencies still require accepted rows. -/

namespace Tile.Geometry
section


/-- The lattice origin. -/
def Position.mw17Literal_origin {d : ℕ} : Position d := 0

end
end Tile.Geometry

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.Position.origin
  let fresh ← getConstInfo ``Tile.Geometry.Position.mw17Literal_origin
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Geometry_Position_origin

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.Position.origin) =
      (literal_const_type% @Tile.Geometry.Position.mw17Literal_origin) := rfl

theorem literal_value_eq :
    @Tile.Geometry.Position.origin = @Tile.Geometry.Position.mw17Literal_origin := rfl

end MW17.Compatibility.Ordinary.Geometry_Position_origin

#print axioms MW17.Compatibility.Ordinary.Geometry_Position_origin.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_Position_origin.literal_value_eq
