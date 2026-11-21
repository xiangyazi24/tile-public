/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Direction
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126 frozen/Definitions/Def_Tile_Geometry_Direction_r3.lean.txt:36
Only self identifiers are fresh; dependencies still require accepted rows. -/

namespace Tile.Geometry.AxisSign
section


/-- Reverse a signed direction. -/
def mw17Literal_opposite : AxisSign → AxisSign
  | negative => positive
  | positive => negative

end
end Tile.Geometry.AxisSign

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.AxisSign.opposite
  let fresh ← getConstInfo ``Tile.Geometry.AxisSign.mw17Literal_opposite
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Geometry_AxisSign_opposite

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.AxisSign.opposite) =
      (literal_const_type% @Tile.Geometry.AxisSign.mw17Literal_opposite) := rfl

theorem literal_value_eq :
    @Tile.Geometry.AxisSign.opposite = @Tile.Geometry.AxisSign.mw17Literal_opposite := rfl

end MW17.Compatibility.Ordinary.Geometry_AxisSign_opposite

#print axioms MW17.Compatibility.Ordinary.Geometry_AxisSign_opposite.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_AxisSign_opposite.literal_value_eq
