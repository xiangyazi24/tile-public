/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Direction
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126 frozen/Definitions/Def_Tile_Geometry_Direction_r3.lean.txt:31
Only self identifiers are fresh; dependencies still require accepted rows. -/

namespace Tile.Geometry.AxisSign
section


/-- The integer coefficient carried by a signed unit direction. -/
def mw17Literal_coefficient : AxisSign → ℤ
  | negative => -1
  | positive => 1

end
end Tile.Geometry.AxisSign

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.AxisSign.coefficient
  let fresh ← getConstInfo ``Tile.Geometry.AxisSign.mw17Literal_coefficient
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

namespace MW17.Compatibility.Ordinary.Geometry_AxisSign_coefficient

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.AxisSign.coefficient) =
      (literal_const_type% @Tile.Geometry.AxisSign.mw17Literal_coefficient) := rfl

theorem literal_value_eq :
    @Tile.Geometry.AxisSign.coefficient = @Tile.Geometry.AxisSign.mw17Literal_coefficient := rfl

end MW17.Compatibility.Ordinary.Geometry_AxisSign_coefficient

#print axioms MW17.Compatibility.Ordinary.Geometry_AxisSign_coefficient.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_AxisSign_coefficient.literal_value_eq
