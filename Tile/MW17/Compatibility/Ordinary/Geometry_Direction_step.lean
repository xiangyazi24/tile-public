/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Direction
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126 frozen/Definitions/Def_Tile_Geometry_Direction_r3.lean.txt:80
Only self identifiers are fresh; dependencies still require accepted rows. -/

namespace Tile.Geometry.Direction
section


/-- The integer unit displacement represented by a direction. -/
def mw17Literal_step {d : ℕ} (e : Direction d) : Position d :=
  Pi.single e.axis e.sign.coefficient

end
end Tile.Geometry.Direction

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.Direction.step
  let fresh ← getConstInfo ``Tile.Geometry.Direction.mw17Literal_step
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Geometry_Direction_step

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.Direction.step) =
      (literal_const_type% @Tile.Geometry.Direction.mw17Literal_step) := rfl

theorem literal_value_eq :
    @Tile.Geometry.Direction.step = @Tile.Geometry.Direction.mw17Literal_step := rfl

end MW17.Compatibility.Ordinary.Geometry_Direction_step

#print axioms MW17.Compatibility.Ordinary.Geometry_Direction_step.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_Direction_step.literal_value_eq
