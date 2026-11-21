/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Face
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126 frozen/Definitions/Def_Tile_Geometry_Face_r3.lean.txt:29
Only self identifiers are fresh; dependencies still require accepted rows. -/

namespace Tile.Geometry.Face
section


/-- The cell across an oriented face. -/
def mw17Literal_neighbor {d : ℕ} (f : Face d) : Position d :=
  Position.translate f.direction.step f.cell

end
end Tile.Geometry.Face

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.Face.neighbor
  let fresh ← getConstInfo ``Tile.Geometry.Face.mw17Literal_neighbor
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

namespace MW17.Compatibility.Ordinary.Geometry_Face_neighbor

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.Face.neighbor) =
      (literal_const_type% @Tile.Geometry.Face.mw17Literal_neighbor) := rfl

theorem literal_value_eq :
    @Tile.Geometry.Face.neighbor = @Tile.Geometry.Face.mw17Literal_neighbor := rfl

end MW17.Compatibility.Ordinary.Geometry_Face_neighbor

#print axioms MW17.Compatibility.Ordinary.Geometry_Face_neighbor.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_Face_neighbor.literal_value_eq
