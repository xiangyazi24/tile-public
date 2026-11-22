/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Face
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Geometry_Face_r3.lean.txt:26 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Geometry.Face
section


/-- The oriented face of `p` in direction `e`. -/
def mw17Literal_based {d : ℕ} (p : Position d) (e : Direction d) : Face d := ⟨p, e⟩

end
end Tile.Geometry.Face

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Geometry.Face.based
  let fresh ← getConstInfo ``Tile.Geometry.Face.mw17Literal_based
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Geometry.Face.based
            ``Tile.Geometry.Face.mw17Literal_based

namespace MW17.Compatibility.Ordinary.Geometry_Face_based

theorem literal_type_eq :
    (literal_const_type% @Tile.Geometry.Face.based) =
      (literal_const_type% @Tile.Geometry.Face.mw17Literal_based) := rfl

theorem literal_value_eq :
    @Tile.Geometry.Face.based = @Tile.Geometry.Face.mw17Literal_based := rfl

end MW17.Compatibility.Ordinary.Geometry_Face_based

#print axioms MW17.Compatibility.Ordinary.Geometry_Face_based.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Geometry_Face_based.literal_value_eq
