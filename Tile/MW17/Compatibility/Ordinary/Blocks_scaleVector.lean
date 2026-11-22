/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Index
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Index_r3.lean.txt:435 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Physical displacement corresponding to a macroblock displacement. -/
def mw17Literal_scaleVector {d : ℕ} (scale : ℕ+)
    (k : Geometry.Position d) : Geometry.Position d := fun i =>
  scaleInt scale * k i

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.scaleVector
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_scaleVector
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

namespace MW17.Compatibility.Ordinary.Blocks_scaleVector

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.scaleVector) =
      (literal_const_type% @Tile.Blocks.mw17Literal_scaleVector) := rfl

theorem literal_value_eq :
    @Tile.Blocks.scaleVector = @Tile.Blocks.mw17Literal_scaleVector := rfl

end MW17.Compatibility.Ordinary.Blocks_scaleVector

#print axioms MW17.Compatibility.Ordinary.Blocks_scaleVector.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_scaleVector.literal_value_eq
