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
frozen/Definitions/Def_Tile_Blocks_Index_r3.lean.txt:315 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Physical cell selected by a block index and finite offset. -/
def mw17Literal_cellOf {d : ℕ} (scale : ℕ+) (q : Geometry.Position d)
    (r : Offset d scale) : Geometry.Position d := fun i =>
  scaleInt scale * q i + ((r i : ℕ) : ℤ)

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.cellOf
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_cellOf
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Blocks_cellOf

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.cellOf) =
      (literal_const_type% @Tile.Blocks.mw17Literal_cellOf) := rfl

theorem literal_value_eq :
    @Tile.Blocks.cellOf = @Tile.Blocks.mw17Literal_cellOf := rfl

end MW17.Compatibility.Ordinary.Blocks_cellOf

#print axioms MW17.Compatibility.Ordinary.Blocks_cellOf.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_cellOf.literal_value_eq
