/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Content
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Content_r3.lean.txt:22 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Extract one aligned finite macroblock from a physical configuration. -/
def mw17Literal_extract {d : ℕ} {payload : Type*} (scale : ℕ+)
    (c : Configuration (Geometry.Position d) payload)
    (q : Geometry.Position d) : Content d scale payload := fun r =>
  c (cellOf scale q r)

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.extract
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_extract
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Blocks_extract
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.extract.{receipt_u0}) =
      (literal_const_type% @Tile.Blocks.mw17Literal_extract.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.extract.{receipt_u0} = @Tile.Blocks.mw17Literal_extract.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Blocks_extract

#print axioms MW17.Compatibility.Ordinary.Blocks_extract.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_extract.literal_value_eq
