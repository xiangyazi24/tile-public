/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Index
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Index_r3.lean.txt:320 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- A cell address is its macroblock index together with its finite offset. -/
def mw17Literal_address {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Geometry.Position d × Offset d scale :=
  (blockIndex scale p, offset scale p)

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.address
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_address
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.address
            ``Tile.Blocks.mw17Literal_address

namespace MW17.Compatibility.Ordinary.Blocks_address

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.address) =
      (literal_const_type% @Tile.Blocks.mw17Literal_address) := rfl

theorem literal_value_eq :
    @Tile.Blocks.address = @Tile.Blocks.mw17Literal_address := rfl

end MW17.Compatibility.Ordinary.Blocks_address

#print axioms MW17.Compatibility.Ordinary.Blocks_address.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_address.literal_value_eq
