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
frozen/Definitions/Def_Tile_Blocks_Index_r3.lean.txt:427 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Euclidean block addressing is an exact equivalence, not a visual
partition convention. -/
def mw17Literal_addressEquiv {d : ℕ} (scale : ℕ+) :
    Geometry.Position d ≃ Geometry.Position d × Offset d scale where
  toFun := address scale
  invFun qr := cellOf scale qr.1 qr.2
  left_inv := cellOf_address scale
  right_inv qr := by cases qr; simp

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.addressEquiv
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_addressEquiv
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.addressEquiv
            ``Tile.Blocks.mw17Literal_addressEquiv

namespace MW17.Compatibility.Ordinary.Blocks_addressEquiv

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.addressEquiv) =
      (literal_const_type% @Tile.Blocks.mw17Literal_addressEquiv) := rfl

theorem literal_value_eq :
    @Tile.Blocks.addressEquiv = @Tile.Blocks.mw17Literal_addressEquiv := rfl

end MW17.Compatibility.Ordinary.Blocks_addressEquiv

#print axioms MW17.Compatibility.Ordinary.Blocks_addressEquiv.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_addressEquiv.literal_value_eq
