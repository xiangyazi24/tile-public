/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitFamily
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_CommitFamily_r3.lean.txt:186 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]


/-- An exact accepted seal role occupies this layout's seal cell. -/
def mw17Literal_SealPresent
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile)
    (content : family.ContentOf) (layout : Layout) : Prop :=
  ∃ sealValue, sealValue ∈ (family.layout layout).sealTiles ∧
    content (family.layout layout).sealCell = some sealValue

end
end Tile.Blocks.CommitFamily

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.CommitFamily.SealPresent
  let fresh ← getConstInfo ``Tile.Blocks.CommitFamily.mw17Literal_SealPresent
  unless native.levelParams.length == 3 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 3 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.CommitFamily.SealPresent
            ``Tile.Blocks.CommitFamily.mw17Literal_SealPresent

namespace MW17.Compatibility.Ordinary.Blocks_CommitFamily_SealPresent
universe receipt_u0 receipt_u1 receipt_u2

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.CommitFamily.SealPresent.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_const_type% @Tile.Blocks.CommitFamily.mw17Literal_SealPresent.{receipt_u0,
                              receipt_u1, receipt_u2}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.CommitFamily.SealPresent.{receipt_u0, receipt_u1, receipt_u2} =
        @Tile.Blocks.CommitFamily.mw17Literal_SealPresent.{receipt_u0, receipt_u1, receipt_u2} :=
        rfl

end MW17.Compatibility.Ordinary.Blocks_CommitFamily_SealPresent

#print axioms MW17.Compatibility.Ordinary.Blocks_CommitFamily_SealPresent.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_CommitFamily_SealPresent.literal_value_eq
