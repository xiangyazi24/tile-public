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
frozen/Definitions/Def_Tile_Blocks_CommitFamily_r3.lean.txt:95 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]


/-- Build a commit family whose layouts all read one shared semantic bit strip.
Cross-layout identifier uniqueness then follows from single-valued cells and
injectivity of the bit roles and code words, independently of seal geometry. -/
def mw17Literal_ofSharedBitCells
    (targetCount width : ℕ)
    (targetOf : Fin targetCount → TargetTile)
    (code : Fin targetCount → Fin width → Bool)
    (code_injective : Function.Injective code)
    (bitTile : Bool → SimulatorTile)
    (bitTile_injective : Function.Injective bitTile)
    (bitCell : Fin width → Offset simulatorDim scale)
    (bitCell_injective : Function.Injective bitCell)
    (sealCell : Layout → Offset simulatorDim scale)
    (sealTiles : Layout → Finset SimulatorTile)
    (sealTiles_nonempty : ∀ layout, (sealTiles layout).Nonempty)
    (layouts : List Layout)
    (layout_mem : ∀ layout, layout ∈ layouts) :
    CommitFamily Layout simulatorDim scale SimulatorTile TargetTile where
  targetCount := targetCount
  width := width
  targetOf := targetOf
  code := code
  code_injective := code_injective
  requiredBit := fun _layout id index => some (code id index)
  pairAllowed := fun _layout _id => true
  layout layout :=
    { bitCell := bitCell
      bitCell_injective := bitCell_injective
      bitTile := bitTile
      bitTile_injective := bitTile_injective
      sealCell := sealCell layout
      sealTiles := sealTiles layout
      sealTiles_nonempty := sealTiles_nonempty layout }
  layouts := layouts
  layout_mem := layout_mem
  cross_layout_id_unique := by
    intro content _left _right a b _haSeal _haAllowed haCode
      _hbSeal _hbAllowed hbCode
    apply code_injective
    funext i
    apply bitTile_injective
    exact Option.some.inj ((haCode i (code a i) rfl).symm.trans
      (hbCode i (code b i) rfl))

end
end Tile.Blocks.CommitFamily

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.CommitFamily.ofSharedBitCells
  let fresh ← getConstInfo ``Tile.Blocks.CommitFamily.mw17Literal_ofSharedBitCells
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
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.CommitFamily.ofSharedBitCells
            ``Tile.Blocks.CommitFamily.mw17Literal_ofSharedBitCells

namespace MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedBitCells
universe receipt_u0 receipt_u1 receipt_u2

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.CommitFamily.ofSharedBitCells.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_const_type% @Tile.Blocks.CommitFamily.mw17Literal_ofSharedBitCells.{receipt_u0,
                              receipt_u1, receipt_u2}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.CommitFamily.ofSharedBitCells.{receipt_u0, receipt_u1, receipt_u2} =
        @Tile.Blocks.CommitFamily.mw17Literal_ofSharedBitCells.{receipt_u0, receipt_u1,
            receipt_u2} := rfl

end MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedBitCells

#print axioms MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedBitCells.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedBitCells.literal_value_eq
