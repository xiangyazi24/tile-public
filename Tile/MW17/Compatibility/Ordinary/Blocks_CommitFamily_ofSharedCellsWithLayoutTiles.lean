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
frozen/Definitions/Def_Tile_Blocks_CommitFamily_r3.lean.txt:142 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]


/-- Build a family whose layouts share the same physical cells but may use
layout-specific Boolean tile alphabets.  `bitTile_coherent` is the exact
all-content coupling condition: whenever two layouts demand the same physical
tile at a shared cell, that tile must encode the same Boolean value.  Disjoint
root/runtime alphabets satisfy it because cross-alphabet equality is
impossible; layouts within one alphabet satisfy it by injectivity. -/
def mw17Literal_ofSharedCellsWithLayoutTiles
    (targetCount width : ℕ)
    (targetOf : Fin targetCount → TargetTile)
    (code : Fin targetCount → Fin width → Bool)
    (code_injective : Function.Injective code)
    (bitTile : Layout → Bool → SimulatorTile)
    (bitTile_injective : ∀ layout, Function.Injective (bitTile layout))
    (bitTile_coherent : ∀ left right first second,
      bitTile left first = bitTile right second → first = second)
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
      bitTile := bitTile layout
      bitTile_injective := bitTile_injective layout
      sealCell := sealCell layout
      sealTiles := sealTiles layout
      sealTiles_nonempty := sealTiles_nonempty layout }
  layouts := layouts
  layout_mem := layout_mem
  cross_layout_id_unique := by
    intro content left right a b _haSeal _haAllowed haCode
      _hbSeal _hbAllowed hbCode
    apply code_injective
    funext i
    apply bitTile_coherent left right
    exact Option.some.inj ((haCode i (code a i) rfl).symm.trans
      (hbCode i (code b i) rfl))

end
end Tile.Blocks.CommitFamily

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.CommitFamily.ofSharedCellsWithLayoutTiles
  let fresh ← getConstInfo ``Tile.Blocks.CommitFamily.mw17Literal_ofSharedCellsWithLayoutTiles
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
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.CommitFamily.ofSharedCellsWithLayoutTiles
            ``Tile.Blocks.CommitFamily.mw17Literal_ofSharedCellsWithLayoutTiles

namespace MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedCellsWithLayoutTiles
universe receipt_u0 receipt_u1 receipt_u2

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.CommitFamily.ofSharedCellsWithLayoutTiles.{receipt_u0,
                            receipt_u1, receipt_u2}) =
      (literal_const_type%
          @Tile.Blocks.CommitFamily.mw17Literal_ofSharedCellsWithLayoutTiles.{receipt_u0,
              receipt_u1, receipt_u2}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.CommitFamily.ofSharedCellsWithLayoutTiles.{receipt_u0, receipt_u1, receipt_u2} =
        @Tile.Blocks.CommitFamily.mw17Literal_ofSharedCellsWithLayoutTiles.{receipt_u0, receipt_u1,
            receipt_u2} := rfl

end MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedCellsWithLayoutTiles

#print axioms
    MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedCellsWithLayoutTiles.literal_type_eq
#print axioms
    MW17.Compatibility.Ordinary.Blocks_CommitFamily_ofSharedCellsWithLayoutTiles.literal_value_eq
