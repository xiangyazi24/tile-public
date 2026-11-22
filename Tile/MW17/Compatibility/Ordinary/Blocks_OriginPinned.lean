/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Clean
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Clean_r3.lean.txt:500 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- The exceptional clean case printed on page 11: all occupied macroblocks,
if any, lie in the literal origin block. -/
def mw17Literal_OriginPinned {simulatorDim : ℕ}
    {simulatorTile : Type*}
    (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  ∀ p, OccupiedBlock scale simulator p → p = Geometry.Position.origin

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.OriginPinned
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_OriginPinned
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Blocks_OriginPinned
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.OriginPinned.{receipt_u0}) =
      (literal_const_type% @Tile.Blocks.mw17Literal_OriginPinned.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.OriginPinned.{receipt_u0} = @Tile.Blocks.mw17Literal_OriginPinned.{receipt_u0} :=
        rfl

end MW17.Compatibility.Ordinary.Blocks_OriginPinned

#print axioms MW17.Compatibility.Ordinary.Blocks_OriginPinned.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_OriginPinned.literal_value_eq
