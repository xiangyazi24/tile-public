/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Embedding
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Embedding.lean.txt:119 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}


/-- Equal-dimensional simulation uses no coordinate repair. -/
def mw17Literal_sameDimension (d : ℕ) : SliceEmbedding d d where
  embed := AddMonoidHom.id _
  project := AddMonoidHom.id _
  project_embed _ := rfl

end
end Tile.Blocks.SliceEmbedding

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.SliceEmbedding.sameDimension
  let fresh ← getConstInfo ``Tile.Blocks.SliceEmbedding.mw17Literal_sameDimension
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.SliceEmbedding.sameDimension
            ``Tile.Blocks.SliceEmbedding.mw17Literal_sameDimension

namespace MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sameDimension

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.sameDimension) =
      (literal_const_type% @Tile.Blocks.SliceEmbedding.mw17Literal_sameDimension) := rfl

theorem literal_value_eq :
    @Tile.Blocks.SliceEmbedding.sameDimension =
        @Tile.Blocks.SliceEmbedding.mw17Literal_sameDimension := rfl

end MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sameDimension

#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sameDimension.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sameDimension.literal_value_eq
