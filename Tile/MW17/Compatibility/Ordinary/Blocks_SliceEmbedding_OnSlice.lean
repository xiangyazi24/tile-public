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
frozen/Definitions/Def_Tile_Blocks_Embedding.lean.txt:43 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}


/-- A simulator macroblock lies on the distinguished target slice exactly
when embedding its projection recovers it. -/
def mw17Literal_OnSlice (e : SliceEmbedding targetDim simulatorDim)
    (p : Geometry.Position simulatorDim) : Prop :=
  e.embed (e.project p) = p

end
end Tile.Blocks.SliceEmbedding

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.SliceEmbedding.OnSlice
  let fresh ← getConstInfo ``Tile.Blocks.SliceEmbedding.mw17Literal_OnSlice
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.SliceEmbedding.OnSlice ``Tile.Blocks.SliceEmbedding.mw17Literal_OnSlice

namespace MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_OnSlice

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.OnSlice) =
      (literal_const_type% @Tile.Blocks.SliceEmbedding.mw17Literal_OnSlice) := rfl

theorem literal_value_eq :
    @Tile.Blocks.SliceEmbedding.OnSlice = @Tile.Blocks.SliceEmbedding.mw17Literal_OnSlice := rfl

end MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_OnSlice

#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_OnSlice.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_OnSlice.literal_value_eq
