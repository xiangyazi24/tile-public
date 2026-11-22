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
frozen/Definitions/Def_Tile_Blocks_Embedding.lean.txt:83 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}


/-- Target coordinates are equivalent to simulator coordinates on the
distinguished slice. -/
def mw17Literal_sliceEquiv (e : SliceEmbedding targetDim simulatorDim) :
    Geometry.Position targetDim ≃
      {p : Geometry.Position simulatorDim // e.OnSlice p} where
  toFun p := ⟨e.embed p, e.onSlice_embed p⟩
  invFun p := e.project p.1
  left_inv p := e.project_embed p
  right_inv p := by
    apply Subtype.ext
    exact p.2

end
end Tile.Blocks.SliceEmbedding

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.SliceEmbedding.sliceEquiv
  let fresh ← getConstInfo ``Tile.Blocks.SliceEmbedding.mw17Literal_sliceEquiv
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.SliceEmbedding.sliceEquiv
            ``Tile.Blocks.SliceEmbedding.mw17Literal_sliceEquiv

namespace MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sliceEquiv

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.sliceEquiv) =
      (literal_const_type% @Tile.Blocks.SliceEmbedding.mw17Literal_sliceEquiv) := rfl

theorem literal_value_eq :
    @Tile.Blocks.SliceEmbedding.sliceEquiv = @Tile.Blocks.SliceEmbedding.mw17Literal_sliceEquiv :=
        rfl

end MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sliceEquiv

#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sliceEquiv.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_sliceEquiv.literal_value_eq
