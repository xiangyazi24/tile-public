/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Clean
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Clean_r3.lean.txt:129 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Finite union of face neighborhoods around a finite target support. -/
def mw17Literal_nearBlocks {simulatorDim targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (targetCells : Finset (Geometry.Position targetDim)) :
    Finset (Geometry.Position simulatorDim) :=
  targetCells.biUnion fun q => faceNeighborhood (slice.embed q)

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.nearBlocks
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_nearBlocks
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.nearBlocks
            ``Tile.Blocks.mw17Literal_nearBlocks

namespace MW17.Compatibility.Ordinary.Blocks_nearBlocks

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.nearBlocks) =
      (literal_const_type% @Tile.Blocks.mw17Literal_nearBlocks) := rfl

theorem literal_value_eq :
    @Tile.Blocks.nearBlocks = @Tile.Blocks.mw17Literal_nearBlocks := rfl

end MW17.Compatibility.Ordinary.Blocks_nearBlocks

#print axioms MW17.Compatibility.Ordinary.Blocks_nearBlocks.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_nearBlocks.literal_value_eq
