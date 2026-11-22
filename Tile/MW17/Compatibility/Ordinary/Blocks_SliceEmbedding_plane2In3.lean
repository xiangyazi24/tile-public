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
frozen/Definitions/Def_Tile_Blocks_Embedding.lean.txt:138 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.SliceEmbedding
section
variable {targetDim simulatorDim : ℕ}


/-- Canonical embedding of a two-dimensional target macrogrid into the
`z = 0` plane of a three-dimensional simulator macrogrid. -/
def mw17Literal_plane2In3 : SliceEmbedding 2 3 where
  embed :=
    { toFun := fun p => ![p 0, p 1, 0]
      map_zero' := by
        ext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> rfl }
  project :=
    { toFun := fun p => ![p 0, p 1]
      map_zero' := by
        ext i
        fin_cases i <;> rfl
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> rfl }
  project_embed p := by
    ext i
    fin_cases i <;> rfl

end
end Tile.Blocks.SliceEmbedding

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.SliceEmbedding.plane2In3
  let fresh ← getConstInfo ``Tile.Blocks.SliceEmbedding.mw17Literal_plane2In3
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == [] &&
      binders fresh.type == [] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.SliceEmbedding.plane2In3
            ``Tile.Blocks.SliceEmbedding.mw17Literal_plane2In3

namespace MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_plane2In3

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.plane2In3) =
      (literal_const_type% @Tile.Blocks.SliceEmbedding.mw17Literal_plane2In3) := rfl

theorem literal_value_eq :
    @Tile.Blocks.SliceEmbedding.plane2In3 = @Tile.Blocks.SliceEmbedding.mw17Literal_plane2In3 := rfl

end MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_plane2In3

#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_plane2In3.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_SliceEmbedding_plane2In3.literal_value_eq
