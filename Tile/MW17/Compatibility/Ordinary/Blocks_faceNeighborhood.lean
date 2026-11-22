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
frozen/Definitions/Def_Tile_Blocks_Clean_r3.lean.txt:104 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- The finite same-or-face-neighbor macroblock neighborhood of one center. -/
def mw17Literal_faceNeighborhood {d : ℕ} (q : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  insert q (Finset.univ.image fun direction : Geometry.Direction d =>
    Geometry.Position.translate direction.step q)

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.faceNeighborhood
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_faceNeighborhood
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.faceNeighborhood
            ``Tile.Blocks.mw17Literal_faceNeighborhood

namespace MW17.Compatibility.Ordinary.Blocks_faceNeighborhood

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.faceNeighborhood) =
      (literal_const_type% @Tile.Blocks.mw17Literal_faceNeighborhood) := rfl

theorem literal_value_eq :
    @Tile.Blocks.faceNeighborhood = @Tile.Blocks.mw17Literal_faceNeighborhood := rfl

end MW17.Compatibility.Ordinary.Blocks_faceNeighborhood

#print axioms MW17.Compatibility.Ordinary.Blocks_faceNeighborhood.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_faceNeighborhood.literal_value_eq
