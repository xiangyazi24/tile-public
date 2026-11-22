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
frozen/Definitions/Def_Tile_Blocks_Clean_r3.lean.txt:149 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Physical cells belonging to any macroblock in a finite index set. -/
def mw17Literal_physicalCells {d : ℕ} (scale : ℕ+)
    (macroblocks : Finset (Geometry.Position d)) :
    Finset (Geometry.Position d) :=
  macroblocks.biUnion (cells scale)

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.physicalCells
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_physicalCells
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Blocks.physicalCells
            ``Tile.Blocks.mw17Literal_physicalCells

namespace MW17.Compatibility.Ordinary.Blocks_physicalCells

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.physicalCells) =
      (literal_const_type% @Tile.Blocks.mw17Literal_physicalCells) := rfl

theorem literal_value_eq :
    @Tile.Blocks.physicalCells = @Tile.Blocks.mw17Literal_physicalCells := rfl

end MW17.Compatibility.Ordinary.Blocks_physicalCells

#print axioms MW17.Compatibility.Ordinary.Blocks_physicalCells.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_physicalCells.literal_value_eq
