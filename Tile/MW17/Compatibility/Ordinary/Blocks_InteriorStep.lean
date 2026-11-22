/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Index
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Index_r3.lean.txt:641 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- A unit step that stays inside its own macroblock: the shifted remainder is
still a legal remainder.  For a positive step this says the cell is not the
last one of its block on that axis; for a negative step, not the first. -/
def mw17Literal_InteriorStep {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop :=
  0 ≤ offsetInt scale p e.axis + e.sign.coefficient ∧
    offsetInt scale p e.axis + e.sign.coefficient < scaleInt scale

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.InteriorStep
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_InteriorStep
  unless native.levelParams.length == 0 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 0 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Blocks_InteriorStep

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.InteriorStep) =
      (literal_const_type% @Tile.Blocks.mw17Literal_InteriorStep) := rfl

theorem literal_value_eq :
    @Tile.Blocks.InteriorStep = @Tile.Blocks.mw17Literal_InteriorStep := rfl

end MW17.Compatibility.Ordinary.Blocks_InteriorStep

#print axioms MW17.Compatibility.Ordinary.Blocks_InteriorStep.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_InteriorStep.literal_value_eq
