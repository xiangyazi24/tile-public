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
frozen/Definitions/Def_Tile_Blocks_Clean_r3.lean.txt:23 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks
section


/-- Equality or one full-grid face adjacency.  This is the exact combinatorial
content of the visual phrase "the same block or non-diagonal fuzz." -/
def mw17Literal_WithinOneFace {d : ℕ}
    (p q : Geometry.Position d) : Prop :=
  p = q ∨ Geometry.Adjacent p q

end
end Tile.Blocks

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.WithinOneFace
  let fresh ← getConstInfo ``Tile.Blocks.mw17Literal_WithinOneFace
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

namespace MW17.Compatibility.Ordinary.Blocks_WithinOneFace

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.WithinOneFace) =
      (literal_const_type% @Tile.Blocks.mw17Literal_WithinOneFace) := rfl

theorem literal_value_eq :
    @Tile.Blocks.WithinOneFace = @Tile.Blocks.mw17Literal_WithinOneFace := rfl

end MW17.Compatibility.Ordinary.Blocks_WithinOneFace

#print axioms MW17.Compatibility.Ordinary.Blocks_WithinOneFace.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_WithinOneFace.literal_value_eq
