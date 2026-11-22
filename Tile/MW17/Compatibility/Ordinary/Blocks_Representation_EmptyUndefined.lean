/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Representation
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_Representation_r3.lean.txt:37 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.Representation
section
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}


/-- Optional construction invariant: the empty macroblock represents empty
space.  This is not a consequence of representation validity. -/
def mw17Literal_EmptyUndefined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile) :
    Prop :=
  R.decode Configuration.empty = none

end
end Tile.Blocks.Representation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.Representation.EmptyUndefined
  let fresh ← getConstInfo ``Tile.Blocks.Representation.mw17Literal_EmptyUndefined
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Blocks_Representation_EmptyUndefined
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.Representation.EmptyUndefined.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Blocks.Representation.mw17Literal_EmptyUndefined.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.Representation.EmptyUndefined.{receipt_u0, receipt_u1} =
        @Tile.Blocks.Representation.mw17Literal_EmptyUndefined.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Blocks_Representation_EmptyUndefined

#print axioms MW17.Compatibility.Ordinary.Blocks_Representation_EmptyUndefined.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_Representation_EmptyUndefined.literal_value_eq
