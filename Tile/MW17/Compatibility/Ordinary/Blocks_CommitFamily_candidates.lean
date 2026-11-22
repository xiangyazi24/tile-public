/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitFamily
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Blocks_CommitFamily_r3.lean.txt:314 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Blocks.CommitFamily
section
set_option autoImplicit false
variable {Layout : Type*} [Fintype Layout] [DecidableEq Layout]
  {simulatorDim : ℕ} {scale : ℕ+}
  {SimulatorTile TargetTile : Type*} [DecidableEq SimulatorTile]


/-! ## Executable finite search -/

/-- Every possible physical-layout/semantic-id pair, in the family's
executable layout order. -/
def mw17Literal_candidates
    (family : CommitFamily Layout simulatorDim scale SimulatorTile TargetTile) :
    List (Layout × Fin family.targetCount) :=
  family.layouts.flatMap fun layout =>
    List.ofFn fun id : Fin family.targetCount => (layout, id)

end
end Tile.Blocks.CommitFamily

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Blocks.CommitFamily.candidates
  let fresh ← getConstInfo ``Tile.Blocks.CommitFamily.mw17Literal_candidates
  unless native.levelParams.length == 3 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 3 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Blocks.CommitFamily.candidates ``Tile.Blocks.CommitFamily.mw17Literal_candidates

namespace MW17.Compatibility.Ordinary.Blocks_CommitFamily_candidates
universe receipt_u0 receipt_u1 receipt_u2

theorem literal_type_eq :
    (literal_const_type% @Tile.Blocks.CommitFamily.candidates.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_const_type% @Tile.Blocks.CommitFamily.mw17Literal_candidates.{receipt_u0, receipt_u1,
                              receipt_u2}) := rfl

theorem literal_value_eq :
    @Tile.Blocks.CommitFamily.candidates.{receipt_u0, receipt_u1, receipt_u2} =
        @Tile.Blocks.CommitFamily.mw17Literal_candidates.{receipt_u0, receipt_u1, receipt_u2} := rfl

end MW17.Compatibility.Ordinary.Blocks_CommitFamily_candidates

#print axioms MW17.Compatibility.Ordinary.Blocks_CommitFamily_candidates.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Blocks_CommitFamily_candidates.literal_value_eq
