/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Configuration
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Assembly_Configuration.lean.txt:48 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Configuration
section


/-- The compatible join uses the left value when it exists. Compatibility
proves that this choice cannot discard a distinct right value. -/
def mw17Literal_join {ι α : Type*} (a b : Configuration ι α) (_h : Compatible a b) :
    Configuration ι α := fun p =>
  match a p with
  | some x => some x
  | none => b p

end
end Tile.Configuration

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Configuration.join
  let fresh ← getConstInfo ``Tile.Configuration.mw17Literal_join
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Configuration_join
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Configuration.join.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Configuration.mw17Literal_join.{receipt_u0, receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Configuration.join.{receipt_u0, receipt_u1} =
        @Tile.Configuration.mw17Literal_join.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Configuration_join

#print axioms MW17.Compatibility.Ordinary.Configuration_join.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Configuration_join.literal_value_eq
