/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Model.Dynamics
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Model_Dynamics.lean.txt:23 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.Model.Dynamics
section


/-- Zero or more model-specific transitions, necessarily a finite history. -/
def mw17Literal_FiniteProduces {State : Type*} (M : Dynamics State) : State → State → Prop :=
  Relation.ReflTransGen M.step

end
end Tile.Model.Dynamics

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Model.Dynamics.FiniteProduces
  let fresh ← getConstInfo ``Tile.Model.Dynamics.mw17Literal_FiniteProduces
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.Model_Dynamics_FiniteProduces
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.Model.Dynamics.FiniteProduces.{receipt_u0}) =
      (literal_const_type% @Tile.Model.Dynamics.mw17Literal_FiniteProduces.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.Model.Dynamics.FiniteProduces.{receipt_u0} =
        @Tile.Model.Dynamics.mw17Literal_FiniteProduces.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.Model_Dynamics_FiniteProduces

#print axioms MW17.Compatibility.Ordinary.Model_Dynamics_FiniteProduces.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Model_Dynamics_FiniteProduces.literal_value_eq
