/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.System
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_System_r3.lean.txt:75 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Zero or more standard aTAM one-tile steps in a finite history.  The full
paper-facing production relation, which also admits omega results, is defined
in `Tile.ATAM.Sequence` once the pointwise limit has been constructed. -/
def mw17Literal_FiniteProduces (S : System d Label) : S.State → S.State → Prop :=
  S.dynamics.FiniteProduces

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.FiniteProduces
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_FiniteProduces
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_System_FiniteProduces
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.FiniteProduces.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_FiniteProduces.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.FiniteProduces.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_FiniteProduces.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_FiniteProduces

#print axioms MW17.Compatibility.Ordinary.ATAM_System_FiniteProduces.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_FiniteProduces.literal_value_eq
