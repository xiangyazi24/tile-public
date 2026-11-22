/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.LocalConsistency
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_LocalConsistency_r3.lean.txt:94 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- The natural temperature-parametric form of the class cited by Meunier et
al.; the cited construction specializes it to temperature two. -/
def mw17Literal_LocallyConsistent (S : System d Label) : Prop :=
  S.ExactThresholdGrowth ∧ S.ProduciblyMismatchFree

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.LocallyConsistent
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_LocallyConsistent
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.LocallyConsistent ``Tile.ATAM.System.mw17Literal_LocallyConsistent

namespace MW17.Compatibility.Ordinary.ATAM_System_LocallyConsistent
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.LocallyConsistent.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_LocallyConsistent.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.LocallyConsistent.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_LocallyConsistent.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_LocallyConsistent

#print axioms MW17.Compatibility.Ordinary.ATAM_System_LocallyConsistent.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_LocallyConsistent.literal_value_eq
