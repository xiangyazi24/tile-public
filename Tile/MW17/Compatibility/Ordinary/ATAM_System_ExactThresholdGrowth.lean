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
frozen/Definitions/Def_Tile_ATAM_LocalConsistency_r3.lean.txt:82 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Every enabled attachment from a producible state has no excess initial
binding strength. -/
def mw17Literal_ExactThresholdGrowth (S : System d Label) : Prop :=
  ∀ state, S.Producible state → ∀ p tile,
    S.CanAttach state p tile →
      attachmentStrength S.glue.interactionLaw state.1 p tile = S.temperature

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.ExactThresholdGrowth
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_ExactThresholdGrowth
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
            ``Tile.ATAM.System.ExactThresholdGrowth
            ``Tile.ATAM.System.mw17Literal_ExactThresholdGrowth

namespace MW17.Compatibility.Ordinary.ATAM_System_ExactThresholdGrowth
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.ExactThresholdGrowth.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_ExactThresholdGrowth.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.ExactThresholdGrowth.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_ExactThresholdGrowth.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_ExactThresholdGrowth

#print axioms MW17.Compatibility.Ordinary.ATAM_System_ExactThresholdGrowth.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_ExactThresholdGrowth.literal_value_eq
