/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Transitivity
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:420 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))


/-- The next supplied right-stream event. -/
noncomputable def mw17Literal_rightEvent (cursor : Cursor S left right) :
    OneStepEvent S (right.state cursor.rightIndex)
      (right.state (cursor.rightIndex + 1)) :=
  (right.step cursor.rightIndex).event S

end
end Tile.ATAM.System.OmegaDovetail

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.rightEvent
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.mw17Literal_rightEvent
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.OmegaDovetail.rightEvent
            ``Tile.ATAM.System.OmegaDovetail.mw17Literal_rightEvent

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_rightEvent
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.rightEvent.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_rightEvent.{receipt_u0}) :=
          rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaDovetail.rightEvent.{receipt_u0} =
        @Tile.ATAM.System.OmegaDovetail.mw17Literal_rightEvent.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_rightEvent

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_rightEvent.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_rightEvent.literal_value_eq
