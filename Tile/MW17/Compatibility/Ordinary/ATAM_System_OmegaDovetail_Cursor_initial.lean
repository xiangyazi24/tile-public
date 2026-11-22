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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:359 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.OmegaDovetail.Cursor
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))


/-- The initial overlay is exactly the original starting state. -/
def mw17Literal_initial : Cursor S left right where
  state := first
  leftIndex := 0
  rightIndex := 0
  balanced := Nat.le_refl 0
  raw_eq := by
    have hleft : Configuration.IsSubconfiguration first.1 (left.limitRaw S) := by
      have hstage := left.stage_le_limitRaw S 0
      rw [left.start] at hstage
      exact hstage
    have hoverlay : Configuration.baseOverlay (left.limitRaw S) first.1
        (left.limitRaw S) = first.1 :=
      Configuration.baseOverlay_self_right hleft
    have hrightStart : (right.state 0).1 = left.limitRaw S := by
      have h := congrArg Subtype.val right.start
      exact h
    rw [left.start, hrightStart, hoverlay]

end
end Tile.ATAM.System.OmegaDovetail.Cursor

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.Cursor.initial
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.Cursor.mw17Literal_initial
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.OmegaDovetail.Cursor.initial
            ``Tile.ATAM.System.OmegaDovetail.Cursor.mw17Literal_initial

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_Cursor_initial
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.initial.{receipt_u0}) =
      (literal_const_type%
          @Tile.ATAM.System.OmegaDovetail.Cursor.mw17Literal_initial.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaDovetail.Cursor.initial.{receipt_u0} =
        @Tile.ATAM.System.OmegaDovetail.Cursor.mw17Literal_initial.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_Cursor_initial

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_Cursor_initial.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_Cursor_initial.literal_value_eq
