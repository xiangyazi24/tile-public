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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:473 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))


/-- A ready right event outside the intermediate base advances only the right
cursor. -/
noncomputable def mw17Literal_advanceRight (cursor : Cursor S left right)
    (hbehind : cursor.rightIndex < cursor.leftIndex)
    (henabled : S.CanAttach cursor.state
      (rightEvent S left right cursor).position
      (rightEvent S left right cursor).tile) :
    Successor S left right cursor := by
  classical
  let event := rightEvent S left right cursor
  have hbaseFree : left.limitRaw S event.position = none := by
    cases hbase : left.limitRaw S event.position with
    | none => rfl
    | some value =>
        have hrightValue : (right.state cursor.rightIndex).1 event.position =
            some value :=
          right.initial_le_state S cursor.rightIndex event.position value hbase
        rw [event.canAttach.2.1] at hrightValue
        contradiction
  let nextState := S.attachState cursor.state event.position event.tile henabled
  have hrightRaw : (right.state (cursor.rightIndex + 1)).1 =
      (right.state cursor.rightIndex).1.place event.position event.tile := by
    have hraw := congrArg Subtype.val event.after_eq
    rw [S.attachState_val] at hraw
    exact hraw
  have hrawEq : nextState.1 = Configuration.baseOverlay (left.limitRaw S)
      (left.state cursor.leftIndex).1
      (right.state (cursor.rightIndex + 1)).1 := by
    rw [hrightRaw, Configuration.baseOverlay_place_later _ _ _ _ hbaseFree,
      ← cursor.raw_eq]
    exact S.attachState_val cursor.state event.position event.tile henabled
  let next : Cursor S left right :=
    { state := nextState
      leftIndex := cursor.leftIndex
      rightIndex := cursor.rightIndex + 1
      balanced := Nat.succ_le_iff.mpr hbehind
      raw_eq := hrawEq }
  refine ⟨next, ?_, Or.inr ⟨rfl, rfl, hbehind⟩⟩
  exact S.canAttach_oneStep cursor.state event.position event.tile henabled

end
end Tile.ATAM.System.OmegaDovetail

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.advanceRight
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceRight
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.OmegaDovetail.advanceRight
            ``Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceRight

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceRight
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.advanceRight.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceRight.{receipt_u0}) :=
          rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaDovetail.advanceRight.{receipt_u0} =
        @Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceRight.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceRight

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceRight.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceRight.literal_value_eq
