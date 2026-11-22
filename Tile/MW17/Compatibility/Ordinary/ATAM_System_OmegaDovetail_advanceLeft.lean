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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:436 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))


/-- A left move is always possible and advances only the left cursor. -/
noncomputable def mw17Literal_advanceLeft (cursor : Cursor S left right) :
    Successor S left right cursor := by
  classical
  let event := leftEvent S left right cursor
  have hbaseValue : left.limitRaw S event.position = some event.tile := by
    apply left.stage_le_limitRaw S (cursor.leftIndex + 1)
    exact event.after_value S
  have hfree : Configuration.Vacant cursor.state.1 event.position := by
    change cursor.state.1 event.position = none
    rw [cursor.raw_eq,
      Configuration.baseOverlay_of_base_some _ _ _ hbaseValue]
    exact event.canAttach.2.1
  have henabled : S.CanAttach cursor.state event.position event.tile :=
    event.canAttach.mono S (cursor.left_le_state S left right) hfree
  let nextState := S.attachState cursor.state event.position event.tile henabled
  have hleftRaw : (left.state (cursor.leftIndex + 1)).1 =
      (left.state cursor.leftIndex).1.place event.position event.tile := by
    have hraw := congrArg Subtype.val event.after_eq
    rw [S.attachState_val] at hraw
    exact hraw
  have hrawEq : nextState.1 = Configuration.baseOverlay (left.limitRaw S)
      (left.state (cursor.leftIndex + 1)).1
      (right.state cursor.rightIndex).1 := by
    rw [hleftRaw, Configuration.baseOverlay_place_approx _ _ _ _
      (by simp [hbaseValue]), ← cursor.raw_eq]
    exact S.attachState_val cursor.state event.position event.tile henabled
  let next : Cursor S left right :=
    { state := nextState
      leftIndex := cursor.leftIndex + 1
      rightIndex := cursor.rightIndex
      balanced := cursor.balanced.trans (Nat.le_succ cursor.leftIndex)
      raw_eq := hrawEq }
  refine ⟨next, ?_, Or.inl ⟨rfl, rfl⟩⟩
  exact S.canAttach_oneStep cursor.state event.position event.tile henabled

end
end Tile.ATAM.System.OmegaDovetail

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.advanceLeft
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceLeft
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
            ``Tile.ATAM.System.OmegaDovetail.advanceLeft
            ``Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceLeft

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceLeft
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.advanceLeft.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceLeft.{receipt_u0}) :=
          rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaDovetail.advanceLeft.{receipt_u0} =
        @Tile.ATAM.System.OmegaDovetail.mw17Literal_advanceLeft.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceLeft

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceLeft.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advanceLeft.literal_value_eq
