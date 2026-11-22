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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:554 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))


/-- Iteration of the productive scheduler. -/
noncomputable def mw17Literal_cursor : ℕ → Cursor S left right
  | 0 => Cursor.initial S left right
  | n + 1 => (advance S left right (mw17Literal_cursor n)).next

end
end Tile.ATAM.System.OmegaDovetail

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.cursor
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.mw17Literal_cursor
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
            ``Tile.ATAM.System.OmegaDovetail.cursor
            ``Tile.ATAM.System.OmegaDovetail.mw17Literal_cursor

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_cursor
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.cursor.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_cursor.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaDovetail.cursor.{receipt_u0} =
        @Tile.ATAM.System.OmegaDovetail.mw17Literal_cursor.{receipt_u0} := by
  funext d Label inst S first left right n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Tile.ATAM.System.OmegaDovetail.advance S left right
        (Tile.ATAM.System.OmegaDovetail.cursor S left right n)).next =
      (Tile.ATAM.System.OmegaDovetail.advance S left right
        (Tile.ATAM.System.OmegaDovetail.mw17Literal_cursor S left right n)).next
    rw [ih]

theorem literal_graph_iff {d : ℕ} {Label : Type receipt_u0} [DecidableEq Label]
    (S : Tile.ATAM.System d Label) {first : S.State}
    (left : S.OmegaSequence first) (right : S.OmegaSequence (left.limitState S))
    (n : ℕ) (target : Tile.ATAM.System.OmegaDovetail.Cursor S left right) :
    Tile.ATAM.System.OmegaDovetail.cursor S left right n = target ↔
      Tile.ATAM.System.OmegaDovetail.mw17Literal_cursor S left right n = target := by
  rw [literal_value_eq]

end MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_cursor

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_cursor.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_cursor.literal_value_eq

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_cursor.literal_graph_iff
