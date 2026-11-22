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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:532 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))


/-- Prefer the next right-stream event whenever it is both causally behind
the available left approximation and already enabled.  Otherwise expose one
more left-stream event. -/
noncomputable def mw17Literal_advance (cursor : Cursor S left right) :
    Successor S left right cursor := by
  classical
  by_cases hbehind : cursor.rightIndex < cursor.leftIndex
  · by_cases henabled : S.CanAttach cursor.state
        (rightEvent S left right cursor).position
        (rightEvent S left right cursor).tile
    · exact advanceRight S left right cursor hbehind henabled
    · exact advanceLeft S left right cursor
  · exact advanceLeft S left right cursor

end
end Tile.ATAM.System.OmegaDovetail

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.advance
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaDovetail.mw17Literal_advance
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
            ``Tile.ATAM.System.OmegaDovetail.advance
            ``Tile.ATAM.System.OmegaDovetail.mw17Literal_advance

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advance
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.advance.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_advance.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaDovetail.advance.{receipt_u0} =
        @Tile.ATAM.System.OmegaDovetail.mw17Literal_advance.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advance

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advance.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaDovetail_advance.literal_value_eq
