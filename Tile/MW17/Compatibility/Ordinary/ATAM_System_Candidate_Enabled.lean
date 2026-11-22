/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.TerminalExtension
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_TerminalExtension_r3.lean.txt:29 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- The candidate passes the local attachment test in this state. -/
def Candidate.mw17Literal_Enabled (S : System d Label) (state : S.State)
    (candidate : S.Candidate) : Prop :=
  S.CanAttach state candidate.1 candidate.2.1

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.Candidate.Enabled
  let fresh ← getConstInfo ``Tile.ATAM.System.Candidate.mw17Literal_Enabled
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.Candidate.Enabled ``Tile.ATAM.System.Candidate.mw17Literal_Enabled

namespace MW17.Compatibility.Ordinary.ATAM_System_Candidate_Enabled
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.Candidate.Enabled.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.Candidate.mw17Literal_Enabled.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.Candidate.Enabled.{receipt_u0} =
        @Tile.ATAM.System.Candidate.mw17Literal_Enabled.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_Candidate_Enabled

#print axioms MW17.Compatibility.Ordinary.ATAM_System_Candidate_Enabled.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_Candidate_Enabled.literal_value_eq
