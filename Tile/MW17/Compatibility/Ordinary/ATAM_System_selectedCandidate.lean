/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.TerminalExtension
import Batteries.Tactic.OpenPrivate
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_TerminalExtension_r3.lean.txt:73 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]



/-- Least-priority enabled candidate. -/
noncomputable def mw17Literal_selectedCandidate (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : S.Candidate := by
  classical
  exact Classical.choose (Nat.find_spec (exists_enabledCode S state h))

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.selectedCandidate
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_selectedCandidate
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
            ``Tile.ATAM.System.selectedCandidate ``Tile.ATAM.System.mw17Literal_selectedCandidate

namespace MW17.Compatibility.Ordinary.ATAM_System_selectedCandidate
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.selectedCandidate.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_selectedCandidate.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.selectedCandidate.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_selectedCandidate.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_selectedCandidate

#print axioms MW17.Compatibility.Ordinary.ATAM_System_selectedCandidate.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_selectedCandidate.literal_value_eq
