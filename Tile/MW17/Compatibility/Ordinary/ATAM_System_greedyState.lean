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
frozen/Definitions/Def_Tile_ATAM_TerminalExtension_r3.lean.txt:139 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Greedy states from an arbitrary legal starting state. -/
noncomputable def mw17Literal_greedyState (S : System d Label) (initial : S.State) :
    ℕ → S.State
  | 0 => initial
  | n + 1 => S.greedyAdvance (S.mw17Literal_greedyState initial n)

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.greedyState
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_greedyState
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.greedyState
            ``Tile.ATAM.System.mw17Literal_greedyState

namespace MW17.Compatibility.Ordinary.ATAM_System_greedyState
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.greedyState.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_greedyState.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.greedyState.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_greedyState.{receipt_u0} := by
  funext d Label inst S initial n
  induction n with
  | zero => rfl
  | succ n ih =>
    change S.greedyAdvance (S.greedyState initial n) =
      S.greedyAdvance (S.mw17Literal_greedyState initial n)
    rw [ih]

theorem literal_graph_iff {d : ℕ} {Label : Type receipt_u0} [DecidableEq Label]
    (S : Tile.ATAM.System d Label) (initial : S.State) (n : ℕ) (target : S.State) :
    S.greedyState initial n = target ↔ S.mw17Literal_greedyState initial n = target := by
  rw [literal_value_eq]

end MW17.Compatibility.Ordinary.ATAM_System_greedyState

#print axioms MW17.Compatibility.Ordinary.ATAM_System_greedyState.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_greedyState.literal_value_eq

#print axioms MW17.Compatibility.Ordinary.ATAM_System_greedyState.literal_graph_iff
