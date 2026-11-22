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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:69 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Prepend one strict step to an omega run. -/
def OmegaSequence.mw17Literal_consStep (S : System d Label)
    {first second : S.State} (hstep : S.OneStep first second)
    (run : S.OmegaSequence second) : S.OmegaSequence first where
  state
    | 0 => first
    | n + 1 => run.state n
  start := rfl
  step
    | 0 => by
        change S.OneStep first (run.state 0)
        simpa [run.start] using hstep
    | n + 1 => by
        change S.OneStep (run.state n) (run.state (n + 1))
        exact run.step n

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaSequence.consStep
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaSequence.mw17Literal_consStep
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.OmegaSequence.consStep
            ``Tile.ATAM.System.OmegaSequence.mw17Literal_consStep

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_consStep
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaSequence.consStep.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaSequence.mw17Literal_consStep.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaSequence.consStep.{receipt_u0} =
        @Tile.ATAM.System.OmegaSequence.mw17Literal_consStep.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_consStep

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_consStep.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_consStep.literal_value_eq
