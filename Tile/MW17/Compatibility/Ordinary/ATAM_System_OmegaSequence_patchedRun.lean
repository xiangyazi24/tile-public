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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:224 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Strict patched tail after inserting one limit-enabled event. -/
noncomputable def OmegaSequence.mw17Literal_patchedRun (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hlimitFree : Configuration.Vacant (run.limitState S).1 p)
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile) :
    S.OmegaSequence (run.patchedState S p tile N henabled 0) where
  state := run.patchedState S p tile N henabled
  start := rfl
  step := run.patchedState_step S p tile hlimitFree N henabled

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaSequence.patchedRun
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaSequence.mw17Literal_patchedRun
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
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.OmegaSequence.patchedRun
            ``Tile.ATAM.System.OmegaSequence.mw17Literal_patchedRun

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedRun
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaSequence.patchedRun.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaSequence.mw17Literal_patchedRun.{receipt_u0}) :=
          rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaSequence.patchedRun.{receipt_u0} =
        @Tile.ATAM.System.OmegaSequence.mw17Literal_patchedRun.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedRun

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedRun.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedRun.literal_value_eq
