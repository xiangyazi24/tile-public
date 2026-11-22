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
frozen/Definitions/Def_Tile_ATAM_Transitivity_r3.lean.txt:140 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Left-run approximation with one later limit-enabled tile inserted. -/
noncomputable def OmegaSequence.mw17Literal_patchedState (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (N : ℕ)
    (henabled : ∀ n, N ≤ n → S.CanAttach (run.state n) p tile)
    (k : ℕ) : S.State :=
  S.attachState (run.state (N + k)) p tile
    (henabled (N + k) (Nat.le_add_right N k))

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.OmegaSequence.patchedState
  let fresh ← getConstInfo ``Tile.ATAM.System.OmegaSequence.mw17Literal_patchedState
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
            ``Tile.ATAM.System.OmegaSequence.patchedState
            ``Tile.ATAM.System.OmegaSequence.mw17Literal_patchedState

namespace MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedState
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.OmegaSequence.patchedState.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.OmegaSequence.mw17Literal_patchedState.{receipt_u0}) :=
          rfl

theorem literal_value_eq :
    @Tile.ATAM.System.OmegaSequence.patchedState.{receipt_u0} =
        @Tile.ATAM.System.OmegaSequence.mw17Literal_patchedState.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedState

#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedState.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_OmegaSequence_patchedState.literal_value_eq
