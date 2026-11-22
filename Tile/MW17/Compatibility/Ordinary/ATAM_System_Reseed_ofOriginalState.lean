/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Reseed
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Reseed_r3.lean.txt:56 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)


/-- Regard a state of the original system as a state of the reseeded system.
The raw assembly is unchanged. -/
def mw17Literal_ofOriginalState (state : S.State) : (S.reseed newSeed hfinite).State :=
  ⟨state.1, state.2⟩

end
end Tile.ATAM.System.Reseed

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.Reseed.ofOriginalState
  let fresh ← getConstInfo ``Tile.ATAM.System.Reseed.mw17Literal_ofOriginalState
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.Reseed.ofOriginalState
            ``Tile.ATAM.System.Reseed.mw17Literal_ofOriginalState

namespace MW17.Compatibility.Ordinary.ATAM_System_Reseed_ofOriginalState
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.Reseed.ofOriginalState.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.Reseed.mw17Literal_ofOriginalState.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.Reseed.ofOriginalState.{receipt_u0} =
        @Tile.ATAM.System.Reseed.mw17Literal_ofOriginalState.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_Reseed_ofOriginalState

#print axioms MW17.Compatibility.Ordinary.ATAM_System_Reseed_ofOriginalState.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_Reseed_ofOriginalState.literal_value_eq
