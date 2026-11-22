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
frozen/Definitions/Def_Tile_ATAM_Reseed_r3.lean.txt:84 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)


/-- The legal state spaces before and after reseeding are canonically
equivalent, with the identity map on raw assemblies. -/
def mw17Literal_stateEquiv : (S.reseed newSeed hfinite).State ≃ S.State where
  toFun := toOriginalState S newSeed hfinite
  invFun := ofOriginalState S newSeed hfinite
  left_inv := ofOriginalState_toOriginalState S newSeed hfinite
  right_inv := toOriginalState_ofOriginalState S newSeed hfinite

end
end Tile.ATAM.System.Reseed

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.Reseed.stateEquiv
  let fresh ← getConstInfo ``Tile.ATAM.System.Reseed.mw17Literal_stateEquiv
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
            ``Tile.ATAM.System.Reseed.stateEquiv ``Tile.ATAM.System.Reseed.mw17Literal_stateEquiv

namespace MW17.Compatibility.Ordinary.ATAM_System_Reseed_stateEquiv
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.Reseed.stateEquiv.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.Reseed.mw17Literal_stateEquiv.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.Reseed.stateEquiv.{receipt_u0} =
        @Tile.ATAM.System.Reseed.mw17Literal_stateEquiv.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_Reseed_stateEquiv

#print axioms MW17.Compatibility.Ordinary.ATAM_System_Reseed_stateEquiv.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_Reseed_stateEquiv.literal_value_eq
