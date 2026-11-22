/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SingletonRoot
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_SingletonRoot_r3.lean.txt:358 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]


/-- The original seed, transported through the identity-on-assemblies state
equivalence, is a legal state of the singleton-rooted system. -/
def mw17Literal_originalSeedState (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) :
    (system T htemperature hroot).State :=
  Reseed.ofOriginalState T (state T htemperature hroot)
    (state_finite T htemperature hroot) T.seedState

end
end Tile.ATAM.System.SingletonRoot

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.SingletonRoot.originalSeedState
  let fresh ← getConstInfo ``Tile.ATAM.System.SingletonRoot.mw17Literal_originalSeedState
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.SingletonRoot.originalSeedState
            ``Tile.ATAM.System.SingletonRoot.mw17Literal_originalSeedState

namespace MW17.Compatibility.Ordinary.ATAM_System_SingletonRoot_originalSeedState
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.SingletonRoot.originalSeedState.{receipt_u0}) =
      (literal_const_type%
          @Tile.ATAM.System.SingletonRoot.mw17Literal_originalSeedState.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.SingletonRoot.originalSeedState.{receipt_u0} =
        @Tile.ATAM.System.SingletonRoot.mw17Literal_originalSeedState.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_SingletonRoot_originalSeedState

#print axioms
    MW17.Compatibility.Ordinary.ATAM_System_SingletonRoot_originalSeedState.literal_type_eq
#print axioms
    MW17.Compatibility.Ordinary.ATAM_System_SingletonRoot_originalSeedState.literal_value_eq
