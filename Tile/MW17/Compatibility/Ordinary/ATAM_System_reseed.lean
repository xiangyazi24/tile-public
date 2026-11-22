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
frozen/Definitions/Def_Tile_ATAM_Reseed_r3.lean.txt:32 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-! ## 1. The reseeded system and its state equivalence -/

/-- Replace the distinguished seed by a finite legal state, leaving every
other component of the tile assembly system unchanged. -/
def mw17Literal_reseed (S : System d Label) (newSeed : S.State)
    (hfinite : newSeed.1.support.Finite) : System d Label where
  glue := S.glue
  tileSet := S.tileSet
  seed := newSeed.1
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := hfinite
  seed_isAssembly := newSeed.2.2.1
  seed_usesOnly := newSeed.2.1
  seed_stable := newSeed.2.2.2

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.reseed
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_reseed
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.reseed
            ``Tile.ATAM.System.mw17Literal_reseed

namespace MW17.Compatibility.Ordinary.ATAM_System_reseed
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.reseed.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_reseed.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.reseed.{receipt_u0} = @Tile.ATAM.System.mw17Literal_reseed.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_reseed

#print axioms MW17.Compatibility.Ordinary.ATAM_System_reseed.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_reseed.literal_value_eq
