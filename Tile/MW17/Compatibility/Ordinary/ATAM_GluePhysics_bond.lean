/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Glue
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Glue.lean.txt:25 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.ATAM.GluePhysics
section


/-- Strength contributed by two standard aTAM ports. -/
def mw17Literal_bond {Label : Type*} [DecidableEq Label] (G : GluePhysics Label) :
    GluePort Label → GluePort Label → ℕ
  | some a, some b => if a = b then G.strength a else 0
  | _, _ => 0

end
end Tile.ATAM.GluePhysics

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.GluePhysics.bond
  let fresh ← getConstInfo ``Tile.ATAM.GluePhysics.mw17Literal_bond
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_GluePhysics_bond
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.GluePhysics.bond.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.GluePhysics.mw17Literal_bond.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.GluePhysics.bond.{receipt_u0} =
        @Tile.ATAM.GluePhysics.mw17Literal_bond.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_GluePhysics_bond

#print axioms MW17.Compatibility.Ordinary.ATAM_GluePhysics_bond.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_GluePhysics_bond.literal_value_eq
