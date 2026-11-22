/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.System
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_System_r3.lean.txt:50 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- The state space on which the paper's production relation lives. -/
abbrev mw17Literal_State (S : System d Label) :=
  {assembly : RawAssembly d (GluePort Label) // S.IsLegalAssembly assembly}

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.State
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_State
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_System_State
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.State.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_State.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.State.{receipt_u0} = @Tile.ATAM.System.mw17Literal_State.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_State

#print axioms MW17.Compatibility.Ordinary.ATAM_System_State.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_State.literal_value_eq
