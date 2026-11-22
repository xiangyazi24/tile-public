/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.InventoryExtension
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_InventoryExtension_r3.lean.txt:61 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Regard an old legal state as a state of the enlarged inventory.  Its raw
assembly is unchanged. -/
def mw17Literal_liftState (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (before : S.State) : (S.extendInventory added).State :=
  ⟨before.1,
    by
      refine ⟨?_, before.2.2.1, before.2.2.2⟩
      intro position tile hvalue
      exact Finset.mem_union_left added
        (before.2.1 position tile hvalue)⟩

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.liftState
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_liftState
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

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.System.liftState
            ``Tile.ATAM.System.mw17Literal_liftState

namespace MW17.Compatibility.Ordinary.ATAM_System_liftState
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.liftState.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_liftState.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.liftState.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_liftState.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_liftState

#print axioms MW17.Compatibility.Ordinary.ATAM_System_liftState.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_liftState.literal_value_eq
