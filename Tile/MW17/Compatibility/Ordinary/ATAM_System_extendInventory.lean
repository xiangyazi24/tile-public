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
frozen/Definitions/Def_Tile_ATAM_InventoryExtension_r3.lean.txt:25 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Enlarge only the extensional physical tile set of a system. -/
def mw17Literal_extendInventory (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) : System d Label where
  glue := S.glue
  tileSet := S.tileSet ∪ added
  seed := S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := S.seed_finite
  seed_isAssembly := S.seed_isAssembly
  seed_usesOnly := by
    intro position tile hvalue
    exact Finset.mem_union_left added (S.seed_usesOnly position tile hvalue)
  seed_stable := S.seed_stable

end
end Tile.ATAM.System

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.extendInventory
  let fresh ← getConstInfo ``Tile.ATAM.System.mw17Literal_extendInventory
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.ATAM.System.extendInventory ``Tile.ATAM.System.mw17Literal_extendInventory

namespace MW17.Compatibility.Ordinary.ATAM_System_extendInventory
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.extendInventory.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.mw17Literal_extendInventory.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.System.extendInventory.{receipt_u0} =
        @Tile.ATAM.System.mw17Literal_extendInventory.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_extendInventory

#print axioms MW17.Compatibility.Ordinary.ATAM_System_extendInventory.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_extendInventory.literal_value_eq
