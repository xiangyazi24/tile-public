/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.OneCell
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_OneCell_r3.lean.txt:30 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM
section


/-- Directions with a positive local contribution. -/
def mw17Literal_positiveDirections {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    Finset (Geometry.Direction d) :=
  Finset.univ.filter fun e => 0 < contribution law assembly p tile e

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.positiveDirections
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_positiveDirections
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.ATAM.positiveDirections
            ``Tile.ATAM.mw17Literal_positiveDirections

namespace MW17.Compatibility.Ordinary.ATAM_positiveDirections
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.positiveDirections.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.mw17Literal_positiveDirections.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.positiveDirections.{receipt_u0} =
        @Tile.ATAM.mw17Literal_positiveDirections.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_positiveDirections

#print axioms MW17.Compatibility.Ordinary.ATAM_positiveDirections.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_positiveDirections.literal_value_eq
