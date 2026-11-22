/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_FiniteRun_r3.lean.txt:75 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Positions occurring in an explicit chronological placement list. -/
def mw17Literal_placedSupport {S : System d Label} (placements : List S.Placement) :
    Set (Geometry.Position d) :=
  {position | ∃ placement ∈ placements, placement.position = position}

end
end Tile.ATAM.System.PlacementRun

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.System.PlacementRun.placedSupport
  let fresh ← getConstInfo ``Tile.ATAM.System.PlacementRun.mw17Literal_placedSupport
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_System_PlacementRun_placedSupport
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.System.PlacementRun.placedSupport.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.System.PlacementRun.mw17Literal_placedSupport.{receipt_u0}) :=
          rfl

theorem literal_value_eq :
    @Tile.ATAM.System.PlacementRun.placedSupport.{receipt_u0} =
        @Tile.ATAM.System.PlacementRun.mw17Literal_placedSupport.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_System_PlacementRun_placedSupport

#print axioms MW17.Compatibility.Ordinary.ATAM_System_PlacementRun_placedSupport.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_System_PlacementRun_placedSupport.literal_value_eq
