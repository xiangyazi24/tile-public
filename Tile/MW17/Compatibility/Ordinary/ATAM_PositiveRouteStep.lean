/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Replay
import Tile.MW17.Compatibility.Placement

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_ATAM_Replay_r3.lean.txt:22 Only self identifiers are fresh; dependencies
still require accepted rows. -/

namespace Tile.ATAM
section


/-- One oriented positive-bond step from an already present labeled parent to
a proposed labeled child.  The direction is viewed from the child. -/
def mw17Literal_PositiveRouteStep {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (parent child : Geometry.Position d × TileType d PortState) : Prop :=
  ∃ direction,
    Geometry.Position.translate direction.step child.1 = parent.1 ∧
      0 < bondStrength law child.2 parent.2 direction

end
end Tile.ATAM

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.ATAM.PositiveRouteStep
  let fresh ← getConstInfo ``Tile.ATAM.mw17Literal_PositiveRouteStep
  unless native.levelParams.length == 1 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 1 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

namespace MW17.Compatibility.Ordinary.ATAM_PositiveRouteStep
universe receipt_u0

theorem literal_type_eq :
    (literal_const_type% @Tile.ATAM.PositiveRouteStep.{receipt_u0}) =
      (literal_const_type% @Tile.ATAM.mw17Literal_PositiveRouteStep.{receipt_u0}) := rfl

theorem literal_value_eq :
    @Tile.ATAM.PositiveRouteStep.{receipt_u0} =
        @Tile.ATAM.mw17Literal_PositiveRouteStep.{receipt_u0} := rfl

end MW17.Compatibility.Ordinary.ATAM_PositiveRouteStep

#print axioms MW17.Compatibility.Ordinary.ATAM_PositiveRouteStep.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.ATAM_PositiveRouteStep.literal_value_eq
