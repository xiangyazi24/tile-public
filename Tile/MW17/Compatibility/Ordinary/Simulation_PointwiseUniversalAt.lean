/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Simulation_IntrinsicUniversality_r3.lean.txt:104 Only self identifiers
are fresh; dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- Fixed-platform pointwise universality for a target class.

This forgets the source compiler's computability and asks only for an output
at each target.  It is therefore weaker than intrinsic universality as printed;
its negation is correspondingly stronger. -/
def mw17Literal_PointwiseUniversalAt
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  ∀ target, targetClass target →
    Nonempty (PointwiseSimulation platform temperature slice target)

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.PointwiseUniversalAt
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_PointwiseUniversalAt
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Simulation.PointwiseUniversalAt
            ``Tile.Simulation.mw17Literal_PointwiseUniversalAt

namespace MW17.Compatibility.Ordinary.Simulation_PointwiseUniversalAt
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.PointwiseUniversalAt.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_PointwiseUniversalAt.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.PointwiseUniversalAt.{receipt_u0, receipt_u1} =
        @Tile.Simulation.mw17Literal_PointwiseUniversalAt.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_PointwiseUniversalAt

#print axioms MW17.Compatibility.Ordinary.Simulation_PointwiseUniversalAt.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_PointwiseUniversalAt.literal_value_eq
