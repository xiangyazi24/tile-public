/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.Dynamics
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Simulation_Dynamics_r3.lean.txt:23 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]


/-- Source Definition 2.2.  Producibility of both simulator endpoints is kept
explicit, exactly as in the displayed source clause. -/
def mw17Literal_Follows
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before → simulator.Producible after →
      simulator.Produces before after →
        target.RawProduces (R.represented slice before.1)
          (R.represented slice after.1)

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.Follows
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_Follows
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf ``Tile.Simulation.Follows
            ``Tile.Simulation.mw17Literal_Follows

namespace MW17.Compatibility.Ordinary.Simulation_Follows
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.Follows.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_Follows.{receipt_u0, receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.Follows.{receipt_u0, receipt_u1} =
        @Tile.Simulation.mw17Literal_Follows.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_Follows

#print axioms MW17.Compatibility.Ordinary.Simulation_Follows.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_Follows.literal_value_eq
