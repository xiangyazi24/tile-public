/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.Productions
import Tile.MW17.Compatibility.Placement
import Tile.MW17.Compatibility.OrdinaryGuard

set_option autoImplicit false

/-! Literal ordinary-definition comparison input.
Frozen source: 7b72466be00a4979047e2512c7d0009c2e150126
frozen/Definitions/Def_Tile_Simulation_Productions_r3.lean.txt:85 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Simulation
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]


/-- Raw target configurations obtained from simulator-producible states. -/
def mw17Literal_representedProducible
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel) :
    Set (RawAssembly targetDim (GluePort TargetLabel)) :=
  {target | ∃ source : simulator.State,
    simulator.Producible source ∧
      R.represented slice source.1 = target}

end
end Tile.Simulation

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.representedProducible
  let fresh ← getConstInfo ``Tile.Simulation.mw17Literal_representedProducible
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
      "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Simulation.representedProducible
            ``Tile.Simulation.mw17Literal_representedProducible

namespace MW17.Compatibility.Ordinary.Simulation_representedProducible
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.representedProducible.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.mw17Literal_representedProducible.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.representedProducible.{receipt_u0, receipt_u1} =
        @Tile.Simulation.mw17Literal_representedProducible.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_representedProducible

#print axioms MW17.Compatibility.Ordinary.Simulation_representedProducible.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_representedProducible.literal_value_eq
