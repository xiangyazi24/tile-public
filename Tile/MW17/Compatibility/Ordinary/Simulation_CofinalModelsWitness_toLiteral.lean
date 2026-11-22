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
frozen/Definitions/Def_Tile_Simulation_Dynamics_r3.lean.txt:160 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Simulation.CofinalModelsWitness
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State}


/-- Fiber cofinality immediately supplies the predecessor demanded by every
instance of the printed backward clause. -/
def mw17Literal_toLiteral (w : CofinalModelsWitness R slice simulator target alpha) :
    ModelsWitness R slice simulator target alpha where
  reps := w.reps
  typed := w.typed
  forward := w.forward
  backward := by
    intro beta _hbeta _halphaBeta before finish hbefore _hfinish
      _hbeforeFinish hdecodeBefore _hdecodeFinish
    exact w.cofinal hbefore hdecodeBefore

end
end Tile.Simulation.CofinalModelsWitness

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.CofinalModelsWitness.toLiteral
  let fresh ← getConstInfo ``Tile.Simulation.CofinalModelsWitness.mw17Literal_toLiteral
  unless native.levelParams.length == 2 do
    throwError "native universe arity differs from the checked metadata"
  unless fresh.levelParams.length == 2 do
    throwError "fresh universe arity differs from the literal native inventory"
  let rec binders : Expr → List String
    | .forallE _ _ body bi => reprStr bi :: binders body
    | _ => []
  unless binders native.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Simulation.CofinalModelsWitness.toLiteral
            ``Tile.Simulation.CofinalModelsWitness.mw17Literal_toLiteral

namespace MW17.Compatibility.Ordinary.Simulation_CofinalModelsWitness_toLiteral
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.CofinalModelsWitness.toLiteral.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.CofinalModelsWitness.mw17Literal_toLiteral.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.CofinalModelsWitness.toLiteral.{receipt_u0, receipt_u1} =
        @Tile.Simulation.CofinalModelsWitness.mw17Literal_toLiteral.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_CofinalModelsWitness_toLiteral

#print axioms MW17.Compatibility.Ordinary.Simulation_CofinalModelsWitness_toLiteral.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_CofinalModelsWitness_toLiteral.literal_value_eq
