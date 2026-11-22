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
frozen/Definitions/Def_Tile_Simulation_Dynamics_r3.lean.txt:128 Only self identifiers are fresh;
dependencies still require accepted rows. -/

namespace Tile.Simulation.ModelsWitness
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


/-- The printed backward clause implies fiber cofinality by taking the
reflexive target production `alpha -> alpha` and the reflexive simulator
production of the arbitrary realization. -/
def mw17Literal_toCofinal (w : ModelsWitness R slice simulator target alpha)
    (halpha : target.Producible alpha) :
    CofinalModelsWitness R slice simulator target alpha where
  reps := w.reps
  typed := w.typed
  forward := w.forward
  cofinal := by
    intro realization hrealization hdecode
    have htargetRefl : target.Produces alpha alpha :=
      ATAM.System.FiniteProduces.toProduces target
        (target.dynamics.produces_refl alpha)
    have hsimulatorRefl : simulator.Produces realization realization :=
      ATAM.System.FiniteProduces.toProduces simulator
        (simulator.dynamics.produces_refl realization)
    exact w.backward halpha htargetRefl hrealization hrealization
      hsimulatorRefl hdecode hdecode

end
end Tile.Simulation.ModelsWitness

open Lean Elab Command in
run_cmd do
  let native ← getConstInfo ``Tile.Simulation.ModelsWitness.toCofinal
  let fresh ← getConstInfo ``Tile.Simulation.ModelsWitness.mw17Literal_toCofinal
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
      "Lean.BinderInfo.implicit", "Lean.BinderInfo.default", "Lean.BinderInfo.default"] &&
      binders fresh.type == ["Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.instImplicit", "Lean.BinderInfo.instImplicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit",
          "Lean.BinderInfo.implicit", "Lean.BinderInfo.implicit", "Lean.BinderInfo.default",
          "Lean.BinderInfo.default"] do
    throwError "ordinary binder inventory differs"

run_cmd _root_.MW17.Compatibility.assertLiteralOrdinaryNoNativeSelf
            ``Tile.Simulation.ModelsWitness.toCofinal
            ``Tile.Simulation.ModelsWitness.mw17Literal_toCofinal

namespace MW17.Compatibility.Ordinary.Simulation_ModelsWitness_toCofinal
universe receipt_u0 receipt_u1

theorem literal_type_eq :
    (literal_const_type% @Tile.Simulation.ModelsWitness.toCofinal.{receipt_u0, receipt_u1}) =
      (literal_const_type% @Tile.Simulation.ModelsWitness.mw17Literal_toCofinal.{receipt_u0,
                              receipt_u1}) := rfl

theorem literal_value_eq :
    @Tile.Simulation.ModelsWitness.toCofinal.{receipt_u0, receipt_u1} =
        @Tile.Simulation.ModelsWitness.mw17Literal_toCofinal.{receipt_u0, receipt_u1} := rfl

end MW17.Compatibility.Ordinary.Simulation_ModelsWitness_toCofinal

#print axioms MW17.Compatibility.Ordinary.Simulation_ModelsWitness_toCofinal.literal_type_eq
#print axioms MW17.Compatibility.Ordinary.Simulation_ModelsWitness_toCofinal.literal_value_eq
