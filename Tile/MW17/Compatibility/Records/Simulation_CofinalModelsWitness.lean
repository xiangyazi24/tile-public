/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.Dynamics
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Simulation
section
open ATAM
variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]


/-- Minimized but equivalent form of a representative-family witness.  The
backward source clause is exactly cofinality in each decoding fiber. -/
structure mw17Literal_CofinalModelsWitness
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) where
  reps : Set simulator.State
  typed : ∀ source ∈ reps,
    simulator.Producible source ∧
      R.represented slice source.1 = alpha.1
  forward : ∀ {beta : target.State},
    target.Producible beta → target.Produces alpha beta →
      ∀ source ∈ reps,
        ∃ finish : simulator.State,
          simulator.Producible finish ∧
            R.represented slice finish.1 = beta.1 ∧
              simulator.Produces source finish
  cofinal : ∀ {realization : simulator.State},
    simulator.Producible realization →
      R.represented slice realization.1 = alpha.1 →
        ∃ source ∈ reps, simulator.Produces source realization

def mw17Literal_CofinalModelsWitness_equiv
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) :
    Tile.Simulation.mw17Literal_CofinalModelsWitness R slice simulator target alpha ≃
        Tile.Simulation.CofinalModelsWitness R slice simulator target alpha where
  toFun x := ⟨x.reps, x.typed, x.forward, x.cofinal⟩
  invFun x := ⟨x.reps, x.typed, x.forward, x.cofinal⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_CofinalModelsWitness
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_CofinalModelsWitness
            ``Tile.Simulation.CofinalModelsWitness

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.CofinalModelsWitness.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_CofinalModelsWitness.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_CofinalModelsWitness with
            Tile.Simulation.CofinalModelsWitness) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.CofinalModelsWitness.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_CofinalModelsWitness.mk.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_CofinalModelsWitness with
            Tile.Simulation.CofinalModelsWitness) := rfl

theorem literal_field_reps_type :
    (literal_const_type% @Tile.Simulation.CofinalModelsWitness.reps.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_CofinalModelsWitness.reps.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_CofinalModelsWitness with
            Tile.Simulation.CofinalModelsWitness) := rfl

theorem literal_field_typed_type :
    (literal_const_type% @Tile.Simulation.CofinalModelsWitness.typed.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_CofinalModelsWitness.typed.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_CofinalModelsWitness with
            Tile.Simulation.CofinalModelsWitness) := rfl

theorem literal_field_forward_type :
    (literal_const_type% @Tile.Simulation.CofinalModelsWitness.forward.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_CofinalModelsWitness.forward.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_CofinalModelsWitness with
            Tile.Simulation.CofinalModelsWitness) := rfl

theorem literal_field_cofinal_type :
    (literal_const_type% @Tile.Simulation.CofinalModelsWitness.cofinal.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_CofinalModelsWitness.cofinal.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_CofinalModelsWitness with
            Tile.Simulation.CofinalModelsWitness) := rfl

end MW17.Compatibility.Records.Simulation_CofinalModelsWitness

#print axioms MW17.Compatibility.Records.Simulation_CofinalModelsWitness.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_CofinalModelsWitness.literal_constructor_type
#print axioms MW17.Compatibility.Records.Simulation_CofinalModelsWitness.literal_field_reps_type
#print axioms MW17.Compatibility.Records.Simulation_CofinalModelsWitness.literal_field_typed_type
#print axioms MW17.Compatibility.Records.Simulation_CofinalModelsWitness.literal_field_forward_type
#print axioms MW17.Compatibility.Records.Simulation_CofinalModelsWitness.literal_field_cofinal_type
#print axioms Tile.Simulation.mw17Literal_CofinalModelsWitness_equiv
