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


/-- Literal representative-family witness for one target-producible state in
Definition 2.3.  The source does not separately require `reps.Nonempty`. -/
structure mw17Literal_ModelsWitness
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
  backward : ∀ {beta : target.State},
    target.Producible beta → target.Produces alpha beta →
      ∀ {before finish : simulator.State},
        simulator.Producible before → simulator.Producible finish →
          simulator.Produces before finish →
            R.represented slice before.1 = alpha.1 →
              R.represented slice finish.1 = beta.1 →
                ∃ source ∈ reps, simulator.Produces source before

def mw17Literal_ModelsWitness_equiv
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) :
    Tile.Simulation.mw17Literal_ModelsWitness R slice simulator target alpha ≃
        Tile.Simulation.ModelsWitness R slice simulator target alpha where
  toFun x := ⟨x.reps, x.typed, x.forward, x.backward⟩
  invFun x := ⟨x.reps, x.typed, x.forward, x.backward⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_ModelsWitness
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_ModelsWitness
            ``Tile.Simulation.ModelsWitness

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.ModelsWitness.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ModelsWitness.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_ModelsWitness with Tile.Simulation.ModelsWitness) :=
            rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.ModelsWitness.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ModelsWitness.mk.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_ModelsWitness with Tile.Simulation.ModelsWitness) :=
            rfl

theorem literal_field_reps_type :
    (literal_const_type% @Tile.Simulation.ModelsWitness.reps.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ModelsWitness.reps.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_ModelsWitness with Tile.Simulation.ModelsWitness) :=
            rfl

theorem literal_field_typed_type :
    (literal_const_type% @Tile.Simulation.ModelsWitness.typed.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ModelsWitness.typed.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_ModelsWitness with Tile.Simulation.ModelsWitness) :=
            rfl

theorem literal_field_forward_type :
    (literal_const_type% @Tile.Simulation.ModelsWitness.forward.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ModelsWitness.forward.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_ModelsWitness with Tile.Simulation.ModelsWitness) :=
            rfl

theorem literal_field_backward_type :
    (literal_const_type% @Tile.Simulation.ModelsWitness.backward.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ModelsWitness.backward.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_ModelsWitness with Tile.Simulation.ModelsWitness) :=
            rfl

end MW17.Compatibility.Records.Simulation_ModelsWitness

#print axioms MW17.Compatibility.Records.Simulation_ModelsWitness.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_ModelsWitness.literal_constructor_type
#print axioms MW17.Compatibility.Records.Simulation_ModelsWitness.literal_field_reps_type
#print axioms MW17.Compatibility.Records.Simulation_ModelsWitness.literal_field_typed_type
#print axioms MW17.Compatibility.Records.Simulation_ModelsWitness.literal_field_forward_type
#print axioms MW17.Compatibility.Records.Simulation_ModelsWitness.literal_field_backward_type
#print axioms Tile.Simulation.mw17Literal_ModelsWitness_equiv
