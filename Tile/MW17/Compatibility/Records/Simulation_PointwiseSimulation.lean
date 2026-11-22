/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.IntrinsicUniversality
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Simulation
section
open ATAM
universe u v


/-- One target-specific output of the semantic part of an IU compiler:
initialized fixed-platform simulator, positive scale, valid monotone block
representation, and the complete Definition 2.4 simulation proof. -/
structure mw17Literal_PointwiseSimulation
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (target : PackedSystem.{u} targetDim) where
  scale : ℕ+
  simulator : System simulatorDim SimulatorLabel
  programmed : platform.ProgramsAt temperature simulator
  representation :
    Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))
  simulates : Simulates representation slice simulator target.system

def mw17Literal_PointwiseSimulation_equiv
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (target : PackedSystem.{u} targetDim) :
    Tile.Simulation.mw17Literal_PointwiseSimulation platform temperature slice target ≃
        Tile.Simulation.PointwiseSimulation platform temperature slice target where
  toFun x := ⟨x.scale, x.simulator, x.programmed, x.representation, x.simulates⟩
  invFun x := ⟨x.scale, x.simulator, x.programmed, x.representation, x.simulates⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_PointwiseSimulation
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_PointwiseSimulation
            ``Tile.Simulation.PointwiseSimulation

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.PointwiseSimulation.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PointwiseSimulation.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_PointwiseSimulation with
            Tile.Simulation.PointwiseSimulation) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.PointwiseSimulation.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PointwiseSimulation.mk.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_PointwiseSimulation with
            Tile.Simulation.PointwiseSimulation) := rfl

theorem literal_field_scale_type :
    (literal_const_type% @Tile.Simulation.PointwiseSimulation.scale.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PointwiseSimulation.scale.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_PointwiseSimulation with
            Tile.Simulation.PointwiseSimulation) := rfl

theorem literal_field_simulator_type :
    (literal_const_type% @Tile.Simulation.PointwiseSimulation.simulator.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PointwiseSimulation.simulator.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_PointwiseSimulation with
            Tile.Simulation.PointwiseSimulation) := rfl

theorem literal_field_programmed_type :
    (literal_const_type% @Tile.Simulation.PointwiseSimulation.programmed.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PointwiseSimulation.programmed.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_PointwiseSimulation with
            Tile.Simulation.PointwiseSimulation) := rfl

theorem literal_field_representation_type :
    (literal_const_type% @Tile.Simulation.PointwiseSimulation.representation.{receipt_u0,
                            receipt_u1}) =
      (literal_record_type%
          @Tile.Simulation.mw17Literal_PointwiseSimulation.representation.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_PointwiseSimulation with
            Tile.Simulation.PointwiseSimulation) := rfl

theorem literal_field_simulates_type :
    (literal_const_type% @Tile.Simulation.PointwiseSimulation.simulates.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_PointwiseSimulation.simulates.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_PointwiseSimulation with
            Tile.Simulation.PointwiseSimulation) := rfl

end MW17.Compatibility.Records.Simulation_PointwiseSimulation

#print axioms MW17.Compatibility.Records.Simulation_PointwiseSimulation.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_PointwiseSimulation.literal_constructor_type
#print axioms MW17.Compatibility.Records.Simulation_PointwiseSimulation.literal_field_scale_type
#print axioms MW17.Compatibility.Records.Simulation_PointwiseSimulation.literal_field_simulator_type
#print axioms
    MW17.Compatibility.Records.Simulation_PointwiseSimulation.literal_field_programmed_type
#print axioms
    MW17.Compatibility.Records.Simulation_PointwiseSimulation.literal_field_representation_type
#print axioms MW17.Compatibility.Records.Simulation_PointwiseSimulation.literal_field_simulates_type
#print axioms Tile.Simulation.mw17Literal_PointwiseSimulation_equiv
