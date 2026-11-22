/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.Productions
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


/-- The exact production/clean fragment used by the negative lower bound.
It deliberately omits terminal-image equality and step/fiber simulation:
those stronger clauses play no role in selecting the critical source run. -/
structure mw17Literal_ProductionCore
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  sound : ∀ source : simulator.State, simulator.Producible source →
    target.RawProducible (R.represented slice source.1)
  complete : ∀ targetState : target.State, target.Producible targetState →
    ∃ source : simulator.State,
      simulator.Producible source ∧
        R.represented slice source.1 = targetState.1
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1

theorem mw17Literal_ProductionCore_iff
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) :
    Tile.Simulation.mw17Literal_ProductionCore R slice simulator target ↔
        Tile.Simulation.ProductionCore R slice simulator target := by
  constructor
  · intro x
    exact ⟨x.sound, x.complete, x.clean⟩
  · intro x
    exact ⟨x.sound, x.complete, x.clean⟩

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_ProductionCore
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_ProductionCore
            ``Tile.Simulation.ProductionCore

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.ProductionCore.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ProductionCore.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_ProductionCore with Tile.Simulation.ProductionCore) :=
            rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.ProductionCore.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ProductionCore.mk.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_ProductionCore with Tile.Simulation.ProductionCore) :=
            rfl

theorem literal_field_sound_type :
    (literal_const_type% @Tile.Simulation.ProductionCore.sound.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ProductionCore.sound.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_ProductionCore with Tile.Simulation.ProductionCore) :=
            rfl

theorem literal_field_complete_type :
    (literal_const_type% @Tile.Simulation.ProductionCore.complete.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ProductionCore.complete.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_ProductionCore with Tile.Simulation.ProductionCore) :=
            rfl

theorem literal_field_clean_type :
    (literal_const_type% @Tile.Simulation.ProductionCore.clean.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_ProductionCore.clean.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_ProductionCore with Tile.Simulation.ProductionCore) :=
            rfl

end MW17.Compatibility.Records.Simulation_ProductionCore

#print axioms MW17.Compatibility.Records.Simulation_ProductionCore.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_ProductionCore.literal_constructor_type
#print axioms MW17.Compatibility.Records.Simulation_ProductionCore.literal_field_sound_type
#print axioms MW17.Compatibility.Records.Simulation_ProductionCore.literal_field_complete_type
#print axioms MW17.Compatibility.Records.Simulation_ProductionCore.literal_field_clean_type
#print axioms Tile.Simulation.mw17Literal_ProductionCore_iff
