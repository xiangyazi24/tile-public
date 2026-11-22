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


/-- Source Definition 2.4. -/
structure mw17Literal_Simulates
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  equivalentProductions : EquivalentProductions R slice simulator target
  follows : Follows R slice simulator target
  models : Models R slice simulator target

theorem mw17Literal_Simulates_iff
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) :
    Tile.Simulation.mw17Literal_Simulates R slice simulator target ↔
        Tile.Simulation.Simulates R slice simulator target := by
  constructor
  · intro x
    exact ⟨x.equivalentProductions, x.follows, x.models⟩
  · intro x
    exact ⟨x.equivalentProductions, x.follows, x.models⟩

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_Simulates
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_Simulates
            ``Tile.Simulation.Simulates

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.Simulates.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_Simulates.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_Simulates with Tile.Simulation.Simulates) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.Simulates.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_Simulates.mk.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_Simulates with Tile.Simulation.Simulates) := rfl

theorem literal_field_equivalentProductions_type :
    (literal_const_type% @Tile.Simulation.Simulates.equivalentProductions.{receipt_u0,
                            receipt_u1}) =
      (literal_record_type%
          @Tile.Simulation.mw17Literal_Simulates.equivalentProductions.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_Simulates with Tile.Simulation.Simulates) := rfl

theorem literal_field_follows_type :
    (literal_const_type% @Tile.Simulation.Simulates.follows.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_Simulates.follows.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_Simulates with Tile.Simulation.Simulates) := rfl

theorem literal_field_models_type :
    (literal_const_type% @Tile.Simulation.Simulates.models.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_Simulates.models.{receipt_u0, receipt_u1}
        replacing Tile.Simulation.mw17Literal_Simulates with Tile.Simulation.Simulates) := rfl

end MW17.Compatibility.Records.Simulation_Simulates

#print axioms MW17.Compatibility.Records.Simulation_Simulates.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_Simulates.literal_constructor_type
#print axioms
    MW17.Compatibility.Records.Simulation_Simulates.literal_field_equivalentProductions_type
#print axioms MW17.Compatibility.Records.Simulation_Simulates.literal_field_follows_type
#print axioms MW17.Compatibility.Records.Simulation_Simulates.literal_field_models_type
#print axioms Tile.Simulation.mw17Literal_Simulates_iff
