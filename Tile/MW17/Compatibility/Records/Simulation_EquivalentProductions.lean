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


/-- Source Definition 2.1 under the typed page-11 repair. -/
structure mw17Literal_EquivalentProductions
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  producible_images :
    representedProducible R slice simulator = target.producibleAssemblies
  terminal_images :
    representedTerminal R slice simulator = target.terminalAssemblies
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1

theorem mw17Literal_EquivalentProductions_iff
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) :
    Tile.Simulation.mw17Literal_EquivalentProductions R slice simulator target ↔
        Tile.Simulation.EquivalentProductions R slice simulator target := by
  constructor
  · intro x
    exact ⟨x.producible_images, x.terminal_images, x.clean⟩
  · intro x
    exact ⟨x.producible_images, x.terminal_images, x.clean⟩

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_EquivalentProductions
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_EquivalentProductions
            ``Tile.Simulation.EquivalentProductions

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.EquivalentProductions.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_EquivalentProductions.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_EquivalentProductions with
            Tile.Simulation.EquivalentProductions) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.EquivalentProductions.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_EquivalentProductions.mk.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_EquivalentProductions with
            Tile.Simulation.EquivalentProductions) := rfl

theorem literal_field_producible_images_type :
    (literal_const_type% @Tile.Simulation.EquivalentProductions.producible_images.{receipt_u0,
                            receipt_u1}) =
      (literal_record_type%
          @Tile.Simulation.mw17Literal_EquivalentProductions.producible_images.{receipt_u0,
              receipt_u1}
        replacing Tile.Simulation.mw17Literal_EquivalentProductions with
            Tile.Simulation.EquivalentProductions) := rfl

theorem literal_field_terminal_images_type :
    (literal_const_type% @Tile.Simulation.EquivalentProductions.terminal_images.{receipt_u0,
                            receipt_u1}) =
      (literal_record_type%
          @Tile.Simulation.mw17Literal_EquivalentProductions.terminal_images.{receipt_u0,
              receipt_u1}
        replacing Tile.Simulation.mw17Literal_EquivalentProductions with
            Tile.Simulation.EquivalentProductions) := rfl

theorem literal_field_clean_type :
    (literal_const_type% @Tile.Simulation.EquivalentProductions.clean.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_EquivalentProductions.clean.{receipt_u0,
                              receipt_u1}
        replacing Tile.Simulation.mw17Literal_EquivalentProductions with
            Tile.Simulation.EquivalentProductions) := rfl

end MW17.Compatibility.Records.Simulation_EquivalentProductions

#print axioms MW17.Compatibility.Records.Simulation_EquivalentProductions.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_EquivalentProductions.literal_constructor_type
#print axioms
    MW17.Compatibility.Records.Simulation_EquivalentProductions.literal_field_producible_images_type
#print axioms
    MW17.Compatibility.Records.Simulation_EquivalentProductions.literal_field_terminal_images_type
#print axioms MW17.Compatibility.Records.Simulation_EquivalentProductions.literal_field_clean_type
#print axioms Tile.Simulation.mw17Literal_EquivalentProductions_iff
