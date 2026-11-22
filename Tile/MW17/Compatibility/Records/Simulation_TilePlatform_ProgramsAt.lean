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

namespace Tile.Simulation.TilePlatform
section
open ATAM
universe u v
variable {d : ℕ} {Label : Type v} [DecidableEq Label]


/-- An initialized simulator uses exactly the fixed platform and advertised
temperature.  Its finite stable seed remains free to depend on the target, as
required by the intrinsic-universality definition. -/
structure mw17Literal_ProgramsAt (platform : TilePlatform d Label) (temperature : ℕ)
    (simulator : System d Label) : Prop where
  glue_eq : simulator.glue = platform.glue
  tileSet_eq : simulator.tileSet = platform.tileSet
  temperature_eq : simulator.temperature = temperature

theorem mw17Literal_ProgramsAt_iff (platform : TilePlatform d Label) (temperature : ℕ)
    (simulator : System d Label) :
    Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt platform temperature simulator ↔
        Tile.Simulation.TilePlatform.ProgramsAt platform temperature simulator := by
  constructor
  · intro x
    exact ⟨x.glue_eq, x.tileSet_eq, x.temperature_eq⟩
  · intro x
    exact ⟨x.glue_eq, x.tileSet_eq, x.temperature_eq⟩

end
end Tile.Simulation.TilePlatform

namespace MW17.Compatibility.Records.Simulation_TilePlatform_ProgramsAt
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt
            ``Tile.Simulation.TilePlatform.ProgramsAt

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.ProgramsAt.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt.{receipt_u0}
        replacing Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt with
            Tile.Simulation.TilePlatform.ProgramsAt) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.ProgramsAt.mk.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt.mk.{receipt_u0}
        replacing Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt with
            Tile.Simulation.TilePlatform.ProgramsAt) := rfl

theorem literal_field_glue_eq_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.ProgramsAt.glue_eq.{receipt_u0}) =
      (literal_record_type%
          @Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt.glue_eq.{receipt_u0}
        replacing Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt with
            Tile.Simulation.TilePlatform.ProgramsAt) := rfl

theorem literal_field_tileSet_eq_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.ProgramsAt.tileSet_eq.{receipt_u0}) =
      (literal_record_type%
          @Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt.tileSet_eq.{receipt_u0}
        replacing Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt with
            Tile.Simulation.TilePlatform.ProgramsAt) := rfl

theorem literal_field_temperature_eq_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.ProgramsAt.temperature_eq.{receipt_u0}) =
      (literal_record_type%
          @Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt.temperature_eq.{receipt_u0}
        replacing Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt with
            Tile.Simulation.TilePlatform.ProgramsAt) := rfl

end MW17.Compatibility.Records.Simulation_TilePlatform_ProgramsAt

#print axioms MW17.Compatibility.Records.Simulation_TilePlatform_ProgramsAt.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_TilePlatform_ProgramsAt.literal_constructor_type
#print axioms
    MW17.Compatibility.Records.Simulation_TilePlatform_ProgramsAt.literal_field_glue_eq_type
#print axioms
    MW17.Compatibility.Records.Simulation_TilePlatform_ProgramsAt.literal_field_tileSet_eq_type
#print axioms
    MW17.Compatibility.Records.Simulation_TilePlatform_ProgramsAt.literal_field_temperature_eq_type
#print axioms Tile.Simulation.TilePlatform.mw17Literal_ProgramsAt_iff
