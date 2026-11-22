/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.System
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.ATAM
section


/-- A standard aTAM system over glue identities `Label`. -/
structure mw17Literal_System (d : ℕ) (Label : Type*) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TileType d (GluePort Label))
  seed : RawAssembly d (GluePort Label)
  temperature : ℕ
  temperature_pos : 0 < temperature
  seed_finite : seed.support.Finite
  seed_isAssembly : IsAssembly seed
  seed_usesOnly : UsesOnly tileSet seed
  seed_stable : Stable temperature glue.interactionLaw seed

def mw17Literal_System_equiv (d : ℕ) (Label : Type*) [DecidableEq Label] :
    Tile.ATAM.mw17Literal_System d Label ≃ Tile.ATAM.System d Label where
  toFun x := ⟨x.glue, x.tileSet, x.seed, x.temperature, x.temperature_pos, x.seed_finite,
      x.seed_isAssembly, x.seed_usesOnly, x.seed_stable⟩
  invFun x := ⟨x.glue, x.tileSet, x.seed, x.temperature, x.temperature_pos, x.seed_finite,
      x.seed_isAssembly, x.seed_usesOnly, x.seed_stable⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.ATAM

namespace MW17.Compatibility.Records.ATAM_System
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.ATAM.mw17Literal_System ``Tile.ATAM.System

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.System.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.ATAM.System.mk.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.mk.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_glue_type :
    (literal_const_type% @Tile.ATAM.System.glue.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.glue.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_tileSet_type :
    (literal_const_type% @Tile.ATAM.System.tileSet.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.tileSet.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_seed_type :
    (literal_const_type% @Tile.ATAM.System.seed.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.seed.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_temperature_type :
    (literal_const_type% @Tile.ATAM.System.temperature.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.temperature.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_temperature_pos_type :
    (literal_const_type% @Tile.ATAM.System.temperature_pos.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.temperature_pos.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_seed_finite_type :
    (literal_const_type% @Tile.ATAM.System.seed_finite.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.seed_finite.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_seed_isAssembly_type :
    (literal_const_type% @Tile.ATAM.System.seed_isAssembly.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.seed_isAssembly.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_seed_usesOnly_type :
    (literal_const_type% @Tile.ATAM.System.seed_usesOnly.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.seed_usesOnly.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

theorem literal_field_seed_stable_type :
    (literal_const_type% @Tile.ATAM.System.seed_stable.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.mw17Literal_System.seed_stable.{receipt_u0}
        replacing Tile.ATAM.mw17Literal_System with Tile.ATAM.System) := rfl

end MW17.Compatibility.Records.ATAM_System

#print axioms MW17.Compatibility.Records.ATAM_System.literal_carrier_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_constructor_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_glue_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_tileSet_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_seed_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_temperature_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_temperature_pos_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_seed_finite_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_seed_isAssembly_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_seed_usesOnly_type
#print axioms MW17.Compatibility.Records.ATAM_System.literal_field_seed_stable_type
#print axioms Tile.ATAM.mw17Literal_System_equiv
