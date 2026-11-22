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


/-- The data that the source calls a fixed tile set: glue interaction and a
finite inventory.  A programmable seed and the temperature belong to each
initialized `System`, rather than to this reusable platform. -/
structure mw17Literal_TilePlatform (d : ℕ) (Label : Type v) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TileType d (GluePort Label))

def mw17Literal_TilePlatform_equiv (d : ℕ) (Label : Type v) [DecidableEq Label] :
    Tile.Simulation.mw17Literal_TilePlatform d Label ≃ Tile.Simulation.TilePlatform d Label where
  toFun x := ⟨x.glue, x.tileSet⟩
  invFun x := ⟨x.glue, x.tileSet⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Simulation

namespace MW17.Compatibility.Records.Simulation_TilePlatform
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.Simulation.mw17Literal_TilePlatform
            ``Tile.Simulation.TilePlatform

theorem literal_carrier_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_TilePlatform.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_TilePlatform with Tile.Simulation.TilePlatform) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.mk.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_TilePlatform.mk.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_TilePlatform with Tile.Simulation.TilePlatform) := rfl

theorem literal_field_glue_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.glue.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_TilePlatform.glue.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_TilePlatform with Tile.Simulation.TilePlatform) := rfl

theorem literal_field_tileSet_type :
    (literal_const_type% @Tile.Simulation.TilePlatform.tileSet.{receipt_u0}) =
      (literal_record_type% @Tile.Simulation.mw17Literal_TilePlatform.tileSet.{receipt_u0}
        replacing Tile.Simulation.mw17Literal_TilePlatform with Tile.Simulation.TilePlatform) := rfl

end MW17.Compatibility.Records.Simulation_TilePlatform

#print axioms MW17.Compatibility.Records.Simulation_TilePlatform.literal_carrier_type
#print axioms MW17.Compatibility.Records.Simulation_TilePlatform.literal_constructor_type
#print axioms MW17.Compatibility.Records.Simulation_TilePlatform.literal_field_glue_type
#print axioms MW17.Compatibility.Records.Simulation_TilePlatform.literal_field_tileSet_type
#print axioms Tile.Simulation.mw17Literal_TilePlatform_equiv
