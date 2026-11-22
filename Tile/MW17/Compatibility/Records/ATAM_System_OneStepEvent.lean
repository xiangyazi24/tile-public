/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Transitivity
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Exact local event carried by one source-facing step. -/
structure mw17Literal_OneStepEvent (S : System d Label)
    (before after : S.State) where
  position : Geometry.Position d
  tile : TileType d (GluePort Label)
  canAttach : S.CanAttach before position tile
  after_eq : after = S.attachState before position tile canAttach

def mw17Literal_OneStepEvent_equiv (S : System d Label)
    (before after : S.State) :
    Tile.ATAM.System.mw17Literal_OneStepEvent S before after ≃
        Tile.ATAM.System.OneStepEvent S before after where
  toFun x := ⟨x.position, x.tile, x.canAttach, x.after_eq⟩
  invFun x := ⟨x.position, x.tile, x.canAttach, x.after_eq⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.ATAM.System

namespace MW17.Compatibility.Records.ATAM_System_OneStepEvent
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.ATAM.System.mw17Literal_OneStepEvent
            ``Tile.ATAM.System.OneStepEvent

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.System.OneStepEvent.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_OneStepEvent.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_OneStepEvent with Tile.ATAM.System.OneStepEvent) :=
            rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.ATAM.System.OneStepEvent.mk.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_OneStepEvent.mk.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_OneStepEvent with Tile.ATAM.System.OneStepEvent) :=
            rfl

theorem literal_field_position_type :
    (literal_const_type% @Tile.ATAM.System.OneStepEvent.position.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_OneStepEvent.position.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_OneStepEvent with Tile.ATAM.System.OneStepEvent) :=
            rfl

theorem literal_field_tile_type :
    (literal_const_type% @Tile.ATAM.System.OneStepEvent.tile.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_OneStepEvent.tile.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_OneStepEvent with Tile.ATAM.System.OneStepEvent) :=
            rfl

theorem literal_field_canAttach_type :
    (literal_const_type% @Tile.ATAM.System.OneStepEvent.canAttach.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_OneStepEvent.canAttach.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_OneStepEvent with Tile.ATAM.System.OneStepEvent) :=
            rfl

theorem literal_field_after_eq_type :
    (literal_const_type% @Tile.ATAM.System.OneStepEvent.after_eq.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_OneStepEvent.after_eq.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_OneStepEvent with Tile.ATAM.System.OneStepEvent) :=
            rfl

end MW17.Compatibility.Records.ATAM_System_OneStepEvent

#print axioms MW17.Compatibility.Records.ATAM_System_OneStepEvent.literal_carrier_type
#print axioms MW17.Compatibility.Records.ATAM_System_OneStepEvent.literal_constructor_type
#print axioms MW17.Compatibility.Records.ATAM_System_OneStepEvent.literal_field_position_type
#print axioms MW17.Compatibility.Records.ATAM_System_OneStepEvent.literal_field_tile_type
#print axioms MW17.Compatibility.Records.ATAM_System_OneStepEvent.literal_field_canAttach_type
#print axioms MW17.Compatibility.Records.ATAM_System_OneStepEvent.literal_field_after_eq_type
#print axioms Tile.ATAM.System.mw17Literal_OneStepEvent_equiv
