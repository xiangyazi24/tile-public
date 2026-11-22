/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- A position and fixed-orientation tile proposed as one chronological
placement.  Legality is supplied by `PlacementRun`, not stored in this data. -/
@[ext]
structure mw17Literal_Placement (S : System d Label) where
  position : Geometry.Position d
  tile : TileType d (GluePort Label)

def mw17Literal_Placement_equiv (S : System d Label) :
    Tile.ATAM.System.mw17Literal_Placement S ≃ Tile.ATAM.System.Placement S where
  toFun x := ⟨x.position, x.tile⟩
  invFun x := ⟨x.position, x.tile⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.ATAM.System

namespace MW17.Compatibility.Records.ATAM_System_Placement
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.ATAM.System.mw17Literal_Placement
            ``Tile.ATAM.System.Placement

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.System.Placement.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_Placement.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_Placement with Tile.ATAM.System.Placement) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.ATAM.System.Placement.mk.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_Placement.mk.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_Placement with Tile.ATAM.System.Placement) := rfl

theorem literal_field_position_type :
    (literal_const_type% @Tile.ATAM.System.Placement.position.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_Placement.position.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_Placement with Tile.ATAM.System.Placement) := rfl

theorem literal_field_tile_type :
    (literal_const_type% @Tile.ATAM.System.Placement.tile.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.mw17Literal_Placement.tile.{receipt_u0}
        replacing Tile.ATAM.System.mw17Literal_Placement with Tile.ATAM.System.Placement) := rfl

end MW17.Compatibility.Records.ATAM_System_Placement

#print axioms MW17.Compatibility.Records.ATAM_System_Placement.literal_carrier_type
#print axioms MW17.Compatibility.Records.ATAM_System_Placement.literal_constructor_type
#print axioms MW17.Compatibility.Records.ATAM_System_Placement.literal_field_position_type
#print axioms MW17.Compatibility.Records.ATAM_System_Placement.literal_field_tile_type
#print axioms Tile.ATAM.System.mw17Literal_Placement_equiv
