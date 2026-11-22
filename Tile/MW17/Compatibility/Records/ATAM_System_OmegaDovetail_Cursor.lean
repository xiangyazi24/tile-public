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

namespace Tile.ATAM.System.OmegaDovetail
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) {first : S.State}
  (left : S.OmegaSequence first)
  (right : S.OmegaSequence (left.limitState S))


/-- A legal finite state carrying one left approximation and one right prefix,
without prematurely importing unborn cells of the intermediate omega limit. -/
structure mw17Literal_Cursor where
  state : S.State
  leftIndex : ℕ
  rightIndex : ℕ
  balanced : rightIndex ≤ leftIndex
  raw_eq : state.1 = Configuration.baseOverlay (left.limitRaw S)
    (left.state leftIndex).1 (right.state rightIndex).1

def mw17Literal_Cursor_equiv :
    Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor S left right ≃
        Tile.ATAM.System.OmegaDovetail.Cursor S left right where
  toFun x := ⟨x.state, x.leftIndex, x.rightIndex, x.balanced, x.raw_eq⟩
  invFun x := ⟨x.state, x.leftIndex, x.rightIndex, x.balanced, x.raw_eq⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.ATAM.System.OmegaDovetail

namespace MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor
            ``Tile.ATAM.System.OmegaDovetail.Cursor

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor with
            Tile.ATAM.System.OmegaDovetail.Cursor) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.mk.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor.mk.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor with
            Tile.ATAM.System.OmegaDovetail.Cursor) := rfl

theorem literal_field_state_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.state.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor.state.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor with
            Tile.ATAM.System.OmegaDovetail.Cursor) := rfl

theorem literal_field_leftIndex_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.leftIndex.{receipt_u0}) =
      (literal_record_type%
          @Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor.leftIndex.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor with
            Tile.ATAM.System.OmegaDovetail.Cursor) := rfl

theorem literal_field_rightIndex_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.rightIndex.{receipt_u0}) =
      (literal_record_type%
          @Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor.rightIndex.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor with
            Tile.ATAM.System.OmegaDovetail.Cursor) := rfl

theorem literal_field_balanced_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.balanced.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor.balanced.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor with
            Tile.ATAM.System.OmegaDovetail.Cursor) := rfl

theorem literal_field_raw_eq_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Cursor.raw_eq.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor.raw_eq.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor with
            Tile.ATAM.System.OmegaDovetail.Cursor) := rfl

end MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor

#print axioms MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor.literal_carrier_type
#print axioms MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor.literal_constructor_type
#print axioms MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor.literal_field_state_type
#print axioms
    MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor.literal_field_leftIndex_type
#print axioms
    MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor.literal_field_rightIndex_type
#print axioms
    MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor.literal_field_balanced_type
#print axioms MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Cursor.literal_field_raw_eq_type
#print axioms Tile.ATAM.System.OmegaDovetail.mw17Literal_Cursor_equiv
