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


/-- A genuine one-step cursor transition, together with exact cursor motion. -/
structure mw17Literal_Successor (cursor : Cursor S left right) where
  next : Cursor S left right
  step : S.OneStep cursor.state next.state
  index_cases :
    (next.leftIndex = cursor.leftIndex + 1 ∧
      next.rightIndex = cursor.rightIndex) ∨
    (next.leftIndex = cursor.leftIndex ∧
      next.rightIndex = cursor.rightIndex + 1 ∧
      cursor.rightIndex < cursor.leftIndex)

def mw17Literal_Successor_equiv (cursor : Cursor S left right) :
    Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor S left right cursor ≃
        Tile.ATAM.System.OmegaDovetail.Successor S left right cursor where
  toFun x := ⟨x.next, x.step, x.index_cases⟩
  invFun x := ⟨x.next, x.step, x.index_cases⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.ATAM.System.OmegaDovetail

namespace MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Successor
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor
            ``Tile.ATAM.System.OmegaDovetail.Successor

theorem literal_carrier_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Successor.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor with
            Tile.ATAM.System.OmegaDovetail.Successor) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Successor.mk.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor.mk.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor with
            Tile.ATAM.System.OmegaDovetail.Successor) := rfl

theorem literal_field_next_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Successor.next.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor.next.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor with
            Tile.ATAM.System.OmegaDovetail.Successor) := rfl

theorem literal_field_step_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Successor.step.{receipt_u0}) =
      (literal_record_type% @Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor.step.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor with
            Tile.ATAM.System.OmegaDovetail.Successor) := rfl

theorem literal_field_index_cases_type :
    (literal_const_type% @Tile.ATAM.System.OmegaDovetail.Successor.index_cases.{receipt_u0}) =
      (literal_record_type%
          @Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor.index_cases.{receipt_u0}
        replacing Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor with
            Tile.ATAM.System.OmegaDovetail.Successor) := rfl

end MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Successor

#print axioms MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Successor.literal_carrier_type
#print axioms
    MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Successor.literal_constructor_type
#print axioms MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Successor.literal_field_next_type
#print axioms MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Successor.literal_field_step_type
#print axioms
    MW17.Compatibility.Records.ATAM_System_OmegaDovetail_Successor.literal_field_index_cases_type
#print axioms Tile.ATAM.System.OmegaDovetail.mw17Literal_Successor_equiv
