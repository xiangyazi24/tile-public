/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitFamily
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Blocks
section
set_option autoImplicit false


/-- A finite family of physical layouts for one common semantic code.

`cross_layout_id_unique` is the essential all-content obligation.  It rules
out hybrid raw contents that would commit two layouts to distinct identifiers;
reachable-state chronology alone would be too weak for representation
monotonicity.  No injectivity is required of `targetOf`: identifier uniqueness
already fixes the decoded target, and omitting that redundant field keeps the
executable family independent of semantic target-code validity proofs. -/
structure mw17Literal_CommitFamily
    (Layout : Type*) [Fintype Layout] [DecidableEq Layout]
    (simulatorDim : ℕ) (scale : ℕ+)
    (SimulatorTile TargetTile : Type*) [DecidableEq SimulatorTile] where
  targetCount : ℕ
  width : ℕ
  targetOf : Fin targetCount → TargetTile
  code : Fin targetCount → Fin width → Bool
  code_injective : Function.Injective code
  /-- Layout-specific partial physical word. `none` means that this identifier
  imposes no occupancy requirement at that bit cell. -/
  requiredBit : Layout → Fin targetCount → Fin width → Option Bool
  /-- Finite compatibility gate between one physical layout and semantic id. -/
  pairAllowed : Layout → Fin targetCount → Bool
  layout : Layout → CommitLayout simulatorDim scale SimulatorTile width
  layouts : List Layout
  layout_mem : ∀ l, l ∈ layouts
  cross_layout_id_unique :
    ∀ (content : Content simulatorDim scale SimulatorTile)
      (left right : Layout) (a b : Fin targetCount),
      (∃ sealValue, sealValue ∈ (layout left).sealTiles ∧
        content (layout left).sealCell = some sealValue) →
      pairAllowed left a = true →
      (∀ i bit, requiredBit left a i = some bit →
        content ((layout left).bitCell i) =
          some ((layout left).bitTile bit)) →
      (∃ sealValue, sealValue ∈ (layout right).sealTiles ∧
        content (layout right).sealCell = some sealValue) →
      pairAllowed right b = true →
      (∀ i bit, requiredBit right b i = some bit →
        content ((layout right).bitCell i) =
          some ((layout right).bitTile bit)) →
      a = b

def mw17Literal_CommitFamily_equiv
    (Layout : Type*) [Fintype Layout] [DecidableEq Layout]
    (simulatorDim : ℕ) (scale : ℕ+)
    (SimulatorTile TargetTile : Type*) [DecidableEq SimulatorTile] :
    Tile.Blocks.mw17Literal_CommitFamily Layout simulatorDim scale SimulatorTile TargetTile ≃
        Tile.Blocks.CommitFamily Layout simulatorDim scale SimulatorTile TargetTile where
  toFun x := ⟨x.targetCount, x.width, x.targetOf, x.code, x.code_injective, x.requiredBit,
      x.pairAllowed, x.layout, x.layouts, x.layout_mem, x.cross_layout_id_unique⟩
  invFun x := ⟨x.targetCount, x.width, x.targetOf, x.code, x.code_injective, x.requiredBit,
      x.pairAllowed, x.layout, x.layouts, x.layout_mem, x.cross_layout_id_unique⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Blocks

namespace MW17.Compatibility.Records.Blocks_CommitFamily
open MW17.Compatibility
universe receipt_u0 receipt_u1 receipt_u2
run_cmd assertLiteralRecordMetadata ``Tile.Blocks.mw17Literal_CommitFamily
            ``Tile.Blocks.CommitFamily

theorem literal_carrier_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.{receipt_u0, receipt_u1, receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.{receipt_u0, receipt_u1,
                              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.mk.{receipt_u0, receipt_u1, receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.mk.{receipt_u0, receipt_u1,
                              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_targetCount_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.targetCount.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.targetCount.{receipt_u0,
                              receipt_u1, receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_width_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.width.{receipt_u0, receipt_u1, receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.width.{receipt_u0, receipt_u1,
                              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_targetOf_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.targetOf.{receipt_u0, receipt_u1, receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.targetOf.{receipt_u0, receipt_u1,
                              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_code_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.code.{receipt_u0, receipt_u1, receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.code.{receipt_u0, receipt_u1,
                              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_code_injective_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.code_injective.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.code_injective.{receipt_u0,
                              receipt_u1, receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_requiredBit_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.requiredBit.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.requiredBit.{receipt_u0,
                              receipt_u1, receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_pairAllowed_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.pairAllowed.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.pairAllowed.{receipt_u0,
                              receipt_u1, receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_layout_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.layout.{receipt_u0, receipt_u1, receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.layout.{receipt_u0, receipt_u1,
                              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_layouts_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.layouts.{receipt_u0, receipt_u1, receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.layouts.{receipt_u0, receipt_u1,
                              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_layout_mem_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.layout_mem.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitFamily.layout_mem.{receipt_u0,
                              receipt_u1, receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

theorem literal_field_cross_layout_id_unique_type :
    (literal_const_type% @Tile.Blocks.CommitFamily.cross_layout_id_unique.{receipt_u0, receipt_u1,
                            receipt_u2}) =
      (literal_record_type%
          @Tile.Blocks.mw17Literal_CommitFamily.cross_layout_id_unique.{receipt_u0, receipt_u1,
              receipt_u2}
        replacing Tile.Blocks.mw17Literal_CommitFamily with Tile.Blocks.CommitFamily) := rfl

end MW17.Compatibility.Records.Blocks_CommitFamily

#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_carrier_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_constructor_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_targetCount_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_width_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_targetOf_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_code_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_code_injective_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_requiredBit_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_pairAllowed_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_layout_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_layouts_type
#print axioms MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_layout_mem_type
#print axioms
    MW17.Compatibility.Records.Blocks_CommitFamily.literal_field_cross_layout_id_unique_type
#print axioms Tile.Blocks.mw17Literal_CommitFamily_equiv
