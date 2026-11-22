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


/-- The physical cells, Boolean role pair, and exact accepted seal inventory
for one layout.  Keeping the bit roles inside the layout permits physically
disjoint root and runtime alphabets while preserving positive, monotone
occupancy certificates.  A seal may deliberately reuse a bit cell and tile:
for a self-delimiting code, the endpoint receipt is itself the permanent seal. -/
structure mw17Literal_CommitLayout
    (simulatorDim : ℕ) (scale : ℕ+) (SimulatorTile : Type*)
    [DecidableEq SimulatorTile] (width : ℕ) where
  bitCell : Fin width → Offset simulatorDim scale
  bitCell_injective : Function.Injective bitCell
  bitTile : Bool → SimulatorTile
  bitTile_injective : Function.Injective bitTile
  sealCell : Offset simulatorDim scale
  sealTiles : Finset SimulatorTile
  sealTiles_nonempty : sealTiles.Nonempty

def mw17Literal_CommitLayout_equiv
    (simulatorDim : ℕ) (scale : ℕ+) (SimulatorTile : Type*)
    [DecidableEq SimulatorTile] (width : ℕ) :
    Tile.Blocks.mw17Literal_CommitLayout simulatorDim scale SimulatorTile width ≃
        Tile.Blocks.CommitLayout simulatorDim scale SimulatorTile width where
  toFun x := ⟨x.bitCell, x.bitCell_injective, x.bitTile, x.bitTile_injective, x.sealCell,
      x.sealTiles, x.sealTiles_nonempty⟩
  invFun x := ⟨x.bitCell, x.bitCell_injective, x.bitTile, x.bitTile_injective, x.sealCell,
      x.sealTiles, x.sealTiles_nonempty⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Blocks

namespace MW17.Compatibility.Records.Blocks_CommitLayout
open MW17.Compatibility
universe receipt_u0
run_cmd assertLiteralRecordMetadata ``Tile.Blocks.mw17Literal_CommitLayout
            ``Tile.Blocks.CommitLayout

theorem literal_carrier_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.mk.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.mk.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_field_bitCell_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.bitCell.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.bitCell.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_field_bitCell_injective_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.bitCell_injective.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.bitCell_injective.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_field_bitTile_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.bitTile.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.bitTile.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_field_bitTile_injective_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.bitTile_injective.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.bitTile_injective.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_field_sealCell_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.sealCell.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.sealCell.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_field_sealTiles_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.sealTiles.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.sealTiles.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

theorem literal_field_sealTiles_nonempty_type :
    (literal_const_type% @Tile.Blocks.CommitLayout.sealTiles_nonempty.{receipt_u0}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_CommitLayout.sealTiles_nonempty.{receipt_u0}
        replacing Tile.Blocks.mw17Literal_CommitLayout with Tile.Blocks.CommitLayout) := rfl

end MW17.Compatibility.Records.Blocks_CommitLayout

#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_carrier_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_constructor_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_field_bitCell_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_field_bitCell_injective_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_field_bitTile_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_field_bitTile_injective_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_field_sealCell_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_field_sealTiles_type
#print axioms MW17.Compatibility.Records.Blocks_CommitLayout.literal_field_sealTiles_nonempty_type
#print axioms Tile.Blocks.mw17Literal_CommitLayout_equiv
