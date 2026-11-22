/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Representation
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Blocks
section


/-- A valid local macroblock decoder.  Validity quantifies over all finite
contents, not merely contents reached by a particular simulator. -/
structure mw17Literal_Representation (simulatorDim targetDim : ℕ) (scale : ℕ+)
    (simulatorTile targetTile : Type*) where
  decode : Content simulatorDim scale simulatorTile → Option targetTile
  valid : ∀ {small large target},
    Configuration.IsSubconfiguration small large →
      decode small = some target → decode large = some target

def mw17Literal_Representation_equiv (simulatorDim targetDim : ℕ) (scale : ℕ+)
    (simulatorTile targetTile : Type*) :
    Tile.Blocks.mw17Literal_Representation simulatorDim targetDim scale simulatorTile targetTile ≃
        Tile.Blocks.Representation simulatorDim targetDim scale simulatorTile targetTile where
  toFun x := ⟨x.decode, x.valid⟩
  invFun x := ⟨x.decode, x.valid⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Blocks

namespace MW17.Compatibility.Records.Blocks_Representation
open MW17.Compatibility
universe receipt_u0 receipt_u1
run_cmd assertLiteralRecordMetadata ``Tile.Blocks.mw17Literal_Representation
            ``Tile.Blocks.Representation

theorem literal_carrier_type :
    (literal_const_type% @Tile.Blocks.Representation.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_Representation.{receipt_u0, receipt_u1}
        replacing Tile.Blocks.mw17Literal_Representation with Tile.Blocks.Representation) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Blocks.Representation.mk.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_Representation.mk.{receipt_u0, receipt_u1}
        replacing Tile.Blocks.mw17Literal_Representation with Tile.Blocks.Representation) := rfl

theorem literal_field_decode_type :
    (literal_const_type% @Tile.Blocks.Representation.decode.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_Representation.decode.{receipt_u0, receipt_u1}
        replacing Tile.Blocks.mw17Literal_Representation with Tile.Blocks.Representation) := rfl

theorem literal_field_valid_type :
    (literal_const_type% @Tile.Blocks.Representation.valid.{receipt_u0, receipt_u1}) =
      (literal_record_type% @Tile.Blocks.mw17Literal_Representation.valid.{receipt_u0, receipt_u1}
        replacing Tile.Blocks.mw17Literal_Representation with Tile.Blocks.Representation) := rfl

end MW17.Compatibility.Records.Blocks_Representation

#print axioms MW17.Compatibility.Records.Blocks_Representation.literal_carrier_type
#print axioms MW17.Compatibility.Records.Blocks_Representation.literal_constructor_type
#print axioms MW17.Compatibility.Records.Blocks_Representation.literal_field_decode_type
#print axioms MW17.Compatibility.Records.Blocks_Representation.literal_field_valid_type
#print axioms Tile.Blocks.mw17Literal_Representation_equiv
