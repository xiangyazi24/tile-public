/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.Embedding
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Blocks
section


/-- A distinguished copy of a target lattice inside a simulator lattice.

`targetDim` comes first: `embed` sends target macroblock coordinates to the
simulator grid, while `project` forgets auxiliary simulator coordinates.  Both
maps are additive so scale-aligned translation laws do not require extra
geometric assumptions. -/
@[ext]
structure mw17Literal_SliceEmbedding (targetDim simulatorDim : ℕ) where
  embed : Geometry.Position targetDim →+ Geometry.Position simulatorDim
  project : Geometry.Position simulatorDim →+ Geometry.Position targetDim
  project_embed : Function.LeftInverse project embed

def mw17Literal_SliceEmbedding_equiv (targetDim simulatorDim : ℕ) :
    Tile.Blocks.mw17Literal_SliceEmbedding targetDim simulatorDim ≃
        Tile.Blocks.SliceEmbedding targetDim simulatorDim where
  toFun x := ⟨x.embed, x.project, x.project_embed⟩
  invFun x := ⟨x.embed, x.project, x.project_embed⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Blocks

namespace MW17.Compatibility.Records.Blocks_SliceEmbedding
open MW17.Compatibility
run_cmd assertLiteralRecordMetadata ``Tile.Blocks.mw17Literal_SliceEmbedding
            ``Tile.Blocks.SliceEmbedding

theorem literal_carrier_type :
    (literal_const_type% @Tile.Blocks.SliceEmbedding) =
      (literal_record_type% @Tile.Blocks.mw17Literal_SliceEmbedding
        replacing Tile.Blocks.mw17Literal_SliceEmbedding with Tile.Blocks.SliceEmbedding) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.mk) =
      (literal_record_type% @Tile.Blocks.mw17Literal_SliceEmbedding.mk
        replacing Tile.Blocks.mw17Literal_SliceEmbedding with Tile.Blocks.SliceEmbedding) := rfl

theorem literal_field_embed_type :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.embed) =
      (literal_record_type% @Tile.Blocks.mw17Literal_SliceEmbedding.embed
        replacing Tile.Blocks.mw17Literal_SliceEmbedding with Tile.Blocks.SliceEmbedding) := rfl

theorem literal_field_project_type :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.project) =
      (literal_record_type% @Tile.Blocks.mw17Literal_SliceEmbedding.project
        replacing Tile.Blocks.mw17Literal_SliceEmbedding with Tile.Blocks.SliceEmbedding) := rfl

theorem literal_field_project_embed_type :
    (literal_const_type% @Tile.Blocks.SliceEmbedding.project_embed) =
      (literal_record_type% @Tile.Blocks.mw17Literal_SliceEmbedding.project_embed
        replacing Tile.Blocks.mw17Literal_SliceEmbedding with Tile.Blocks.SliceEmbedding) := rfl

end MW17.Compatibility.Records.Blocks_SliceEmbedding

#print axioms MW17.Compatibility.Records.Blocks_SliceEmbedding.literal_carrier_type
#print axioms MW17.Compatibility.Records.Blocks_SliceEmbedding.literal_constructor_type
#print axioms MW17.Compatibility.Records.Blocks_SliceEmbedding.literal_field_embed_type
#print axioms MW17.Compatibility.Records.Blocks_SliceEmbedding.literal_field_project_type
#print axioms MW17.Compatibility.Records.Blocks_SliceEmbedding.literal_field_project_embed_type
#print axioms Tile.Blocks.mw17Literal_SliceEmbedding_equiv
