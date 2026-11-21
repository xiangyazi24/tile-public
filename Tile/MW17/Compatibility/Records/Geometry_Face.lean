/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Face
import Tile.MW17.Compatibility.LiteralRecords

set_option autoImplicit false

/-! Literal 7b record clone and genuine transport.
Only the declaration/self identifiers are fresh; Type* and contexts are literal. -/

namespace Tile.Geometry
section


/-- An oriented face of a grid cell: its owning cell and outward direction. -/
@[ext]
structure mw17Literal_Face (d : ℕ) where
  cell : Position d
  direction : Direction d
  deriving DecidableEq

def mw17Literal_Face_equiv (d : ℕ) :
    Tile.Geometry.mw17Literal_Face d ≃ Tile.Geometry.Face d where
  toFun x := ⟨x.cell, x.direction⟩
  invFun x := ⟨x.cell, x.direction⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

end
end Tile.Geometry

namespace MW17.Compatibility.Records.Geometry_Face
open MW17.Compatibility
run_cmd assertLiteralRecordMetadata ``Tile.Geometry.mw17Literal_Face ``Tile.Geometry.Face

theorem literal_carrier_type :
    (literal_const_type% @Tile.Geometry.Face) =
      (literal_record_type% @Tile.Geometry.mw17Literal_Face
        replacing Tile.Geometry.mw17Literal_Face with Tile.Geometry.Face) := rfl

theorem literal_constructor_type :
    (literal_const_type% @Tile.Geometry.Face.mk) =
      (literal_record_type% @Tile.Geometry.mw17Literal_Face.mk
        replacing Tile.Geometry.mw17Literal_Face with Tile.Geometry.Face) := rfl

theorem literal_field_cell_type :
    (literal_const_type% @Tile.Geometry.Face.cell) =
      (literal_record_type% @Tile.Geometry.mw17Literal_Face.cell
        replacing Tile.Geometry.mw17Literal_Face with Tile.Geometry.Face) := rfl

theorem literal_field_direction_type :
    (literal_const_type% @Tile.Geometry.Face.direction) =
      (literal_record_type% @Tile.Geometry.mw17Literal_Face.direction
        replacing Tile.Geometry.mw17Literal_Face with Tile.Geometry.Face) := rfl

end MW17.Compatibility.Records.Geometry_Face

#print axioms MW17.Compatibility.Records.Geometry_Face.literal_carrier_type
#print axioms MW17.Compatibility.Records.Geometry_Face.literal_constructor_type
#print axioms MW17.Compatibility.Records.Geometry_Face.literal_field_cell_type
#print axioms MW17.Compatibility.Records.Geometry_Face.literal_field_direction_type
#print axioms Tile.Geometry.mw17Literal_Face_equiv
