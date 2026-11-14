/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.BlockLocality

/-! K7 compatibility import and negative-coordinate regression checks. -/

set_option autoImplicit false

namespace Tile
namespace Section4
namespace K7

open ATAM

/-! ## Euclidean negative-coordinate regressions -/

namespace Regression

private def scaleTwo : ℕ+ := ⟨2, by norm_num⟩

private def pos1 (x : ℤ) : Geometry.Position 1 := fun _ => x

private def offZero : Blocks.Offset 1 scaleTwo :=
  fun _ => ⟨0, by norm_num [scaleTwo]⟩

private def offOne : Blocks.Offset 1 scaleTwo :=
  fun _ => ⟨1, by norm_num [scaleTwo]⟩

private theorem negOne_as_cell :
    Blocks.cellOf scaleTwo (pos1 (-1)) offOne = pos1 (-1) := by
  funext i
  norm_num [Blocks.cellOf, Blocks.scaleInt, scaleTwo, pos1, offOne]

private theorem negTwo_as_cell :
    Blocks.cellOf scaleTwo (pos1 (-1)) offZero = pos1 (-2) := by
  funext i
  norm_num [Blocks.cellOf, Blocks.scaleInt, scaleTwo, pos1, offZero]

private theorem negThree_as_cell :
    Blocks.cellOf scaleTwo (pos1 (-2)) offOne = pos1 (-3) := by
  funext i
  norm_num [Blocks.cellOf, Blocks.scaleInt, scaleTwo, pos1, offOne]

/-- At scale two, `-1` lies in block `-1` at offset `1`. -/
example :
    Blocks.blockIndex scaleTwo (pos1 (-1)) = pos1 (-1) := by
  calc
    Blocks.blockIndex scaleTwo (pos1 (-1)) =
        Blocks.blockIndex scaleTwo
          (Blocks.cellOf scaleTwo (pos1 (-1)) offOne) := by
      rw [negOne_as_cell]
    _ = pos1 (-1) :=
      Blocks.blockIndex_cellOf scaleTwo (pos1 (-1)) offOne

example :
    Blocks.offset scaleTwo (pos1 (-1)) = offOne := by
  calc
    Blocks.offset scaleTwo (pos1 (-1)) =
        Blocks.offset scaleTwo
          (Blocks.cellOf scaleTwo (pos1 (-1)) offOne) := by
      rw [negOne_as_cell]
    _ = offOne := Blocks.offset_cellOf scaleTwo (pos1 (-1)) offOne

/-- The negative even boundary belongs to block `-1` at offset `0`. -/
example :
    Blocks.blockIndex scaleTwo (pos1 (-2)) = pos1 (-1) := by
  calc
    Blocks.blockIndex scaleTwo (pos1 (-2)) =
        Blocks.blockIndex scaleTwo
          (Blocks.cellOf scaleTwo (pos1 (-1)) offZero) := by
      rw [negTwo_as_cell]
    _ = pos1 (-1) :=
      Blocks.blockIndex_cellOf scaleTwo (pos1 (-1)) offZero

example :
    Blocks.offset scaleTwo (pos1 (-2)) = offZero := by
  calc
    Blocks.offset scaleTwo (pos1 (-2)) =
        Blocks.offset scaleTwo
          (Blocks.cellOf scaleTwo (pos1 (-1)) offZero) := by
      rw [negTwo_as_cell]
    _ = offZero := Blocks.offset_cellOf scaleTwo (pos1 (-1)) offZero

/-- Going one cell farther negative moves to block `-2`, again at offset `1`. -/
example :
    Blocks.blockIndex scaleTwo (pos1 (-3)) = pos1 (-2) := by
  calc
    Blocks.blockIndex scaleTwo (pos1 (-3)) =
        Blocks.blockIndex scaleTwo
          (Blocks.cellOf scaleTwo (pos1 (-2)) offOne) := by
      rw [negThree_as_cell]
    _ = pos1 (-2) :=
      Blocks.blockIndex_cellOf scaleTwo (pos1 (-2)) offOne

example :
    Blocks.offset scaleTwo (pos1 (-3)) = offOne := by
  calc
    Blocks.offset scaleTwo (pos1 (-3)) =
        Blocks.offset scaleTwo
          (Blocks.cellOf scaleTwo (pos1 (-2)) offOne) := by
      rw [negThree_as_cell]
    _ = offOne := Blocks.offset_cellOf scaleTwo (pos1 (-2)) offOne

end Regression

/-! ## Focused public-surface checks -/

#check Blocks.cellOf_address
#check Blocks.blockIndex_cellOf
#check Blocks.extract_place_of_blockIndex_ne
#check Blocks.SliceEmbedding.embed_injective
#check System.OneStepEvent.position
#check System.OneStepEvent.tile
#check System.OneStepEvent.canAttach
#check System.OneStepEvent.after_eq

#check extract_place_owner
#check represented_place_of_blockIndex_ne
#check represented_place_changed_blockIndex
#check represented_place_changes_at_most_one
#check represented_place_stutter_of_block_offSlice
#check ownerBlock
#check event_after_raw_eq_place
#check extract_ownerBlock
#check extract_off_ownerBlock
#check represented_off_ownerBlock
#check changed_represented_maps_to_ownerBlock
#check oneStepEvent_changes_at_most_one_represented_coordinate
#check represented_stutter_of_ownerBlock_offSlice

end K7
end Section4
end Tile
