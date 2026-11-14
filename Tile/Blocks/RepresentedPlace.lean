/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.Representation

@[expose] public section


/-!
# What one placement can do to a decoding

The soundness obligation a construction owes is that every single simulator
placement either leaves the decoded target configuration alone or advances it
by exactly one legal target step.  Half of that is not about the construction
at all, and this module proves the half that is not.

A placement touches one cell, and a decoder reads each target position from its
own macroblock, so at most the one block containing that cell can change.  And
if the cell was vacant, the new content extends the old, so validity forbids a
decoded value from changing: it can only appear where there was none.

Together: `represented_place_cases` says that at every target position the
decoding is either untouched or was undefined and belongs to the one block
being written.  A construction is therefore never obliged to argue about
distant blocks or about a decoded tile changing its mind, only about the block
it just wrote in.

Everything here holds for an arbitrary valid representation, so it serves a
traced decoder exactly as it serves a commit-pattern one.
-/
namespace Tile
namespace Blocks
namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
  (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
  (slice : SliceEmbedding targetDim simulatorDim)
  (c : Configuration (Geometry.Position simulatorDim) simulatorTile)
  (p : Geometry.Position simulatorDim) (t : simulatorTile)

/-- **A placement outside a block leaves that block's decoding alone.** -/
theorem represented_place_of_block_ne (y : Geometry.Position targetDim)
    (hne : blockIndex scale p ≠ slice.embed y) :
    R.represented slice (c.place p t) y = R.represented slice c y := by
  rw [represented_apply, represented_apply,
    extract_place_of_blockIndex_ne scale c p t (slice.embed y) hne]

variable {c p t}

/-- Filling a vacant cell extends the block content it lands in. -/
theorem extract_place_isSub (hvac : c p = none) (y : Geometry.Position targetDim) :
    Configuration.IsSubconfiguration (extract scale c (slice.embed y))
      (extract scale (c.place p t) (slice.embed y)) := by
  intro off a ha
  rw [extract_apply] at ha ⊢
  have hcell : cellOf scale (slice.embed y) off ≠ p := by
    intro h
    rw [h, hvac] at ha
    exact absurd ha (by simp)
  rw [Configuration.place_of_ne c t hcell]
  exact ha

/-- **A decoded value never changes when a vacant cell is filled.** -/
theorem represented_place_mono (hvac : c p = none) (y : Geometry.Position targetDim)
    {u : targetTile} (h : R.represented slice c y = some u) :
    R.represented slice (c.place p t) y = some u := by
  rw [represented_apply] at h ⊢
  exact R.valid (extract_place_isSub slice hvac y) h

/-- **The whole local content of one placement.**  At every target position the
decoding is either untouched, or it was undefined and that position's block is
the one being written. -/
theorem represented_place_cases (hvac : c p = none) (y : Geometry.Position targetDim) :
    R.represented slice (c.place p t) y = R.represented slice c y ∨
      (R.represented slice c y = none ∧ blockIndex scale p = slice.embed y) := by
  by_cases hblock : blockIndex scale p = slice.embed y
  · cases hdec : R.represented slice c y with
    | none => exact Or.inr ⟨rfl, hblock⟩
    | some u =>
        left
        rw [R.represented_place_mono slice hvac y hdec]
  · exact Or.inl (R.represented_place_of_block_ne slice c p t y hblock)

/-- The decoded configuration only ever grows. -/
theorem represented_place_isSub (hvac : c p = none) :
    Configuration.IsSubconfiguration (R.represented slice c)
      (R.represented slice (c.place p t)) :=
  fun y _ h => R.represented_place_mono slice hvac y h

/-- **Only one target position can change**, and if it does it was undefined. -/
theorem represented_place_eq_of_ne_block (hvac : c p = none)
    {y : Geometry.Position targetDim} (hne : blockIndex scale p ≠ slice.embed y) :
    R.represented slice (c.place p t) y = R.represented slice c y :=
  R.represented_place_of_block_ne slice c p t y hne

end Representation
end Blocks
end Tile

namespace Tile.Blocks.Representation
#print axioms represented_place_of_block_ne
#print axioms extract_place_isSub
#print axioms represented_place_mono
#print axioms represented_place_cases
#print axioms represented_place_isSub
end Tile.Blocks.Representation
