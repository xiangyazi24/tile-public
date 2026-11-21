/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.FullyDecodedFrontier

@[expose] public section


/-!
# The normal form, corrected against the seed the project actually builds

Root 1666 chose `Blocks.Representation.FullyDecoded` -- every occupied
macroblock decodes -- as the macrostep normal form.  That choice is refuted by
this repository's own seed.

`Tile/Construction/Seed/Supertile.lean` places the seed's four written
superside bands at frame depth `-1`, and says so in its own words: "Band cells
have a coordinate equal to `-1` or `2 * mid + 1`, which is exactly the statement
that they lie in a neighbouring block."  So the compiled seed occupies five
macroblocks: the origin, which decodes, and four neighbours which hold band
material and no centre tile, hence decode to nothing.  No producible state of
that system is ever fully decoded, and `seed_quiescent` is unsatisfiable.

The repair is not to weaken the normal form vaguely but to ask for the property
that was actually doing the work.  What the certificate needs is that no
macroblock has *decided its race* while still decoding to empty: the paper makes
centre claims permanent (Section 4.2.3), so a block whose centre is claimed but
whose selection row is unfinished has silently committed to one parent while
decoding to empty, and such a state must not be a representative.

`AnchorDecoded` says exactly that, with the anchor cell standing for the centre:

> every macroblock whose anchor cell is occupied decodes.

It keeps all three properties that made the earlier choice attractive.  Both
halves are monotone, so it survives increasing unions with no side condition.
Its branch-neutrality reading is the one the construction needs: a target cell
that does not decode has a *vacant anchor*, so no race has been decided there --
while the block may perfectly well already hold the input superside its parent
built for it, which is what the child needs in order to grow at all.  And the
seed satisfies it: `Tile.Construction.Seed.CompilerC7.seedPos_ne_other_centre` says only the seed
block's centre cell is occupied.

That last point is where the earlier choice went wrong in substance and not only
in strength.  `FullyDecoded` handed a construction an *empty* macroblock to grow
into.  The construction never has one: the parent's launch put a band there
first.  A premise that cannot hold is worse than a premise that is merely
strong.
-/

set_option autoImplicit false

namespace Tile
namespace Blocks
namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Every macroblock whose anchor cell is occupied decodes. -/
def AnchorDecoded
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (anchor : Offset simulatorDim scale)
    (cfg : Configuration (Geometry.Position simulatorDim) simulatorTile) : Prop :=
  ∀ y : Geometry.Position targetDim,
    cfg (cellOf scale (slice.embed y) anchor) ≠ none →
      R.represented slice cfg y ≠ none

variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {anchor : Offset simulatorDim scale}
  {cfg : Configuration (Geometry.Position simulatorDim) simulatorTile}

/-- **Branch neutrality.**  A target cell that does not decode has a vacant
anchor, so nothing has been decided there.  The rest of its macroblock may be
occupied -- by the input superside its parent built, for instance. -/
theorem AnchorDecoded.vacant_anchor_of_not_represented
    (h : R.AnchorDecoded slice anchor cfg) {y : Geometry.Position targetDim}
    (hy : R.represented slice cfg y = none) :
    cfg (cellOf scale (slice.embed y) anchor) = none := by
  by_contra hne
  exact h y hne hy

/-- The same, read at the block content. -/
theorem AnchorDecoded.extract_anchor_of_not_represented
    (h : R.AnchorDecoded slice anchor cfg) {y : Geometry.Position targetDim}
    (hy : R.represented slice cfg y = none) :
    extract scale cfg (slice.embed y) anchor = none :=
  h.vacant_anchor_of_not_represented hy

/-- **The normal form survives an increasing union.**  Both halves are monotone:
an anchor occupied in the limit is occupied at a finite stage, and a decoded
block stays decoded. -/
theorem anchorDecoded_limit
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (anchor : Offset simulatorDim scale)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (hstage : ∀ n, R.AnchorDecoded slice anchor (chain.state n)) :
    R.AnchorDecoded slice anchor chain.limit := by
  intro y hoccupied
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hoccupied
  obtain ⟨n, hn⟩ := (Configuration.OmegaChain.limit_eq_some_iff chain _ t).mp ht
  have hstageNe : chain.state n (cellOf scale (slice.embed y) anchor) ≠ none := by
    rw [hn]; exact Option.some_ne_none t
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (hstage n y hstageNe)
  have := R.represented_mono slice (chain.stage_le_limit n) y u hu
  rw [this]
  exact Option.some_ne_none u

/-- Full decoding is the stronger normal form. -/
theorem FullyDecoded.anchorDecoded (h : R.FullyDecoded slice cfg)
    (anchor : Offset simulatorDim scale) :
    R.AnchorDecoded slice anchor cfg := by
  intro y hoccupied
  have hblock : OccupiedBlock scale cfg (slice.embed y) :=
    (occupiedBlock_iff_exists_physical cfg (slice.embed y)).mpr
      ⟨cellOf scale (slice.embed y) anchor,
        (mem_cells_iff scale (slice.embed y) _).mpr
          (blockIndex_cellOf scale (slice.embed y) anchor),
        hoccupied⟩
  obtain ⟨y', hy', hmem⟩ := h (slice.embed y) hblock
  rw [slice.embed_injective hy'] at hmem
  exact hmem

/-- A configuration in which only one macroblock's anchor is occupied, and that
block decodes, is a normal form.  This is the shape the compiled seed has. -/
theorem anchorDecoded_of_single_anchor
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (anchor : Offset simulatorDim scale)
    (cfg : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (y₀ : Geometry.Position targetDim)
    (honly : ∀ y : Geometry.Position targetDim, y ≠ y₀ →
      cfg (cellOf scale (slice.embed y) anchor) = none)
    (hdecodes : R.represented slice cfg y₀ ≠ none) :
    R.AnchorDecoded slice anchor cfg := by
  intro y hoccupied
  by_cases hy : y = y₀
  · rw [hy]; exact hdecodes
  · exact absurd (honly y hy) hoccupied

end Representation
end Blocks
end Tile

namespace Tile.Blocks.Representation
#check AnchorDecoded
#check AnchorDecoded.vacant_anchor_of_not_represented
#check anchorDecoded_limit
#check FullyDecoded.anchorDecoded
#check anchorDecoded_of_single_anchor

#print axioms AnchorDecoded
#print axioms AnchorDecoded.vacant_anchor_of_not_represented
#print axioms anchorDecoded_limit
#print axioms FullyDecoded.anchorDecoded
#print axioms anchorDecoded_of_single_anchor
end Tile.Blocks.Representation
