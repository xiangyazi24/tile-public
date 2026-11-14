/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.FullyDecoded

@[expose] public section


/-!
# Why the fully decoded normal form is branch-neutral

The corrected Definition 2.3 of the paper picks, for each target assembly, a
set of simulator representatives, and the two clauses pull against each other.
Clause (1) wants representatives from which *every* legal target continuation is
still realizable; clause (2) wants them low enough that every simulator state in
the fiber lies above one.  A representative that has already lost a race is
useless for clause (1), and a representative that waits until everything has
finished is too high for clause (2).

`Blocks.Representation.FullyDecoded` sits in exactly the right place, and this
file proves the one fact that says so.

In a fully decoded state, a target cell that does not decode has an **entirely
empty** macroblock.  Not merely an unclaimed centre, not merely an unfinished
supertile: no tile at all.  The argument is two lines -- an occupied block would
have to be decoded, and the slice embedding is injective, so it would be the
cell in question -- but the consequence is the whole reason to choose this
normal form.  Nothing has happened yet at an undecoded target cell, so no race
has been decided there, so no continuation has been excluded.

That is the property the paper's construction needs and never states.  Section
4.2.3 makes centre claims permanent: once one input superside has won, the
others are excluded forever.  So a state in which some block's centre is already
claimed but its selection row has not finished has *silently committed* to one
parent, while still decoding to empty at that cell.  Such a state is a legal
producible assembly and it is not branch neutral.  The fully decoded normal form
excludes it by excluding every occupied undecoded block.
-/

set_option autoImplicit false

namespace Tile
namespace Blocks
namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
  {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}

/-- **An undecoded target cell of a fully decoded state has an empty
macroblock.** -/
theorem FullyDecoded.not_occupiedBlock_of_not_represented
    (h : R.FullyDecoded slice simulator) {y : Geometry.Position targetDim}
    (hy : R.represented slice simulator y = none) :
    ¬ OccupiedBlock scale simulator (slice.embed y) := by
  intro hoccupied
  obtain ⟨y', hy', hmem⟩ := h (slice.embed y) hoccupied
  have : y' = y := slice.embed_injective hy'
  subst this
  exact hmem hy

/-- Contrapositive: an occupied macroblock on the slice of a fully decoded
state decodes at its own target cell. -/
theorem FullyDecoded.represented_ne_none_of_occupiedBlock
    (h : R.FullyDecoded slice simulator) {y : Geometry.Position targetDim}
    (hoccupied : OccupiedBlock scale simulator (slice.embed y)) :
    R.represented slice simulator y ≠ none := by
  intro hy
  exact h.not_occupiedBlock_of_not_represented hy hoccupied

/-- Every physical cell of an undecoded target cell's macroblock is vacant.
This is the form a construction consumes: it names cells, not blocks. -/
theorem FullyDecoded.vacant_of_not_represented
    (h : R.FullyDecoded slice simulator) {y : Geometry.Position targetDim}
    (hy : R.represented slice simulator y = none)
    {cell : Geometry.Position simulatorDim}
    (hcell : blockIndex scale cell = slice.embed y) :
    Configuration.Vacant simulator cell := by
  by_contra hoccupied
  refine h.not_occupiedBlock_of_not_represented hy ?_
  refine (occupiedBlock_iff_exists_physical simulator (slice.embed y)).mpr
    ⟨cell, (mem_cells_iff scale (slice.embed y) cell).mpr hcell, ?_⟩
  exact hoccupied

/-- And so the whole macroblock content is empty.  A decoder therefore reads
nothing at an undecoded cell of a fully decoded state, whatever it reads. -/
theorem FullyDecoded.extract_eq_empty_of_not_represented
    (h : R.FullyDecoded slice simulator) {y : Geometry.Position targetDim}
    (hy : R.represented slice simulator y = none) :
    extract scale simulator (slice.embed y) = fun _ => none := by
  funext r
  exact h.vacant_of_not_represented hy (blockIndex_cellOf scale (slice.embed y) r)

end Representation
end Blocks
end Tile

namespace Tile.Blocks.Representation
#check FullyDecoded.not_occupiedBlock_of_not_represented
#check FullyDecoded.vacant_of_not_represented
#check FullyDecoded.extract_eq_empty_of_not_represented

#print axioms FullyDecoded.not_occupiedBlock_of_not_represented
#print axioms FullyDecoded.represented_ne_none_of_occupiedBlock
#print axioms FullyDecoded.vacant_of_not_represented
#print axioms FullyDecoded.extract_eq_empty_of_not_represented
end Tile.Blocks.Representation
