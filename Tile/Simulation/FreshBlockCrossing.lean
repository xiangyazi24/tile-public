/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CleanConfinement

@[expose] public section


/-!
# Crossing into a fresh macroblock

`Simulation.FreshBlockAdjacentToDecoded` states the commit-before-reach
discipline at *block* scope: when a legal attachment first occupies a
macroblock, some macroblock within one face of it already decodes.  That is the
right shape for the reduction to clean mapping, and it is the wrong shape for
the construction, which knows about tiles and glues and knows nothing about
Euclidean block indices.

This file supplies the missing descent.  Two facts do all the work.

* A legal attachment at temperature at least one has an occupied *physically
  adjacent* cell -- the bond it grew on.  So the fresh block is always entered
  across a real bond, never by spontaneous nucleation.
* Physical adjacency crosses at most one block face, and the bonded neighbour
  cannot lie in the fresh block itself, since the fresh block is unoccupied.
  So the bonded neighbour sits in a genuinely face-adjacent macroblock.

Together they turn the block-scope discipline into
`Simulation.CrossingBondedTileDecoded`: a statement about the *tile* the growth
bonded to.  A construction discharges that by a census of which tiles can carry
an outward bond across a supertile boundary, and what those tiles say about
their own block -- no block arithmetic anywhere in the argument.
-/

set_option autoImplicit false

namespace Tile

namespace Blocks

open ATAM

/-! ## 1. A bonded neighbour of a fresh block lies in another block -/

/-- An occupied cell cannot sit in a macroblock that is unoccupied. -/
theorem blockIndex_ne_of_mem_support_of_fresh
    {d : ℕ} {scale : ℕ+} {tileType : Type*}
    {cfg : Configuration (Geometry.Position d) tileType}
    {cell neighbour : Geometry.Position d}
    (hfresh : ¬ OccupiedBlock scale cfg (blockIndex scale cell))
    (hmem : neighbour ∈ cfg.support) :
    blockIndex scale neighbour ≠ blockIndex scale cell := by
  intro hEq
  exact hfresh ((occupiedBlock_iff_exists_physical cfg (blockIndex scale cell)).mpr
    ⟨neighbour, (mem_cells_iff scale (blockIndex scale cell) neighbour).mpr hEq, hmem⟩)

/-- Growth into a fresh macroblock crosses a block face: the cell it bonded to
lies in a macroblock genuinely adjacent to the fresh one.

This is strictly stronger than the `WithinOneFace` fact the clean-mapping
reduction consumes, and it is the form a tile census needs: the bonded
neighbour is on the far side of a supertile boundary. -/
theorem adjacent_blockIndex_of_fresh
    {d : ℕ} {scale : ℕ+} {tileType : Type*}
    {cfg : Configuration (Geometry.Position d) tileType}
    {cell neighbour : Geometry.Position d}
    (hfresh : ¬ OccupiedBlock scale cfg (blockIndex scale cell))
    (hmem : neighbour ∈ cfg.support)
    (hadjacent : Geometry.Adjacent cell neighbour) :
    Geometry.Adjacent (blockIndex scale cell) (blockIndex scale neighbour) := by
  rcases blockIndex_eq_or_adjacent_of_adjacent scale hadjacent with hEq | hadj
  · exact absurd hEq.symm (blockIndex_ne_of_mem_support_of_fresh hfresh hmem)
  · exact hadj

/-- The same conclusion in the weaker form the reduction consumes. -/
theorem withinOneFace_blockIndex_of_adjacent
    {d : ℕ} {scale : ℕ+}
    {cell neighbour : Geometry.Position d}
    (hadjacent : Geometry.Adjacent cell neighbour) :
    WithinOneFace (blockIndex scale cell) (blockIndex scale neighbour) :=
  blockIndex_eq_or_adjacent_of_adjacent scale hadjacent

end Blocks

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

/-! ## 2. Every legal attachment grew on a bond -/

/-- At temperature at least one, a legal attachment has an occupied physically
adjacent cell.  Nothing nucleates: the placement's strength is a finite sum of
directional contributions, absent neighbours contribute zero, so a positive
total names an occupied neighbour. -/
theorem exists_adjacent_mem_support_of_canAttach
    (htemperature : 1 ≤ S.temperature)
    {before : S.State} {cell : Geometry.Position simulatorDim}
    {tile : TileType simulatorDim (GluePort SimulatorLabel)}
    (hattach : S.CanAttach before cell tile) :
    ∃ neighbour : Geometry.Position simulatorDim,
      Geometry.Adjacent cell neighbour ∧ neighbour ∈ before.1.support := by
  obtain ⟨-, -, hstrength⟩ := hattach
  have hpos : 0 < attachmentStrength S.glue.interactionLaw before.1 cell tile :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans htemperature hstrength)
  obtain ⟨e, he⟩ := (attachmentStrength_pos_iff S.glue.interactionLaw before.1
    cell tile).mp hpos
  refine ⟨Geometry.Position.translate e.step cell, Geometry.Adjacent.of_step _ _, ?_⟩
  rw [Configuration.mem_support]
  intro hnone
  have he' : 0 < contribution S.glue.interactionLaw before.1 cell tile e := he
  simp [contribution, hnone] at he'

/-- The tile the growth bonded to, together with its cell. -/
theorem exists_adjacent_tile_of_canAttach
    (htemperature : 1 ≤ S.temperature)
    {before : S.State} {cell : Geometry.Position simulatorDim}
    {tile : TileType simulatorDim (GluePort SimulatorLabel)}
    (hattach : S.CanAttach before cell tile) :
    ∃ (neighbour : Geometry.Position simulatorDim)
      (neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
      Geometry.Adjacent cell neighbour ∧ before.1 neighbour = some neighbourTile := by
  obtain ⟨neighbour, hadjacent, hmem⟩ :=
    exists_adjacent_mem_support_of_canAttach htemperature hattach
  obtain ⟨neighbourTile, hvalue⟩ :=
    Option.ne_none_iff_exists'.mp ((Configuration.mem_support _ _).mp hmem)
  exact ⟨neighbour, neighbourTile, hadjacent, hvalue⟩

/-! ## 3. The obligation at tile scope -/

/-- **Commit-before-reach, stated about the bonded tile.**

Whenever a legal attachment first occupies a macroblock, every tile it could
have bonded to already sits in a macroblock that decodes.

This is the same discipline as `FreshBlockAdjacentToDecoded`, moved from block
scope to tile scope.  The quantifier ranges over an arbitrary producible
predecessor, an arbitrary legal attachment, and an arbitrary occupied physical
neighbour, so a proof of it is a census of the tile set: which tiles may expose
a bond across a supertile boundary, and what their presence already says about
their own supertile.  No run, schedule, or block arithmetic occurs. -/
def CrossingBondedTileDecoded
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell neighbour : Geometry.Position simulatorDim)
    (tile neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
    S.Producible before →
    S.CanAttach before cell tile →
    ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
    Geometry.Adjacent cell neighbour →
    before.1 neighbour = some neighbourTile →
    ∃ y : Geometry.Position targetDim,
      slice.embed y = Blocks.blockIndex scale neighbour ∧
        ∃ target, R.decode (Blocks.extract scale before.1 (slice.embed y)) =
          some target

/-- The tile-scope discipline implies the block-scope one. -/
theorem CrossingBondedTileDecoded.freshBlockAdjacentToDecoded
    (htemperature : 1 ≤ S.temperature)
    (h : CrossingBondedTileDecoded R slice S) :
    FreshBlockAdjacentToDecoded R slice S := by
  intro before cell tile hproducible hattach hfresh
  obtain ⟨neighbour, neighbourTile, hadjacent, hvalue⟩ :=
    exists_adjacent_tile_of_canAttach htemperature hattach
  obtain ⟨y, hy, target, hdecode⟩ :=
    h before cell neighbour tile neighbourTile hproducible hattach hfresh
      hadjacent hvalue
  refine ⟨y, ?_, target, hdecode⟩
  rw [hy]
  exact Blocks.withinOneFace_blockIndex_of_adjacent hadjacent

/-- The tile-scope discipline discharges the fresh-block obligation. -/
theorem CrossingBondedTileDecoded.freshBlockBacked
    (htemperature : 1 ≤ S.temperature)
    (h : CrossingBondedTileDecoded R slice S) :
    FreshBlockBacked R slice S :=
  (h.freshBlockAdjacentToDecoded htemperature).freshBlockBacked

/-! ## 4. The whole D2 clause from a tile census -/

/-- Every producible state is confined, from a confined seed and one tile-scope
census. -/
theorem supportConfined_of_producible_of_crossingBondedTileDecoded
    (htemperature : 1 ≤ S.temperature)
    (h : CrossingBondedTileDecoded R slice S)
    (hseed : R.SupportConfined slice S.seed)
    (source : S.State) (hsource : S.Producible source) :
    R.SupportConfined slice source.1 :=
  supportConfined_of_producible (h.freshBlockBacked htemperature) hseed source hsource

/-- **Gate D2 from a tile census.**  The clean-mapping clause of Definition 2.1
for an arbitrary aTAM system at temperature at least one, reduced to a confined
seed and a statement about which tiles may bond across a supertile boundary. -/
theorem mapsCleanly_of_producible_of_crossingBondedTileDecoded
    (htemperature : 1 ≤ S.temperature)
    (h : CrossingBondedTileDecoded R slice S)
    (hseed : R.SupportConfined slice S.seed) :
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1 :=
  mapsCleanly_of_producible (h.freshBlockBacked htemperature) hseed

end Simulation

end Tile

#check Tile.Blocks.adjacent_blockIndex_of_fresh
#check Tile.Simulation.exists_adjacent_mem_support_of_canAttach
#check Tile.Simulation.CrossingBondedTileDecoded.freshBlockBacked
#check Tile.Simulation.mapsCleanly_of_producible_of_crossingBondedTileDecoded

#print axioms Tile.Blocks.adjacent_blockIndex_of_fresh
#print axioms Tile.Simulation.exists_adjacent_mem_support_of_canAttach
#print axioms Tile.Simulation.CrossingBondedTileDecoded.freshBlockAdjacentToDecoded
#print axioms Tile.Simulation.mapsCleanly_of_producible_of_crossingBondedTileDecoded
