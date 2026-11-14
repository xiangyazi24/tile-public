/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.FreshBlockCrossing

@[expose] public section


/-!
# Splitting the boundary obligation into geometry and chronology

`Simulation.CrossingBondedTileDecoded` says: a tile that a fresh macroblock's
first attachment bonded to already sits in a macroblock that decodes.  As one
statement it mixes two unrelated kinds of fact, and a construction proof has to
supply both at once.

The paper's own architecture separates them.  Section 4.2.5 (paper p. 33)
places the tile-selection row before every output-side computation:

> "once the tile-selection row has selected all the bits, we know what tile
> type it simulates"

and only afterwards does the single zig-zag path split:

> "At the point when the information necessary to form a new output superside
> is fully rotated and in position, which may then grow into an input superside
> for an adjacent supertile, then the single path splits into two paths."

So a supertile that has not selected its tile has no branch capable of reaching
a neighbouring region at all.  Two independent statements come out of that.

* **Geometry / stock census.**  Only a launch tile can be the far end of a bond
  that breaks into a fresh macroblock.  Everything else -- probes, counters,
  markers, return paths, selection rows, rotation gadgets -- stays inside its
  own supertile, so it is never the neighbour of a fresh block's first cell.
* **Chronology.**  A launch tile's own macroblock decodes: its presence means
  the tile-selection row of that supertile has already completed.

`LaunchDiscipline` bundles exactly these two, and `crossingBondedTileDecoded`
composes them.  Neither field mentions block arithmetic or the other's subject,
so the two can be discharged independently and by different means: the first by
a census of the tile set, the second by the causal order of one supertile's
single path.

The split is a genuine choice of `Launch`, not a repackaging.  Taking `Launch`
to be everything satisfies `launch_of_fresh` and turns `launch_decoded` into
the false claim that every occupied cell sits in a decoding block; taking it to
be nothing satisfies `launch_decoded` vacuously and makes `launch_of_fresh`
false as soon as anything grows.  A construction has to name the real class.

The seed is not a third case.  A child of the seed bonds to a seed tile, and
the seed's block decodes exactly when `seed_decodes` holds -- the same field the
certificate already demands -- so the seed instance of `launch_decoded` is a
consequence of that field rather than new physics.
-/

set_option autoImplicit false

namespace Tile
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

/-- The two halves of the boundary obligation, carried separately.

`Launch` is the construction's own class of boundary-crossing tiles.  It is a
free parameter: any predicate at all will do, and the two fields say that it is
wide enough to cover every fresh-block bond and narrow enough that its members
are always decoded. -/
structure LaunchDiscipline
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) where
  /-- The construction's boundary-crossing tile class. -/
  Launch : TileType simulatorDim (GluePort SimulatorLabel) → Prop
  /-- **Geometry.**  Nothing but a launch tile is ever the bonded neighbour of a
  cell that first occupies a macroblock. -/
  launch_of_fresh :
    ∀ (before : S.State) (cell neighbour : Geometry.Position simulatorDim)
      (tile neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
      S.Producible before →
      S.CanAttach before cell tile →
      ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
      Geometry.Adjacent cell neighbour →
      before.1 neighbour = some neighbourTile →
      Launch neighbourTile
  /-- **Chronology.**  A launch tile's own macroblock already decodes. -/
  launch_decoded :
    ∀ (before : S.State) (neighbour : Geometry.Position simulatorDim)
      (neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
      S.Producible before →
      before.1 neighbour = some neighbourTile →
      Launch neighbourTile →
      ∃ y : Geometry.Position targetDim,
        slice.embed y = Blocks.blockIndex scale neighbour ∧
          ∃ target, R.decode (Blocks.extract scale before.1 (slice.embed y)) =
            some target

namespace LaunchDiscipline

/-- The two halves compose into the tile-scope obligation. -/
theorem crossingBondedTileDecoded (D : LaunchDiscipline R slice S) :
    CrossingBondedTileDecoded R slice S := by
  intro before cell neighbour tile neighbourTile hproducible hattach hfresh
    hadjacent hvalue
  exact D.launch_decoded before neighbour neighbourTile hproducible hvalue
    (D.launch_of_fresh before cell neighbour tile neighbourTile hproducible
      hattach hfresh hadjacent hvalue)

/-- Hence the fresh-block obligation. -/
theorem freshBlockBacked (D : LaunchDiscipline R slice S)
    (htemperature : 1 ≤ S.temperature) : FreshBlockBacked R slice S :=
  D.crossingBondedTileDecoded.freshBlockBacked htemperature

/-- **Gate D2 from the two halves.**  The clean-mapping clause of Definition
2.1, from a confined seed, a stock census, and one causal ordering fact. -/
theorem mapsCleanly_of_producible (D : LaunchDiscipline R slice S)
    (htemperature : 1 ≤ S.temperature)
    (hseed : R.SupportConfined slice S.seed) :
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1 :=
  mapsCleanly_of_producible_of_crossingBondedTileDecoded htemperature
    D.crossingBondedTileDecoded hseed

end LaunchDiscipline

end Simulation

end Tile

#check Tile.Simulation.LaunchDiscipline
#check Tile.Simulation.LaunchDiscipline.crossingBondedTileDecoded
#check Tile.Simulation.LaunchDiscipline.mapsCleanly_of_producible

#print axioms Tile.Simulation.LaunchDiscipline.crossingBondedTileDecoded
#print axioms Tile.Simulation.LaunchDiscipline.freshBlockBacked
#print axioms Tile.Simulation.LaunchDiscipline.mapsCleanly_of_producible
