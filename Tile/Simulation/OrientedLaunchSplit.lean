/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.OrientedLaunchSlice

/-!
# The launch field's second half splits, exactly

`OrientedLaunchDiscipline.launch_decoded` asks for a *target* coordinate `y`
with `slice.embed y = blockIndex scale neighbour` together with a decoding of
that block.  Those are two demands of different kinds welded into one
existential: a **geometric** one, that the block holding a launch tile is in the
range of the slice embedding at all, and a **chronological** one, that the block
decodes.

This file separates them and proves the separation is lossless.
`launchDecoded_iff_onSlice_and_decoded` is an iff, so nothing is strengthened
and nothing is dropped; the forward direction is root 1706's
`onSlice_of_launch` for the geometric half and a projection for the other.

Why bother.  The two halves are discharged by completely different arguments in
a concrete construction.  The geometric half is confinement -- for the paper's
platform a supertile lives in `z` between `0` and `5` while a block edge is at
least six, so every occupied cell sits in a block of height index zero and the
half is free.  The chronological half is the real content: a launch tile stands
where it stands only after its own block has committed.  Welding them together
forces whoever proves the field to carry block arithmetic through the causal
argument; split, the causal argument never mentions a block index.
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

/-- The geometric half: a launch tile's own macroblock is in the range of the
slice embedding. -/
def LaunchOnSlice
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel)
    (scale : ℕ+)
    (Launch : TileType simulatorDim (GluePort SimulatorLabel) →
      Geometry.Direction simulatorDim → Prop) : Prop :=
  ∀ (before : S.State) (q : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel))
    (e : Geometry.Direction simulatorDim),
    S.Producible before → before.1 q = some tile → Launch tile e →
      slice.OnSlice (Blocks.blockIndex scale q)

/-- The chronological half: a launch tile's own macroblock decodes.  No block
index appears in the conclusion beyond the one the tile sits in. -/
def LaunchBlockDecodes
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (S : System simulatorDim SimulatorLabel)
    (Launch : TileType simulatorDim (GluePort SimulatorLabel) →
      Geometry.Direction simulatorDim → Prop) : Prop :=
  ∀ (before : S.State) (q : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel))
    (e : Geometry.Direction simulatorDim),
    S.Producible before → before.1 q = some tile → Launch tile e →
      ∃ target, R.decode (Blocks.extract scale before.1
        (Blocks.blockIndex scale q)) = some target

/-- **The split is exact.** -/
theorem launchDecoded_iff_onSlice_and_decoded
    (Launch : TileType simulatorDim (GluePort SimulatorLabel) →
      Geometry.Direction simulatorDim → Prop) :
    (∀ (before : S.State) (neighbour : Geometry.Position simulatorDim)
      (neighbourTile : TileType simulatorDim (GluePort SimulatorLabel))
      (e : Geometry.Direction simulatorDim),
      S.Producible before → before.1 neighbour = some neighbourTile →
      Launch neighbourTile e →
        ∃ y : Geometry.Position targetDim,
          slice.embed y = Blocks.blockIndex scale neighbour ∧
            ∃ target, R.decode (Blocks.extract scale before.1 (slice.embed y))
              = some target)
      ↔ (LaunchOnSlice slice S scale Launch ∧ LaunchBlockDecodes R S Launch) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro before q tile e hproducible hq hlaunch
      obtain ⟨y, hy, -⟩ := h before q tile e hproducible hq hlaunch
      exact hy ▸ Blocks.SliceEmbedding.onSlice_embed slice y
    · intro before q tile e hproducible hq hlaunch
      obtain ⟨y, hy, target, htarget⟩ := h before q tile e hproducible hq hlaunch
      exact ⟨target, by rwa [hy] at htarget⟩
  · rintro ⟨honSlice, hdecodes⟩ before neighbour neighbourTile e hproducible hq hlaunch
    have hslice := honSlice before neighbour neighbourTile e hproducible hq hlaunch
    refine ⟨slice.project (Blocks.blockIndex scale neighbour), hslice, ?_⟩
    rw [hslice]
    exact hdecodes before neighbour neighbourTile e hproducible hq hlaunch

/-- **The launch discipline from the split halves.** -/
def orientedLaunchDiscipline_of_split
    (Launch : TileType simulatorDim (GluePort SimulatorLabel) →
      Geometry.Direction simulatorDim → Prop)
    (launch_of_bond :
      ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
        (e : Geometry.Direction simulatorDim)
        (tile neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
        S.Producible before → S.CanAttach before cell tile →
        ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
        0 < contribution S.glue.interactionLaw before.1 cell tile e →
        before.1 (Geometry.Position.translate e.step cell) = some neighbourTile →
        Launch neighbourTile e)
    (honSlice : LaunchOnSlice slice S scale Launch)
    (hdecodes : LaunchBlockDecodes R S Launch) :
    OrientedLaunchDiscipline R slice S where
  Launch := Launch
  launch_of_bond := launch_of_bond
  launch_decoded :=
    (launchDecoded_iff_onSlice_and_decoded (R := R) (slice := slice) (S := S)
      Launch).mpr ⟨honSlice, hdecodes⟩

end Simulation
end Tile

namespace Tile.Simulation
#print axioms LaunchOnSlice
#print axioms LaunchBlockDecodes
#print axioms launchDecoded_iff_onSlice_and_decoded
#print axioms orientedLaunchDiscipline_of_split
end Tile.Simulation
