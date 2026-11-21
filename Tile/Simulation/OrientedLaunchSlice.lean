/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.OrientedLaunch
import Tile.ATAM.RegionForcedPrefix

/-!
# A launch tile never stands off the slice

`OrientedLaunchDiscipline.launch_decoded` asks for a *target* coordinate `y`
with `slice.embed y = blockIndex scale neighbour`.  That is a stronger demand
than "the block decodes", and the extra content is geometric: the block holding
a launch tile has to be in the range of the slice embedding at all.  For the
paper's planar slice `plane2In3` the range is exactly the blocks of height
zero, so the field silently forbids a launch tile from ever occurring in a
block above or below the simulated plane.

Two consequences are recorded here.

`onSlice_of_launch` is the reading itself: in every producible state, every
occurrence of a launch tile sits in an on-slice block.  It is a design
constraint on any classifier one might propose for a concrete platform, and it
is what makes an overbroad `Launch` fatal rather than merely wasteful -- a
classifier that catches a tile which also occurs off the plane cannot be
completed, no matter how the rest of the construction is arranged.

`isEmpty_of_offSlice_selfBond` turns it into a refutation tool.  A tile that
bonds to a copy of itself can walk in a straight line; if such a walk ever
steps into a macroblock that is both empty and off the slice, then the two
launch fields are jointly unsatisfiable and the construction has no oriented
launch discipline at all.  This is the shape of the argument that rules out
promiscuous platforms: not "the decoder would be wrong" but "the tile leaves
the plane and the classifier has to follow it".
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

namespace OrientedLaunchDiscipline

/-- **Every producible occurrence of a launch tile is on the slice.**  The
witness coordinate `launch_decoded` produces is a target coordinate, so the
block it names is in the range of the embedding by construction. -/
theorem onSlice_of_launch (D : OrientedLaunchDiscipline R slice S)
    {before : S.State} {q : Geometry.Position simulatorDim}
    {tile : TileType simulatorDim (GluePort SimulatorLabel)}
    {e : Geometry.Direction simulatorDim}
    (hproducible : S.Producible before) (hq : before.1 q = some tile)
    (hlaunch : D.Launch tile e) :
    slice.OnSlice (Blocks.blockIndex scale q) := by
  obtain ⟨y, hy, -⟩ := D.launch_decoded before q tile e hproducible hq hlaunch
  exact hy ▸ Blocks.SliceEmbedding.onSlice_embed slice y

/-- Contrapositive: a tile occurring in an off-slice block is not a launch tile
on any face. -/
theorem not_launch_of_offSlice (D : OrientedLaunchDiscipline R slice S)
    {before : S.State} {q : Geometry.Position simulatorDim}
    {tile : TileType simulatorDim (GluePort SimulatorLabel)}
    {e : Geometry.Direction simulatorDim}
    (hproducible : S.Producible before) (hq : before.1 q = some tile)
    (hoff : ¬ slice.OnSlice (Blocks.blockIndex scale q)) :
    ¬ D.Launch tile e :=
  fun hlaunch => hoff (D.onSlice_of_launch hproducible hq hlaunch)

end OrientedLaunchDiscipline

/-- **One self-bond into an empty off-slice macroblock refutes the whole
oriented launch discipline.**

The single attachment does both jobs at once.  Taken as a step *into* the fresh
block it is exactly the antecedent of `launch_of_bond`, so the neighbouring
copy of `tile` is forced into the launch class on the face `e`.  Taken as a
state *after* the step it puts a copy of the same tile, on the same face, in
the fresh block itself -- and that block is off the slice, which
`onSlice_of_launch` forbids.  No choice of classifier escapes, because both
halves are applied to the same pair `(tile, e)`. -/
theorem isEmpty_of_offSlice_selfBond
    {before : S.State} {cell : Geometry.Position simulatorDim}
    {e : Geometry.Direction simulatorDim}
    {tile : TileType simulatorDim (GluePort SimulatorLabel)}
    (hproducible : S.Producible before)
    (hattach : S.CanAttach before cell tile)
    (hfresh : ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell))
    (hbond : 0 < contribution S.glue.interactionLaw before.1 cell tile e)
    (hneighbour : before.1 (Geometry.Position.translate e.step cell) = some tile)
    (hoff : ¬ slice.OnSlice (Blocks.blockIndex scale cell)) :
    IsEmpty (OrientedLaunchDiscipline R slice S) := by
  refine ⟨fun D => ?_⟩
  have hlaunch : D.Launch tile e :=
    D.launch_of_bond before cell e tile tile hproducible hattach hfresh hbond
      hneighbour
  have hafter : S.Producible (S.attachState before cell tile hattach) :=
    producible_attachState hattach hproducible
  have hoccupied : (S.attachState before cell tile hattach).1 cell = some tile := by
    simp [System.attachState_val, Configuration.place]
  exact hoff (D.onSlice_of_launch hafter hoccupied hlaunch)

end Simulation
end Tile

namespace Tile.Simulation
#print axioms OrientedLaunchDiscipline.onSlice_of_launch
#print axioms OrientedLaunchDiscipline.not_launch_of_offSlice
#print axioms isEmpty_of_offSlice_selfBond
end Tile.Simulation
