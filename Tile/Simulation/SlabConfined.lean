/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.OrientedLaunchSplit

/-!
# Confinement to the slab makes the geometric half free

Root 1709 split the launch field's second half into `LaunchOnSlice`, that a
launch tile's macroblock is in the range of the slice embedding, and
`LaunchBlockDecodes`, that it decodes.  The first is geometry and the second is
chronology, and only the second should cost anything.

For the paper's planar slice it costs nothing at all, provided the construction
stays inside its own slab.  `plane2In3` puts a target coordinate at height zero,
so a macroblock is on the slice exactly when its height index is zero, and a
cell's height index is zero as soon as its height lies between zero and the
block edge.  The paper's supertiles are `c x c x 6` with `c` at least six, so
every cell of the construction has height at most five and the condition holds
with room to spare.

`onSlice_of_slabConfined` is that observation, and it is stated without
mentioning `Launch` at all: under slab confinement *every* occupied cell is in
an on-slice block, so `LaunchOnSlice` follows for any classifier whatsoever.
The obligation a construction actually has to discharge is therefore
`SlabConfined`, a statement about heights and nothing else.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {SimulatorLabel : Type*} [DecidableEq SimulatorLabel]
  {scale : ℕ+} {S : System 3 SimulatorLabel}

/-- **Every occupied cell of every producible state lies in the height slab.**
This is the whole geometric obligation, and it mentions neither the decoder nor
any tile class. -/
def SlabConfined (S : System 3 SimulatorLabel) (scale : ℕ+) : Prop :=
  ∀ before : S.State, S.Producible before →
    ∀ p : Geometry.Position 3, before.1 p ≠ none →
      0 ≤ p 2 ∧ p 2 < Blocks.scaleInt scale

/-- Under slab confinement every occupied cell sits in an on-slice macroblock. -/
theorem onSlice_of_slabConfined (hconfined : SlabConfined S scale)
    {before : S.State} (hproducible : S.Producible before)
    {p : Geometry.Position 3} (hp : before.1 p ≠ none) :
    Blocks.SliceEmbedding.plane2In3.OnSlice (Blocks.blockIndex scale p) := by
  obtain ⟨h0, h1⟩ := hconfined before hproducible p hp
  refine (Blocks.SliceEmbedding.plane2In3_onSlice_iff _).mpr ?_
  change Int.ediv (p 2) (Blocks.scaleInt scale) = 0
  exact Int.ediv_eq_zero_of_lt h0 h1

/-- **Hence the geometric half of the launch field is free**, for every
classifier. -/
theorem launchOnSlice_of_slabConfined (hconfined : SlabConfined S scale)
    (Launch : TileType 3 (GluePort SimulatorLabel) →
      Geometry.Direction 3 → Prop) :
    LaunchOnSlice Blocks.SliceEmbedding.plane2In3 S scale Launch := by
  intro before q tile e hproducible hq _
  exact onSlice_of_slabConfined hconfined hproducible (by rw [hq]; simp)

end Simulation
end Tile

namespace Tile.Simulation
#print axioms SlabConfined
#print axioms onSlice_of_slabConfined
#print axioms launchOnSlice_of_slabConfined
end Tile.Simulation
