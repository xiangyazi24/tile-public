/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.Productions
public import Tile.Witness.T18.Envelope

@[expose] public section


/-!
# The clean-mapping endpoint of Figure 7

The drawing's "forbidden row" is a pair of two-column macroblock families.
This file turns the visual endpoint into a direct consequence of clean
mapping.  A slice embedding is accompanied by the precise metric property the
argument uses: face-nearness of two embedded target blocks reflects back to
face-nearness in the target grid.
-/

namespace Tile
namespace Negative

open ATAM
open Witness.T18

/-- The only geometric property of a target slice needed by the clean replay
endpoint.  It is deliberately separate from additive/retraction structure:
an arbitrary additive embedding need not preserve the grid's unit metric. -/
def ReflectsFaceNeighborhood {targetDim simulatorDim : ℕ}
    (slice : Blocks.SliceEmbedding targetDim simulatorDim) : Prop :=
  ∀ p q,
    Blocks.WithinOneFace (slice.embed p) (slice.embed q) →
      Blocks.WithinOneFace p q

@[simp]
theorem sameDimension_reflectsFaceNeighborhood (d : ℕ) :
    ReflectsFaceNeighborhood (Blocks.SliceEmbedding.sameDimension d) := by
  intro p q hnear
  simpa using hnear

private theorem embed_ne_origin
    {targetDim simulatorDim : ℕ}
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    {p : Geometry.Position targetDim}
    (hp : p ≠ Geometry.Position.origin) :
    slice.embed p ≠ Geometry.Position.origin := by
  intro heq
  apply hp
  apply slice.embed_injective
  calc
    slice.embed p = Geometry.Position.origin := heq
    _ = slice.embed Geometry.Position.origin := by
      exact slice.embed.map_zero.symm

/-- A clean simulator configuration whose represented image is a fixed
unequal-arm prefix cannot occupy any canonical macroblock in the two Figure-7
exit families.  This is Definition 2.1(3), with the origin exception and the
full same-or-face-neighbor test discharged explicitly. -/
theorem not_occupied_exitBlock_of_mapsCleanly
    {simulatorDim : ℕ} {scale : ℕ+} {SimulatorLabel : Type*}
    (R : Blocks.Representation simulatorDim 2 scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType 2 (GluePort Glue)))
    (slice : Blocks.SliceEmbedding 2 simulatorDim)
    (hreflect : ReflectsFaceNeighborhood slice)
    (simulator : RawAssembly simulatorDim (GluePort SimulatorLabel))
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented slice simulator = shapeAssembly shape)
    (hclean : R.MapsCleanly slice simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2}
    (hexit : upperExitFamily bottom p ∨ lowerExitFamily top p) :
    ¬Blocks.OccupiedBlock scale simulator (slice.embed p) := by
  have hcleanShape : Blocks.MapsCleanlyTo scale slice simulator
      (shapeAssembly shape) := by
    unfold Blocks.Representation.MapsCleanly at hclean
    simpa only [hrepresented] using hclean
  have hpTarget : p ≠ Geometry.Position.origin := by
    rcases hexit with hupper | hlower
    · exact upperExitFamily_ne_origin hmargin hupper
    · exact lowerExitFamily_ne_origin hmargin hgap hlower
  apply hcleanShape.not_occupiedBlock_of_forall_not_withinOneFace
    (embed_ne_origin slice hpTarget)
  intro q hq hnear
  exact hshape.no_target_neighbor_exitFamily hmargin hgap hexit q hq
    (hreflect p q hnear)

/-- Direct first-flagpole companion to the port-row endpoint theorem. -/
theorem not_occupied_tailExitBlock_of_mapsCleanly
    {simulatorDim : ℕ} {scale : ℕ+} {SimulatorLabel : Type*}
    (R : Blocks.Representation simulatorDim 2 scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType 2 (GluePort Glue)))
    (slice : Blocks.SliceEmbedding 2 simulatorDim)
    (hreflect : ReflectsFaceNeighborhood slice)
    (simulator : RawAssembly simulatorDim (GluePort SimulatorLabel))
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented slice simulator = shapeAssembly shape)
    (hclean : R.MapsCleanly slice simulator)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : tailExitFamily top bottom p) :
    ¬Blocks.OccupiedBlock scale simulator (slice.embed p) := by
  have hcleanShape : Blocks.MapsCleanlyTo scale slice simulator
      (shapeAssembly shape) := by
    unfold Blocks.Representation.MapsCleanly at hclean
    simpa only [hrepresented] using hclean
  apply hcleanShape.not_occupiedBlock_of_forall_not_withinOneFace
    (embed_ne_origin slice (tailExitFamily_ne_origin hmargin hexit))
  intro q hq hnear
  exact hshape.no_target_neighbor_tailExitFamily hmargin hgap hexit q hq
    (hreflect p q hnear)

/-- Paper-facing wrapper: equivalent productions supplies clean mapping for
the producible replay prefix, so an actually occupied exit block is
impossible.  No decoder-observability or terminality premise is used. -/
theorem forbiddenReplayRow
    {simulatorDim : ℕ} {scale : ℕ+} {SimulatorLabel : Type*}
    [DecidableEq SimulatorLabel]
    {simulatorSystem : System simulatorDim SimulatorLabel}
    {R : Blocks.Representation simulatorDim 2 scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType 2 (GluePort Glue))}
    {slice : Blocks.SliceEmbedding 2 simulatorDim}
    (hreflect : ReflectsFaceNeighborhood slice)
    (equivalent : Simulation.EquivalentProductions R slice simulatorSystem
      Witness.T18.system)
    {source : simulatorSystem.State} (hsource : simulatorSystem.Producible source)
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented slice source.1 = shapeAssembly shape)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2}
    (hexit : upperExitFamily bottom p ∨ lowerExitFamily top p)
    (hoccupied : Blocks.OccupiedBlock scale source.1 (slice.embed p)) : False := by
  exact (not_occupied_exitBlock_of_mapsCleanly R slice hreflect source.1 shape
    hrepresented (equivalent.clean source hsource) hshape hmargin hgap hexit)
    hoccupied

/-- Equivalent-production wrapper for the direct flagpole-event exit. -/
theorem forbiddenReplayTail
    {simulatorDim : ℕ} {scale : ℕ+} {SimulatorLabel : Type*}
    [DecidableEq SimulatorLabel]
    {simulatorSystem : System simulatorDim SimulatorLabel}
    {R : Blocks.Representation simulatorDim 2 scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType 2 (GluePort Glue))}
    {slice : Blocks.SliceEmbedding 2 simulatorDim}
    (hreflect : ReflectsFaceNeighborhood slice)
    (equivalent : Simulation.EquivalentProductions R slice simulatorSystem
      Witness.T18.system)
    {source : simulatorSystem.State} (hsource : simulatorSystem.Producible source)
    (shape : Shape) {top bottom : ℕ}
    (hrepresented : R.represented slice source.1 = shapeAssembly shape)
    (hshape : shape.NoTailBackbones top bottom)
    (hmargin : 2 ≤ bottom) (hgap : bottom + 3 ≤ top)
    {p : Geometry.Position 2} (hexit : tailExitFamily top bottom p)
    (hoccupied : Blocks.OccupiedBlock scale source.1 (slice.embed p)) : False := by
  exact (not_occupied_tailExitBlock_of_mapsCleanly R slice hreflect source.1
    shape hrepresented (equivalent.clean source hsource) hshape hmargin hgap
    hexit) hoccupied

end Negative
end Tile
