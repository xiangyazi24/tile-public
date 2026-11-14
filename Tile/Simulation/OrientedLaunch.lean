/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.FreshBlockBond

@[expose] public section


/-!
# The launch classifier needs an orientation

`Simulation.BondedLaunchDiscipline` classifies boundary-crossing tiles by tile
type alone: `Launch : simulatorTile -> Prop`.  That carries a hidden assumption,
and it is not a safe one.  If a single tile type is used once as a post-decode
launch connector and elsewhere as a pre-decode internal gadget cell, then
`launch_decoded` -- which says every occurrence of a launch tile sits in a
decoding block -- is false globally, and the split cannot be completed however
the construction is arranged.  Nothing in the paper says the launch role is
recognizable from the tile type; the read-write gadgets of Section 4.2 are
constant-size fixtures reused throughout, which makes reuse the likely case
rather than the exotic one.

This file carries the same split with the classifier taking the bond's
direction as well.  A construction may then separate two uses of one tile type
by the face the bond leaves on, which is exactly the distinction the paper's
perimeter architecture draws: an output-side launch connector presents its
matching glue outward across the block face, and an interior gadget cell does
not.

`Launch` stays a free parameter, and that is worth being plain about.  The split
has content only when the classifier is fixed by syntax and geometry -- a face,
a glue, a role tag -- before the proof begins.  Defining it as "a tile whose
every producible occurrence lies in a decoded block" makes `launch_decoded` true
by definition and moves the entire burden into `launch_of_bond`; defining it as
"a tile that ever sits across a fresh-block bond" does the reverse.  Neither is
an error, and neither is progress.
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

/-- The boundary split with an oriented classifier.

`Launch tau e` is read as: the tile type `tau`, taken as the far end of a bond
whose direction from the attaching cell is `e`.  So the face doing the bonding
is the one pointing back along `e`, and one tile type may be a launch tile on
one face and an ordinary interior tile on another. -/
structure OrientedLaunchDiscipline
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) where
  /-- The construction's oriented boundary-crossing class. -/
  Launch : TileType simulatorDim (GluePort SimulatorLabel) →
    Geometry.Direction simulatorDim → Prop
  /-- **Geometry.**  Whatever carries a positive bond into a fresh macroblock is
  a launch tile on that face. -/
  launch_of_bond :
    ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
      (e : Geometry.Direction simulatorDim)
      (tile neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
      S.Producible before →
      S.CanAttach before cell tile →
      ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
      0 < contribution S.glue.interactionLaw before.1 cell tile e →
      before.1 (Geometry.Position.translate e.step cell) = some neighbourTile →
      Launch neighbourTile e
  /-- **Chronology.**  Wherever a launch tile stands on that face, its own
  macroblock already decodes. -/
  launch_decoded :
    ∀ (before : S.State) (neighbour : Geometry.Position simulatorDim)
      (neighbourTile : TileType simulatorDim (GluePort SimulatorLabel))
      (e : Geometry.Direction simulatorDim),
      S.Producible before →
      before.1 neighbour = some neighbourTile →
      Launch neighbourTile e →
      ∃ y : Geometry.Position targetDim,
        slice.embed y = Blocks.blockIndex scale neighbour ∧
          ∃ target, R.decode (Blocks.extract scale before.1 (slice.embed y)) =
            some target

namespace OrientedLaunchDiscipline

/-- The two halves compose. -/
theorem freshBlockBondedToDecoded (D : OrientedLaunchDiscipline R slice S)
    (htemperature : 1 ≤ S.temperature) :
    FreshBlockBondedToDecoded R slice S := by
  intro before cell tile hproducible hattach hfresh
  obtain ⟨e, neighbourTile, hpositive, hcell⟩ :=
    exists_supportingSide_of_canAttach htemperature hattach
  exact ⟨e, neighbourTile, hpositive, hcell,
    D.launch_decoded before (Geometry.Position.translate e.step cell) neighbourTile
      e hproducible hcell
      (D.launch_of_bond before cell e tile neighbourTile hproducible hattach
        hfresh hpositive hcell)⟩

/-- Hence the fresh-block obligation. -/
theorem freshBlockBacked (D : OrientedLaunchDiscipline R slice S)
    (htemperature : 1 ≤ S.temperature) : FreshBlockBacked R slice S :=
  freshBlockBacked_of_bonded (D.freshBlockBondedToDecoded htemperature)

/-- **Gate D2 from an oriented census.** -/
theorem mapsCleanly_of_producible (D : OrientedLaunchDiscipline R slice S)
    (htemperature : 1 ≤ S.temperature)
    (hseed : R.SupportConfined slice S.seed) :
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1 :=
  mapsCleanly_of_producible_of_bonded (D.freshBlockBondedToDecoded htemperature)
    hseed

end OrientedLaunchDiscipline

/-- A tile-type classifier is an oriented one that ignores the face, so the
unoriented interface is a special case and nothing depending on it moves. -/
def BondedLaunchDiscipline.oriented (D : BondedLaunchDiscipline R slice S) :
    OrientedLaunchDiscipline R slice S where
  Launch := fun tile _ => D.Launch tile
  launch_of_bond := fun before cell e tile neighbourTile hproducible hattach
      hfresh hpositive hcell =>
    D.launch_of_bond before cell e tile neighbourTile hproducible hattach hfresh
      hpositive hcell
  launch_decoded := fun before neighbour neighbourTile _ hproducible hcell hlaunch =>
    D.launch_decoded before neighbour neighbourTile hproducible hcell hlaunch

end Simulation
end Tile

namespace Tile.Simulation
#check OrientedLaunchDiscipline
#check OrientedLaunchDiscipline.mapsCleanly_of_producible
#check BondedLaunchDiscipline.oriented

#print axioms OrientedLaunchDiscipline.freshBlockBondedToDecoded
#print axioms OrientedLaunchDiscipline.freshBlockBacked
#print axioms OrientedLaunchDiscipline.mapsCleanly_of_producible
#print axioms BondedLaunchDiscipline.oriented
end Tile.Simulation
