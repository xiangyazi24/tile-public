/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.BoundaryLaunchDiscipline

@[expose] public section


/-!
# The bond the growth actually used

`Simulation.CrossingBondedTileDecoded` asks that *every* occupied cell adjacent
to a fresh block's first tile sit in a decoding macroblock.  That is sound but
over-quantified, and the over-quantification is not harmless.

Consider a first tile of a fresh block placed at a macroblock corner.  It can
have a west neighbour in a decoded block, carrying the matching glue that made
the attachment legal, and simultaneously a north neighbour in an occupied but
still undecoded block, contributing nothing.  Clean mapping is satisfied -- the
fresh block is face-adjacent to the decoded west block -- while the universal
condition instantiates at the north neighbour and demands that the undecoded
block decode.  A construction can therefore fail the sufficient condition while
the invariant it is meant to establish is true.

The repair is to quantify over the bond the growth actually used.  The finite
sum that licenses an attachment does not merely have an occupied summand: it has
a *positive* one, and `attachmentStrength_pos_iff` names it.  So the premise can
be existential in a positively bonded neighbour, which is both weaker and closer
to what a tile census can prove: only a launch tile presents a matching glue
across a supertile boundary into empty space.

The strong form is kept and shown to imply the weak one, so nothing that already
depends on it moves, and the relationship is a theorem rather than a remark.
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

/-! ## 1. The bond, not merely a neighbour -/

/-- At temperature at least one, a legal attachment names a direction whose
contribution is positive, and the cell in that direction is occupied.

This is the sharpened form of `exists_adjacent_mem_support_of_canAttach`: it
returns the summand that made the attachment legal, not an arbitrary occupied
neighbour. -/
theorem exists_supportingSide_of_canAttach
    (htemperature : 1 ≤ S.temperature)
    {before : S.State} {cell : Geometry.Position simulatorDim}
    {tile : TileType simulatorDim (GluePort SimulatorLabel)}
    (hattach : S.CanAttach before cell tile) :
    ∃ (e : Geometry.Direction simulatorDim)
      (neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
      0 < contribution S.glue.interactionLaw before.1 cell tile e ∧
        before.1 (Geometry.Position.translate e.step cell) = some neighbourTile := by
  obtain ⟨-, -, hstrength⟩ := hattach
  have hpos : 0 < attachmentStrength S.glue.interactionLaw before.1 cell tile :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans htemperature hstrength)
  obtain ⟨e, he⟩ := (attachmentStrength_pos_iff S.glue.interactionLaw before.1
    cell tile).mp hpos
  have he' : 0 < contribution S.glue.interactionLaw before.1 cell tile e := he
  refine ⟨e, ?_⟩
  cases hcell : before.1 (Geometry.Position.translate e.step cell) with
  | none => rw [contribution, hcell] at he'; exact absurd he' (lt_irrefl 0)
  | some neighbourTile => exact ⟨neighbourTile, he', rfl⟩

/-! ## 2. The obligation, at the bond -/

/-- **Commit-before-reach, at the bond the growth used.**

When a legal attachment first occupies a macroblock, *some* positively bonded
neighbour of it sits in a macroblock that decodes.  Existential, not universal:
an occupied neighbour that contributed nothing to the attachment is not the
construction's problem. -/
def FreshBlockBondedToDecoded
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
    (tile : TileType simulatorDim (GluePort SimulatorLabel)),
    S.Producible before →
    S.CanAttach before cell tile →
    ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
    ∃ (e : Geometry.Direction simulatorDim)
      (neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
      0 < contribution S.glue.interactionLaw before.1 cell tile e ∧
        before.1 (Geometry.Position.translate e.step cell) = some neighbourTile ∧
        ∃ y : Geometry.Position targetDim,
          slice.embed y =
            Blocks.blockIndex scale (Geometry.Position.translate e.step cell) ∧
          ∃ target,
            R.decode (Blocks.extract scale before.1 (slice.embed y)) = some target

/-- The bonded form discharges the block-scope discipline. -/
theorem freshBlockAdjacentToDecoded_of_bonded
    (h : FreshBlockBondedToDecoded R slice S) :
    FreshBlockAdjacentToDecoded R slice S := by
  intro before cell tile hproducible hattach hfresh
  obtain ⟨e, neighbourTile, -, -, y, hy, target, hdecode⟩ :=
    h before cell tile hproducible hattach hfresh
  refine ⟨y, ?_, target, hdecode⟩
  rw [hy]
  exact Blocks.withinOneFace_blockIndex_of_adjacent
    (Geometry.Adjacent.of_step cell e)

/-- Hence the fresh-block obligation, and hence clean mapping. -/
theorem freshBlockBacked_of_bonded (h : FreshBlockBondedToDecoded R slice S) :
    FreshBlockBacked R slice S :=
  (freshBlockAdjacentToDecoded_of_bonded h).freshBlockBacked

theorem mapsCleanly_of_producible_of_bonded
    (h : FreshBlockBondedToDecoded R slice S)
    (hseed : R.SupportConfined slice S.seed) :
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1 :=
  mapsCleanly_of_producible (freshBlockBacked_of_bonded h) hseed

/-- **The universal form is strictly stronger.**  Nothing that already depends
on `CrossingBondedTileDecoded` has to move, and the demotion is a theorem. -/
theorem CrossingBondedTileDecoded.freshBlockBondedToDecoded
    (htemperature : 1 ≤ S.temperature) (h : CrossingBondedTileDecoded R slice S) :
    FreshBlockBondedToDecoded R slice S := by
  intro before cell tile hproducible hattach hfresh
  obtain ⟨e, neighbourTile, hpositive, hcell⟩ :=
    exists_supportingSide_of_canAttach htemperature hattach
  exact ⟨e, neighbourTile, hpositive, hcell,
    h before cell (Geometry.Position.translate e.step cell) tile neighbourTile
      hproducible hattach hfresh (Geometry.Adjacent.of_step cell e) hcell⟩

/-! ## 3. The census, at the bond -/

/-- The repaired split.  `launch_of_bond` now speaks only of a neighbour that
actually contributed strength, so the census a construction owes is "only a
launch tile presents a matching glue across a supertile boundary into empty
space" -- not "every tile that happens to sit next to the boundary". -/
structure BondedLaunchDiscipline
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) where
  /-- The construction's boundary-crossing tile class. -/
  Launch : TileType simulatorDim (GluePort SimulatorLabel) → Prop
  /-- **Geometry.**  A tile that carries a positive bond into a fresh block is a
  launch tile. -/
  launch_of_bond :
    ∀ (before : S.State) (cell : Geometry.Position simulatorDim)
      (e : Geometry.Direction simulatorDim)
      (tile neighbourTile : TileType simulatorDim (GluePort SimulatorLabel)),
      S.Producible before →
      S.CanAttach before cell tile →
      ¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale cell) →
      0 < contribution S.glue.interactionLaw before.1 cell tile e →
      before.1 (Geometry.Position.translate e.step cell) = some neighbourTile →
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

namespace BondedLaunchDiscipline

/-- The two halves compose. -/
theorem freshBlockBondedToDecoded (D : BondedLaunchDiscipline R slice S)
    (htemperature : 1 ≤ S.temperature) :
    FreshBlockBondedToDecoded R slice S := by
  intro before cell tile hproducible hattach hfresh
  obtain ⟨e, neighbourTile, hpositive, hcell⟩ :=
    exists_supportingSide_of_canAttach htemperature hattach
  exact ⟨e, neighbourTile, hpositive, hcell,
    D.launch_decoded before (Geometry.Position.translate e.step cell) neighbourTile
      hproducible hcell
      (D.launch_of_bond before cell e tile neighbourTile hproducible hattach
        hfresh hpositive hcell)⟩

/-- **Gate D2 from the repaired census.** -/
theorem mapsCleanly_of_producible (D : BondedLaunchDiscipline R slice S)
    (htemperature : 1 ≤ S.temperature)
    (hseed : R.SupportConfined slice S.seed) :
    ∀ source : S.State, S.Producible source → R.MapsCleanly slice source.1 :=
  mapsCleanly_of_producible_of_bonded (D.freshBlockBondedToDecoded htemperature) hseed

end BondedLaunchDiscipline

/-- Every launch discipline of the universal form is one of the bonded form. -/
def LaunchDiscipline.bonded (D : LaunchDiscipline R slice S) :
    BondedLaunchDiscipline R slice S where
  Launch := D.Launch
  launch_of_bond := fun before cell e tile neighbourTile hproducible hattach
      hfresh _ hcell =>
    D.launch_of_fresh before cell (Geometry.Position.translate e.step cell) tile
      neighbourTile hproducible hattach hfresh (Geometry.Adjacent.of_step cell e)
      hcell
  launch_decoded := D.launch_decoded

end Simulation
end Tile

namespace Tile.Simulation
#check exists_supportingSide_of_canAttach
#check FreshBlockBondedToDecoded
#check BondedLaunchDiscipline.mapsCleanly_of_producible
#check LaunchDiscipline.bonded

#print axioms exists_supportingSide_of_canAttach
#print axioms freshBlockAdjacentToDecoded_of_bonded
#print axioms CrossingBondedTileDecoded.freshBlockBondedToDecoded
#print axioms BondedLaunchDiscipline.mapsCleanly_of_producible
#print axioms LaunchDiscipline.bonded
end Tile.Simulation
