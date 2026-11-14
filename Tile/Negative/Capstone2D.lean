/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.SelectionReplay
public import Tile.Negative.ArmClassification
public import Tile.Simulation.Dynamics

@[expose] public section


/-!
# The two-dimensional negative capstone

This module closes the negative direction of Meunier–Patitz–Summers–Theyssier–
Winslow–Woods (SODA 2014) for two-dimensional simulators of the paper's own
Figure-4 witness `T18`, with no finiteness assumption beyond the ones the model
already carries.

The chain, with nothing assumed that the argument is supposed to produce:

* `exists_spliceReplay_figure7Forbidden_of_productionCore` (selection) — from
  the full `ProductionCore` bundle and temperature one.  Production coverage
  supplies the producible target prefix and covered first-critical run;
  `core.clean` supplies empty-region eliminations; the target pre-flagpole
  envelope and first-event minimality supply the geometric exclusions; and
  temperature one participates in run selection and replay.  Then choose cuts
  far east of the finite seed, count the finitely many flat bond-movie
  signatures, pigeonhole a repeated pair, transport the equality onto the
  pair-specific translated double window, splice, and replay the first
  critical tile to an occupied macroblock in a forbidden exit family;
* `exists_unequalArmTarget_of_spliceReplay` (arm classification) — the decoded
  finish state is a reachable target shape whose arms have exact backbone
  lengths `repeats` and `short`, with no tail backbones;
* `Figure4PrefixGeometry.two_le_short` and `.short_add_three_le_repeats` — the
  arm-separation margins, derived from the prefix cut inequalities rather than
  assumed;
* `not_occupied_exitBlock_of_mapsCleanly` and
  `not_occupied_tailExitBlock_of_mapsCleanly` — clean mapping of that decoded
  unequal-arm shape forbids occupancy of every Figure-7 exit family.

The replay exhibits exactly the occupancy the last step forbids, so the
assumption of a temperature-one simulator is contradictory.

Scope, stated exactly: this module covers **two-dimensional** simulators.  The
companion `Tile.Negative.ThreeD.Capstone` now proves the three-dimensional half
using a six-block z-shadow-aware critical region and the `10m^2` transverse
movie carrier; no planar projection is used as a substitute for that proof.
-/

namespace Tile
namespace Negative

open ATAM
open Witness.T18

/-- The endpoint half of the contradiction: a spliced, replayed Figure-7
endpoint cannot exist.

Stated over exactly the data the selection capstone returns, so it is neither
vacuous nor circular — the occupied endpoint block is an input produced by the
replay, and the impossibility comes from clean mapping of the decoded shape. -/
theorem false_of_figure7Forbidden_endpoint
    {Label : Type*} [DecidableEq Label] {S : System 2 Label} {scale : ℕ+}
    {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
    {before hybrid finish : S.State}
    {R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label)) (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hbefore : R.represented (Blocks.SliceEmbedding.sameDimension 2) before.1 =
      shapeAssembly shape)
    (hsplice : S.FiniteProduces S.seedState hybrid)
    (hhybrid : hybrid.1 = Movies.hybridRaw context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (point delta 0)) before.1 before.1)
    (hreplay : S.FiniteProduces hybrid finish)
    (hrows : ArmRowsUnchanged scale hybrid.1 finish.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ))
    {endpoint : Geometry.Position 2}
    (hoccupied : Blocks.OccupiedBlock scale finish.1
      (Blocks.blockIndex scale endpoint))
    (hforbidden : Figure7Forbidden repeats short
      (Blocks.blockIndex scale endpoint)) :
    False := by
  obtain ⟨target, _hreachable, hrepresented, _htop, _hbottom, hnotail⟩ :=
    exists_unequalArmTarget_of_spliceReplay core hempty context hbefore
      hsplice hhybrid hreplay hrows hshort
  have hmargin : 2 ≤ short :=
    Figure4PrefixGeometry.two_le_short context hshort
  have hgap : short + 3 ≤ repeats :=
    Figure4PrefixGeometry.short_add_three_le_repeats context hshort
  have hfinishRun : S.FiniteProduces S.seedState finish := hsplice.trans hreplay
  have hclean := core.clean finish (hfinishRun.toProduces S)
  have hnot :
      ¬Blocks.OccupiedBlock scale finish.1
        ((Blocks.SliceEmbedding.sameDimension 2).embed
          (Blocks.blockIndex scale endpoint)) := by
    rcases hforbidden with hupper | hlower | htail
    · exact not_occupied_exitBlock_of_mapsCleanly R
        (Blocks.SliceEmbedding.sameDimension 2)
        (sameDimension_reflectsFaceNeighborhood 2) finish.1 target
        hrepresented hclean hnotail hmargin hgap (Or.inl hupper)
    · exact not_occupied_exitBlock_of_mapsCleanly R
        (Blocks.SliceEmbedding.sameDimension 2)
        (sameDimension_reflectsFaceNeighborhood 2) finish.1 target
        hrepresented hclean hnotail hmargin hgap (Or.inr hlower)
    · exact not_occupied_tailExitBlock_of_mapsCleanly R
        (Blocks.SliceEmbedding.sameDimension 2)
        (sameDimension_reflectsFaceNeighborhood 2) finish.1 target
        hrepresented hclean hnotail hmargin hgap htail
  exact hnot (by simpa using hoccupied)

/-- No temperature-one two-dimensional tile assembly system satisfies even the
production core of the source's Definition 2.1 with respect to the Figure-4
witness `T18`, at any scale and under any block representation. -/
theorem no_temperatureOne_productionCore_of_T18
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (htemperature : S.TemperatureOne) :
    False := by
  obtain ⟨repeats, short, shape, cut, delta, before, hybrid, finish, endpoint,
    context, hshortEq, _hgap, hempty, _hbeforeRun, hbefore, _hpre, _hnotcrit,
    hsplice, hhybrid, hreplay, hrows, hoccupied, hforbidden⟩ :=
    exists_spliceReplay_figure7Forbidden_of_productionCore S scale R core
      htemperature
  exact false_of_figure7Forbidden_endpoint core hempty context hbefore hsplice
    hhybrid hreplay hrows hshortEq hoccupied hforbidden

/-- **The two-dimensional half of the source's Theorem 1.6.**  No
temperature-one two-dimensional tile assembly system simulates the
two-dimensional temperature-two witness `T18`, at any scale and under any block
representation.

`Simulation.Simulates` is Definition 2.4; its `equivalentProductions` field
yields Definition 2.1, whose production clauses are exactly the core refuted
above.  Discarding `follows` and `models` strengthens the refutation rather
than weakening it: what is contradicted is the least a simulator must do, so
every stronger notion of simulation is refuted along with it.

There is no finiteness hypothesis on the glue-label type: the counting step
draws its finite alphabet from the system's own finite `tileSet`, via
`Tile.Negative.FiniteAlphabet`. -/
theorem not_simulates_T18_of_temperatureOne
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (htemperature : S.TemperatureOne) :
    ¬Tile.Simulation.Simulates R (Blocks.SliceEmbedding.sameDimension 2) S
      Witness.T18.system := by
  intro hsim
  exact no_temperatureOne_productionCore_of_T18 S scale R
    hsim.equivalentProductions.productionCore htemperature

end Negative
end Tile
