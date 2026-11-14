/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ThreeD.SelectionReplay
public import Tile.Negative.ThreeD.ArmClassification
public import Tile.Negative.ThreeD.DoubleWindow
public import Tile.Simulation.Dynamics

@[expose] public section


/-!
# The three-dimensional negative capstone

This module closes the negative direction of Meunier–Patitz–Summers–Theyssier–
Winslow–Woods (SODA 2014) for **three-dimensional** simulators of the paper's
own Figure-4 witness `T18`, with no finiteness assumption beyond the ones the
model already carries and no planarity or off-slice-emptiness assumption on the
three-dimensional simulator.  Planarity of the *target* is not disclaimed and
could not be: `T18` is a two-dimensional system, and that is the point.

The target does not move: `Witness.T18.system` is the planar temperature-two
witness, and it is decoded out of the simulator through the canonical
macroblock plane `Blocks.SliceEmbedding.plane2In3` (`embed p = ![p 0, p 1, 0]`).
Only the simulator gains an axis.

The chain, with nothing assumed that the argument is supposed to produce:

* `exists_spliceReplay_figure7Forbidden_of_productionCore3` (selection) — this
  consumes the whole `ProductionCore` bundle *and* `S.TemperatureOne`, with the
  three clauses doing distinct jobs.  Production coverage — the `sound` and
  `complete` fields — supplies the producible target prefix and the covered
  first-critical run; the separate Definition 2.1(3) clean-mapping field
  `clean` supplies the macro-height confinement and the empty-region
  eliminations; temperature-one supplies the replay.  On that footing: choose
  cuts far east of the finite seed, count the finitely many flat bond-movie
  signatures drawn from the system's own finite tile set, pigeonhole a repeated
  pair, transport the equality onto the pair-specific translated double window,
  splice, and replay the first critical tile to an occupied macroblock whose
  horizontal projection lies in a forbidden exit family;

  (`Figure7Forbidden` is this development's package name for the union of three
  families. The source does not list three families under Figure 7: two are the
  arm exits its Figure-7 prose names, and the third is the flagpole endpoint of
  condition (2), from the preceding paragraph. Theorem names keep the package
  name; no claim about the figure caption is intended by it.)
* `exists_unequalArmTarget_of_spliceReplay3` (arm classification) — the decoded
  finish state is a reachable target shape whose arms have exact backbone
  lengths `repeats` and `short`, with no tail backbones;
* `Figure4PrefixGeometry3.two_le_short` and `.short_add_three_le_repeats`,
  packaged as `figureSevenMargins3` — the arm-separation margins, derived from
  the prefix cut inequalities rather than assumed;
* `forbiddenReplayColumn3` — clean mapping of that decoded unequal-arm shape
  forbids occupancy of *every* macroblock standing over a Figure-7 exit
  address, at every macro-height.

The replay exhibits exactly the occupancy the last step forbids, so the
assumption of a temperature-one three-dimensional simulator is contradictory.

## What is *not* assumed about the third axis

The endpoint block is `Blocks.blockIndex scale endpoint` for a genuine
`endpoint : Geometry.Position 3`; nothing constrains its macro-height.  The
`z = ±1` shadows of the keystone column are legal clean fuzz — they are the
demonstrated bypass of a naive planar reading — and no hypothesis anywhere in
this chain assumes that a shadow is empty.  What discharges them is
`ThreeD.forbiddenReplayColumn3`, which *derives* whole-column emptiness:
its hypothesis is the planar fact `plane2In3.project b = p`, so it applies
verbatim to the drawn block and to both shadows.  Macro-heights `|z| ≥ 2` are
eliminated, not legislated away, by the height bound that `ThreeD/Clean.lean`
derives from clean mapping (`occupiedBlock_height_bounds_of_mapsCleanly`),
reaching the classifications through the `ThreeD/Confinement.lean` seam.

Consequently the Figure-7 predicate consumed here is the *generic* planar
`Negative.Figure7Forbidden` (`Tile/Negative/PathReplay.lean`), evaluated at the
projection of the endpoint block.  There is no three-dimensional clone of it.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM
open Witness.T18

/-- The endpoint half of the three-dimensional contradiction: a spliced,
replayed Figure-7 endpoint cannot exist, at any macro-height.

Stated over exactly the data the three-dimensional selection capstone returns,
so it is neither vacuous nor circular — the occupied endpoint block is an input
produced by the replay, and the impossibility comes from clean mapping of the
decoded shape.

The endpoint lives in `ℤ³` and its macroblock is unrestricted in `z`; only the
horizontal projection of that macroblock is asked to lie in a Figure-7 exit
family.  This is the exact point at which the three-dimensional argument is
stronger than a planar transcription would be. -/
theorem false_of_figure7Forbidden_endpoint3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label} {scale : ℕ+}
    {repeats short : ℕ} {cut delta : ℤ} {shape : Shape}
    {before hybrid finish : S.State}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label)) (TileType 2 (GluePort Glue))}
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (hempty : R.EmptyUndefined)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hbefore : R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
      shapeAssembly shape)
    (hsplice : S.FiniteProduces S.seedState hybrid)
    (hhybrid : hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1)
    (hreplay : S.FiniteProduces hybrid finish)
    (hrows : ArmRowsUnchanged3 scale hybrid.1 finish.1)
    (hshort : (short : ℤ) + delta = (repeats : ℤ))
    {endpoint : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale finish.1
      (Blocks.blockIndex scale endpoint))
    (hforbidden : Figure7Forbidden repeats short
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale endpoint))) :
    False := by
  -- The sampled first descriptor is patched inside macro-row zero only; this
  -- is the single window property the arm classification consumes, and it is a
  -- macro-ROW fact, never a macro-height one.
  have hwindow : PatchedInBlockRowZero3 scale cut
      context.firstDescriptor3.toWindow :=
    fun _p hrow => context.firstDescriptor3_offRow hrow
  -- Decode the replay endpoint: a reachable target shape with exact, unequal
  -- arm backbones and no cooperative tail.
  obtain ⟨target, _hreachable, hrepresented, _htop, _hbottom, hnotail⟩ :=
    exists_unequalArmTarget_of_spliceReplay3 core hempty context hwindow
      hbefore hsplice hhybrid hreplay hrows hshort
  -- The two Figure-7 margins, read off the prefix cut inequalities.
  obtain ⟨hmargin, hgap⟩ := figureSevenMargins3 context hshort
  -- The endpoint state is producible: splice, then replay.
  have hfinishRun : S.FiniteProduces S.seedState finish :=
    Relation.ReflTransGen.trans hsplice hreplay
  -- `Figure7Forbidden` and `ThreeD.FigureSevenExit` are the same union of the
  -- three forbidden planar families -- the two Figure-7 arm exits plus the
  -- separate condition-(2) tail exit; no 3D clone of the predicate is
  -- introduced.
  have hexit : FigureSevenExit repeats short
      (Blocks.SliceEmbedding.plane2In3.project
        (Blocks.blockIndex scale endpoint)) := by
    rcases hforbidden with hupper | hlower | htail
    · exact Or.inl hupper
    · exact Or.inr (Or.inl hlower)
    · exact Or.inr (Or.inr htail)
  -- Whole-column emptiness: the drawn block and both `z = ±1` shadows alike.
  exact forbiddenReplayColumn3 core (hfinishRun.toProduces S) target
    hrepresented hnotail hmargin hgap hexit rfl hoccupied

/-- No temperature-one **three-dimensional** tile assembly system satisfies even
the production core of the source's Definition 2.1 with respect to the planar
Figure-4 witness `T18`, at any scale and under any block representation.

The simulator is read through the canonical plane `plane2In3`; it is not
assumed to stay in that plane, and its off-plane growth is eliminated by
derived cleanliness rather than excluded by hypothesis. -/
theorem no_temperatureOne_productionCore_of_T18_dim3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) :
    False := by
  obtain ⟨repeats, short, shape, cut, delta, before, hybrid, finish, endpoint,
    context, hshortEq, _hgap, hempty, _hbeforeRun, hbefore, _hpre, _hnotcrit,
    hsplice, hhybrid, hreplay, hrows, hoccupied, hforbidden⟩ :=
    exists_spliceReplay_figure7Forbidden_of_productionCore3 S scale R core
      htemperature
  exact false_of_figure7Forbidden_endpoint3 core hempty context hbefore hsplice
    hhybrid hreplay hrows hshortEq hoccupied hforbidden

/-- **The three-dimensional half of the source's Theorem 1.6.**  No
temperature-one three-dimensional tile assembly system simulates the
two-dimensional temperature-two witness `T18`, at any scale and under any block
representation.

`Simulation.Simulates` is Definition 2.4; its `equivalentProductions` field
yields Definition 2.1, whose production clauses are exactly the core refuted
above.  Discarding `follows` and `models` strengthens the refutation rather
than weakening it: what is contradicted is the least a simulator must do, so
every stronger notion of simulation is refuted along with it.

**Under which reading of Definition 2.1(3).**  The result is proved against
`Blocks.MapsCleanlyTo`, the library's *conservative typed repair* of the
source's clean-mapping clause, which measures the one-face allowance in the
simulator macrogrid before projection. The printed clause is stated with an
ill-typed cross-dimensional `f` and, read literally, places no bound on
macro-height at all. Every height claim this theorem rests on — height
confinement, no-diagonal-fuzz, the whole-column emptiness of the exit families
— is a theorem of the repaired predicate and **not** a literal consequence of
the printed formula. See the preamble of `ThreeD/Clean.lean`. Labelled per
`UNDERSTANDING.md:1111`: conservative repair, not transcription.

There is no finiteness hypothesis on the glue-label type: the counting step
draws its finite alphabet from the system's own finite `tileSet`, via
`Tile.Negative.ThreeD.FiniteAlphabet`.  `DecidableEq Label` is the only
instance argument, and neither the statement nor its chain carries a flatness,
off-slice-emptiness or macro-height hypothesis on the simulator.  The target
`T18` is of course planar; what is unassumed is planarity of the simulator. -/
theorem not_simulates_T18_of_temperatureOne_dim3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (htemperature : S.TemperatureOne) :
    ¬Tile.Simulation.Simulates R Blocks.SliceEmbedding.plane2In3 S
      Witness.T18.system := by
  intro hsim
  exact no_temperatureOne_productionCore_of_T18_dim3 S scale R
    hsim.equivalentProductions.productionCore htemperature

end ThreeD
end Negative
end Tile
