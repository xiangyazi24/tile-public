/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ThreeD.PathReplay
public import Tile.Negative.ThreeD.DoubleWindow
public import Tile.Negative.ThreeD.ProductionCore
public import Tile.Negative.ThreeD.FiniteAlphabet
public import Tile.Negative.PathReplay

@[expose] public section


/-!
# Selection through replay at dimension three

This is the three-dimensional counterpart of `Tile.Negative.SelectionReplay`.
It joins the two halves of the Section 3.4 argument that were developed
independently for a simulator living in `ℤ³`:

* `ThreeD/ProductionCore.lean` supplies, for arbitrarily long arms, a finite
  simulator run whose decoded image is the equal-arm flagged Figure-4 assembly,
  together with its exact first critical transition
  (`exists_coveredFirstCriticalRun3_ge`).  Selection there is run against
  `CriticalEvent3`, the *repaired* event, so the returned pre-critical state is
  free of the `z = ±1` shadow bypasses as well as of the drawn planar event.
* `ThreeD/PathReplay.lean` supplies
  `replay_firstCriticalEvent_to_figureSevenExit3`, which consumes a hybrid and
  returns a replayed finish state whose endpoint macroblock *projects* onto a
  Figure-7 exit address.
* `ThreeD/DoubleWindow.lean` supplies `UniformDoubleWindow3` and
  `splice_of_flatMovieSignature_eq3`, which turn one pair-specific translated
  double window with equal flat signatures into the spliced hybrid.

**Which clean-mapping predicate is in force.**  Everything below that appeals
to "the Definition 2.1(3) clean mapping" means `Blocks.MapsCleanlyTo`, the
library's *conservative typed repair* of that clause: the one-face allowance is
measured in the simulator macrogrid, before projection. The printed clause is
ill-typed and, taken literally, bounds no macro-height, so the macro-height
facts consumed here are theorems of the repaired predicate rather than literal
consequences of the source formula. Pinned once in the preamble of
`ThreeD/Clean.lean`; the shorthand used below is licensed by that. Labelled per
`UNDERSTANDING.md:1111`: conservative repair, not transcription.

The missing steps, implemented here, are the finite selection between them and
the splice-and-replay composition that dimension three did not yet have.  As in
the plane, the counting argument ranges over windows whose *auxiliary dummy-box
gap* must be fixed in advance, while the gap the splice actually uses is
discovered only after the two repeated cuts are known.  We therefore

1. build one candidate window per sampled cut, all sharing the fixed auxiliary
   gap `3`;
2. pigeonhole their finite flat signatures to obtain two sampled cuts with a
   common signature and a displacement `delta` that is at least three
   macroblocks and a multiple of three;
3. build the pair-specific geometry at that displacement and transport the
   signature equality onto it, using the movie-congruence theorems
   `Figure4PrefixGeometry3.firstBondMovie_eq_of_deltas3` (same cut, different
   auxiliary gaps) and
   `Figure4PrefixGeometry3.firstBondMovie_eq_secondBondMovie3` (a candidate at
   the translated cut versus the pair's second descriptor).

Step 3 is what keeps the argument non-circular: the movie equality that the
splice consumes is *produced* by pigeonhole over the fixed-gap candidates and
then *transported*, never assumed of the pair.

## What is genuinely three-dimensional here

No hypothesis in this module assumes that any macro-height is empty, and no
clause restricts an endpoint to the drawn plane; the `|z| ≥ 2` emptiness the
imported classifications use is *derived* from clean mapping, never assumed.
The endpoint is named only through
`Blocks.SliceEmbedding.plane2In3.project (Blocks.blockIndex scale endpoint)`,
so a replay that lands in a `z = ±1` shadow of the keystone or flagpole column
is reported by exactly the same conjunct as one that lands at `z = 0`.  The
forbidding is then done, once, by `ThreeD.forbiddenReplayColumn3` downstream.
Correspondingly the flat signature alphabet counts the five-block transverse
cross (`ArmSlot3`, `10 m²` slots) rather than the planar `6 m`.

## Why no finiteness assumption on `Label` is needed

The counting step needs a finite signature alphabet.  It does **not** get one
by assuming the ambient glue-label type is finite — that would be a proper
weakening of a negative theorem, leaving simulators over an infinite label type
unrefuted.  It gets one from the finiteness the model already has: the system's
`tileSet` is a `Finset`, every reachable assembly satisfies `UsesOnly`, and a
bond-movie event reads its glue off a tile actually placed there.  So every
signature the argument can encounter lies in the explicit `Finset` of codes
built in `Tile.Negative.ThreeD.FiniteAlphabet`, whose cardinality is
`signatureBoundOf3 scale S`.  `[DecidableEq Label]` is the only instance
argument anywhere in this file.
-/

namespace Tile
namespace Negative
namespace ThreeD

open ATAM
open Witness.T18

/-! ## 1. The pre-critical prefix as three-dimensional Figure-4 geometry -/

/-- Every hypothesis of `Figure4PrefixGeometry3` other than the two cut
inequalities is already available at the pre-critical prefix of a covered
first-critical run: the decoded image is a pre-flagpole shape
(`CoveredFirstCriticalRun3.before_isPreFlagpole`), the Definition 2.1(3)
clean-mapping field `core.clean` supplies universal clean mapping *through the
plane embedding* `plane2In3`, and minimality of the critical step supplies
non-criticality of the repaired three-shell event.  The attribution matters:
`ProductionCore` has three fields, and production coverage — `sound` and
`complete` — supplies only the producible prefix and its decoded image, while
`clean` is a separate clause of the same bundle.  Only the cut placement is a
genuine choice, so it is the only thing this constructor asks for.

The clean field is what makes the macro-height of every occupied macroblock
derivable downstream instead of assumed; nothing here restricts it. -/
theorem figure4PrefixGeometry3_of_covered
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun3 S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    {shape : Shape}
    (hshape : R.represented Blocks.SliceEmbedding.plane2In3
      data.critical.before.1 = shapeAssembly shape)
    (hpre : shape.PreFlagpole repeats)
    {cut delta : ℤ} (hwest : 3 ≤ cut)
    (heast : cut + delta ≤ (repeats : ℤ) - 2) (hgap : 3 ≤ delta) :
    Figure4PrefixGeometry3 scale repeats cut delta S.glue.interactionLaw
      data.critical.before.1 shape := by
  have hbeforeProducible : S.Producible data.critical.before :=
    (data.critical.leading_run.toFiniteProduces S).toProduces S
  have hclean := core.clean data.critical.before hbeforeProducible
  unfold Blocks.Representation.MapsCleanly at hclean
  rw [hshape] at hclean
  exact
    { preFlagpole := hpre
      clean := hclean
      notCritical := data.critical.step.not_before
      cut_west := hwest
      cut_east := heast
      gap := hgap }

/-! ## 2. Finite selection of a repeated flat movie signature -/

/-- Two sampled cuts with equal three-dimensional flat movie signatures,
together with the geometric separation the double-window construction needs.

The sampled cuts are `base, base + 3, base + 6, …`, one more of them than there
are signatures in `flatCodeFinset (Fintype.card (ArmSlot3 scale)) (systemGlues
S)`, so the pigeonhole principle applies with no instance on `Label`.  Sampling
every third macroblock is not cosmetic: it is what makes the displacement
between the two chosen cuts at least three, which the dummy-box margins
require.  All candidate windows share the *fixed* auxiliary gap `3`; the
pair-specific gap is the output of this lemma, not an input to it. -/
theorem exists_repeatedCandidatePair3
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {repeats : ℕ}
    {shape : Shape} {final : S.State}
    (placements : List S.Placement) (base : ℤ)
    (candidate : ∀ index : Fin (signatureBoundOf3 scale S + 1),
      Figure4PrefixGeometry3 scale repeats (sampledCut base index) 3
        S.glue.interactionLaw final.1 shape) :
    ∃ first second : Fin (signatureBoundOf3 scale S + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
            flatMovieSignature3 scale (sampledCut base first)
                (Movies.bondMovieOf S.glue final.1
                  (candidate first).firstDescriptor3.toWindow placements) =
              flatMovieSignature3 scale (sampledCut base second)
                (Movies.bondMovieOf S.glue final.1
                  (candidate second).firstDescriptor3.toWindow placements) := by
  obtain ⟨first, second, hlt, hgap, hdelta, hequal⟩ :=
    exists_repeated_flatMovieSignature3 scale base S.glue final.2.1 placements
      (fun index => (candidate index).firstDescriptor3.toWindow)
  exact ⟨first, second, hlt, hgap, hdelta, hequal⟩

/-! ## 3. Transporting the counted equality onto the pair-specific window -/

/-- Move a flat signature equality from the two fixed-gap counting candidates
to the pair-specific translated double window.

This is the non-circularity step of the whole selection.  The counting argument
must range over windows fixed in advance, so its candidates all carry the
auxiliary dummy-box gap `3`; the splice, however, needs the window pair whose
gap is the displacement discovered by the pigeonhole.  The two movie-congruence
theorems say that neither substitution changes the observed bond movie: the
auxiliary gap does not affect the first window's flat carrier
(`firstBondMovie_eq_of_deltas3`), and a candidate first window based at the
translated cut has the same movie as the pair's second window
(`firstBondMovie_eq_secondBondMovie3`).  Hence the equality is *transported*,
never assumed of the pair.

Both congruence theorems are proved from boundary-bond confinement against the
five-block transverse carrier `flatArmFaces3`, so this transport is valid at
every macro-height and assumes nothing about the shadows. -/
theorem flatSignature_transport3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ} {shape : Shape}
    {final : S.State}
    (pair : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (candidateFirst : Figure4PrefixGeometry3 scale repeats cut 3
      S.glue.interactionLaw final.1 shape)
    (candidateSecond : Figure4PrefixGeometry3 scale repeats (cut + delta) 3
      S.glue.interactionLaw final.1 shape)
    (placements : List S.Placement)
    (hcounted : flatMovieSignature3 scale cut
          (Movies.bondMovieOf S.glue final.1
            candidateFirst.firstDescriptor3.toWindow placements) =
        flatMovieSignature3 scale (cut + delta)
          (Movies.bondMovieOf S.glue final.1
            candidateSecond.firstDescriptor3.toWindow placements)) :
    flatMovieSignature3 scale cut
        (Movies.bondMovieOf S.glue final.1
          pair.firstDescriptor3.toWindow placements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf S.glue final.1
          pair.secondDescriptor3.toWindow placements) := by
  rw [Figure4PrefixGeometry3.firstBondMovie_eq_of_deltas3 pair candidateFirst
      placements,
    ← Figure4PrefixGeometry3.firstBondMovie_eq_secondBondMovie3 candidateSecond
      pair placements]
  exact hcounted

/-! ## 4. Splice and replay at dimension three

`ThreeD/PathReplay.lean` deliberately stopped one step short of this theorem:
it takes the hybrid as a hypothesis, because producing the hybrid needs the
window pair built in the sibling double-window module.  Both modules are now
available, so the seam is closed here.  Two instantiations are all it takes,
exactly as that module's closing note predicted:

* `CriticalRouteWindow3` from the four Figure-5 eliminators
  `firstDescriptor3_bond_constant_from_critical`,
  `secondDescriptor3_bond_constant_from_critical`, `firstDescriptor3_offRow`
  and `secondDescriptor3_offRow`;
* the parent-agreement hypothesis of
  `CriticalReplayAnchor3.exists_of_parent_agreement_of_context3` from
  `descriptors_agree_at_occupied_neighbor3`.
-/

/-- **End-to-end physical Figure-7 endpoint in three dimensions.**  Equal flat
movies splice the pre-critical prefix into a producible hybrid; the first
critical tile is replayed; then either a finite old prefix segment reaches a
port exit, or a first flagpole placement is already in a tail exit.

The endpoint is reported through its horizontal projection only.  The theorem
therefore makes no claim about which macro-height the replay landed at, and in
particular does not exclude the `z = ±1` shadows of the keystone column — the
demonstrated bypass — which is precisely why the downstream elimination is
`ThreeD.forbiddenReplayColumn3` rather than a planar block statement. -/
theorem spliceAndReplay_toFigure7Forbidden3
    {Label : Type*} [DecidableEq Label] {S : System 3 Label}
    {scale : ℕ+} {repeats short : ℕ} {cut delta : ℤ}
    {shape : Shape} {before : S.State}
    {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
      before placement enabled)
    (context : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (hseed : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut))
    {placements : List S.Placement}
    (run : S.PlacementRun S.seedState placements before)
    (htemperature : S.TemperatureOne)
    (hshort : (short : ℤ) + delta = (repeats : ℤ))
    (hsignature : flatMovieSignature3 scale cut
        (Movies.bondMovieOf S.glue before.1
          context.firstDescriptor3.toWindow placements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          context.secondDescriptor3.toWindow placements)) :
    ∃ hybrid finish : S.State, ∃ endpoint : Geometry.Position 3,
      S.FiniteProduces S.seedState hybrid ∧
        hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
          (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1 ∧
        S.FiniteProduces hybrid finish ∧
          ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
            Blocks.OccupiedBlock scale finish.1
              (Blocks.blockIndex scale endpoint) ∧
              Figure7Forbidden repeats short
                (Blocks.SliceEmbedding.plane2In3.project
                  (Blocks.blockIndex scale endpoint)) := by
  -- The complete two-window certificate, from the prefix geometry and the
  -- finite-seed west margin.  No window, separator, macro-height, or
  -- emptiness of any shadow is assumed.
  let certificate : UniformDoubleWindow3 S scale cut delta before :=
    UniformDoubleWindow3.ofFigure4 S scale repeats cut delta before shape
      context hseed
  have hsignature' : flatMovieSignature3 scale cut
        (Movies.bondMovieOf S.glue before.1
          certificate.descriptor.toWindow placements) =
      flatMovieSignature3 scale (cut + delta)
        (Movies.bondMovieOf S.glue before.1
          (certificate.descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow placements) := by
    simpa [certificate, UniformDoubleWindow3.ofFigure4,
      Figure4PrefixGeometry3.secondDescriptor3] using hsignature
  obtain ⟨hybrid, hsplice, hhybrid⟩ :=
    certificate.splice_of_flatMovieSignature_eq3 run hsignature'
  have hhybrid' : hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1 := by
    simpa [certificate, UniformDoubleWindow3.ofFigure4] using hhybrid
  -- The window ledger consumed by the route layer.
  have ledger : CriticalRouteWindow3 scale repeats cut delta
      S.glue.interactionLaw before.1 context.firstDescriptor3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro inside outside hinside hbonded
      exact context.firstDescriptor3_bond_constant_from_critical hinside hbonded
    · intro inside outside hinside hbonded
      simpa [Figure4PrefixGeometry3.secondDescriptor3] using
        context.secondDescriptor3_bond_constant_from_critical hinside hbonded
    · intro p hrow
      exact context.firstDescriptor3_offRow hrow
    · intro p hrow
      simpa [Figure4PrefixGeometry3.secondDescriptor3] using
        context.secondDescriptor3_offRow hrow
  -- The retained replay anchor: both vacancy halves are pumping eliminators of
  -- the prefix geometry, and the parent agreement is the double window's.
  have hparentAgreement : context.firstDescriptor3.toWindow data.parent =
      (context.firstDescriptor3.translate
        (Blocks.scaleVector scale ![delta, 0, 0])).toWindow data.parent := by
    simpa [Figure4PrefixGeometry3.secondDescriptor3] using
      context.descriptors_agree_at_occupied_neighbor3
        data.child_inCriticalReplayRegion3 data.parent_mem
        data.parent_bond.adjacent
  obtain ⟨anchor⟩ :=
    CriticalReplayAnchor3.exists_of_parent_agreement_of_context3 context
      hparentAgreement
  obtain ⟨finish, endpoint, hreplay, hrows, hoccupied, hexit⟩ :=
    replay_firstCriticalEvent_to_figureSevenExit3 context ledger anchor
      htemperature hybrid hhybrid' hshort
  exact ⟨hybrid, finish, endpoint, hsplice, hhybrid', hreplay, hrows, hoccupied,
    hexit⟩

/-! ## 5. The selection capstone -/

/-- The full `ProductionCore` bundle together with temperature-one yields a
spliced, replayed Figure-7 endpoint for a three-dimensional simulator.

The binders record the division of labour, and it is not "coverage alone":
production coverage (`core.sound`, `core.complete`) supplies the producible
target prefix and the covered first-critical run; the separate Definition
2.1(3) clean-mapping clause `core.clean` supplies the macro-height confinement
and the empty-region eliminations; and `htemperature : S.TemperatureOne`
supplies the replay of the first critical tile.

This is the finite-selection half of the paper's Section 3.4 argument at
dimension three, with no window, cut, displacement, or movie equality supplied
from outside: the sampled cuts are chosen far enough east of the fixed finite
seed, the arm length is chosen to exceed the finite signature alphabet
`signatureBoundOf3 scale S`, the repeated pair is produced by pigeonhole, and
the resulting equality is transported onto the pair-specific double window
before the splice consumes it.

The conclusion deliberately exposes the prefix geometry `context` itself rather
than only its window: the downstream arm classification needs
`context.firstDescriptor3` in the raw-hybrid equation and needs the cut
inequalities of `context` to derive the arm-separation margins `2 ≤ short` and
`short + 3 ≤ repeats`.  It also exposes `R.EmptyUndefined`, which the decoding
step of the final contradiction consumes.  Nothing here is assumed: every
conjunct is produced.

The Figure-7 address is the *projection* of the endpoint macroblock, so the
statement is silent about macro-height; the target `Witness.T18.system` remains
the two-dimensional temperature-two witness, and only the simulator lives in
`ℤ³`. -/
theorem exists_spliceReplay_figure7Forbidden_of_productionCore3
    {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+)
    (R : Blocks.Representation 3 2 scale
      (TileType 3 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      Blocks.SliceEmbedding.plane2In3 S Witness.T18.system)
    (htemperature : S.TemperatureOne) :
    ∃ (repeats short : ℕ) (shape : Shape) (cut delta : ℤ)
      (before hybrid finish : S.State) (endpoint : Geometry.Position 3)
      (context : Figure4PrefixGeometry3 scale repeats cut delta
        S.glue.interactionLaw before.1 shape),
      (short : ℤ) + delta = (repeats : ℤ) ∧
      3 ≤ delta ∧
      R.EmptyUndefined ∧
      S.FiniteProduces S.seedState before ∧
      R.represented Blocks.SliceEmbedding.plane2In3 before.1 =
        shapeAssembly shape ∧
      shape.PreFlagpole repeats ∧
      ¬CriticalEvent3 scale ((repeats : ℤ) + 1)
        S.glue.interactionLaw before.1 ∧
      S.FiniteProduces S.seedState hybrid ∧
      hybrid.1 = Movies.hybridRaw context.firstDescriptor3.toWindow
        (Blocks.scaleVector scale ![delta, 0, 0]) before.1 before.1 ∧
      S.FiniteProduces hybrid finish ∧
      ArmRowsUnchanged3 scale hybrid.1 finish.1 ∧
      Blocks.OccupiedBlock scale finish.1 (Blocks.blockIndex scale endpoint) ∧
      Figure7Forbidden repeats short
        (Blocks.SliceEmbedding.plane2In3.project
          (Blocks.blockIndex scale endpoint)) := by
  classical
  -- Step 1: a scale-aligned base cut with the seed's one-cell neighbor margin.
  obtain ⟨base, hbase3, hbaseMargin⟩ :
      ∃ base : ℤ, (3 : ℤ) ≤ base ∧
        SupportWestWithNeighborMargin3 S.seed.support
          (Blocks.scaleInt scale * base) :=
    exists_supportWestWithNeighborMargin3_ge S.seed_finite scale 3
  -- Step 2: a covered first-critical run whose arm exceeds the signature
  -- alphabet, so that every sampled cut still satisfies the east margin.
  obtain ⟨repeats, hrepeats, ⟨data⟩⟩ :=
    exists_coveredFirstCriticalRun3_ge S scale R core htemperature
      (base + 3 * (signatureBoundOf3 scale S : ℤ) + 5).toNat
  have hrepeatsZ : base + 3 * (signatureBoundOf3 scale S : ℤ) + 5
      ≤ (repeats : ℤ) := by omega
  -- Step 3: the pre-critical prefix decodes to a pre-flagpole shape.
  obtain ⟨shape, _hreachable, hshape, hpre⟩ :=
    data.before_isPreFlagpole core (by omega)
  -- Step 4: one counting candidate per sampled cut, all at auxiliary gap `3`.
  have candidate : ∀ index : Fin (signatureBoundOf3 scale S + 1),
      Figure4PrefixGeometry3 scale repeats (sampledCut base index) 3
        S.glue.interactionLaw data.critical.before.1 shape := by
    intro index
    refine figure4PrefixGeometry3_of_covered data core hshape hpre ?_ ?_ ?_
    · simp only [sampledCut]; omega
    · simp only [sampledCut]; omega
    · omega
  -- Step 5: pigeonhole the finitely many flat signatures.
  obtain ⟨first, second, hlt, hgapPair, _hmultiple, hsig⟩ :=
    exists_repeatedCandidatePair3 data.critical.leading base candidate
  -- Step 6: the pair-specific geometry at the discovered displacement.
  set cut : ℤ := sampledCut base first with hcutDef
  set delta : ℤ := sampledCut base second - sampledCut base first with hdeltaDef
  have hcut : cut + delta = sampledCut base second := by
    simp only [hcutDef, hdeltaDef]; ring
  have hpair : Figure4PrefixGeometry3 scale repeats cut delta
      S.glue.interactionLaw data.critical.before.1 shape := by
    refine figure4PrefixGeometry3_of_covered data core hshape hpre ?_ ?_ hgapPair
    · simp only [hcutDef, sampledCut]; omega
    · rw [hcut]; simp only [sampledCut]; omega
  -- The second counting candidate, retyped at the syntactic cut `cut + delta`.
  obtain ⟨candidateSecond, hcounted⟩ :
      ∃ cs : Figure4PrefixGeometry3 scale repeats (cut + delta) 3
        S.glue.interactionLaw data.critical.before.1 shape,
        flatMovieSignature3 scale cut
            (Movies.bondMovieOf S.glue data.critical.before.1
              (candidate first).firstDescriptor3.toWindow
              data.critical.leading) =
          flatMovieSignature3 scale (cut + delta)
            (Movies.bondMovieOf S.glue data.critical.before.1
              cs.firstDescriptor3.toWindow data.critical.leading) := by
    rw [hcut]
    exact ⟨candidate second, hsig⟩
  -- The transported, pair-specific signature equality.
  have htransport := flatSignature_transport3 hpair (candidate first)
    candidateSecond data.critical.leading hcounted
  -- Step 7: the seed margin transports east from `base` to the chosen cut.
  have hcutOrder : Blocks.scaleInt scale * base ≤ Blocks.scaleInt scale * cut :=
    Int.mul_le_mul_of_nonneg_left
      (by simp only [hcutDef, sampledCut]; omega)
      (Blocks.scaleInt_pos scale).le
  have hseed : SupportWestWithNeighborMargin3 S.seed.support
      (Blocks.scaleInt scale * cut) := hbaseMargin.mono hcutOrder
  -- Step 8: the shortened arm length.
  have hshort : ((((repeats : ℤ) - delta).toNat : ℕ) : ℤ) + delta
      = (repeats : ℤ) := by
    have hwest := hpair.cut_west
    have heast := hpair.cut_east
    omega
  -- Step 9: splice, replay, and package the endpoint.
  obtain ⟨hybrid, finish, endpoint, hhybridProduces, hhybridRaw,
      hfinishProduces, hrows, hoccupied, hforbidden⟩ :=
    spliceAndReplay_toFigure7Forbidden3 data.critical.step hpair hseed
      data.critical.leading_run htemperature hshort htransport
  exact ⟨repeats, (((repeats : ℤ) - delta).toNat), shape, cut, delta,
    data.critical.before, hybrid, finish, endpoint, hpair, hshort, hgapPair,
    data.emptyUndefined, data.critical.leading_run.toFiniteProduces S, hshape,
    hpre, data.critical.step.not_before, hhybridProduces, hhybridRaw,
    hfinishProduces, hrows, hoccupied, hforbidden⟩

end ThreeD
end Negative
end Tile
