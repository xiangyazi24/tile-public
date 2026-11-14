/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.PathReplay
public import Tile.Negative.ProductionCore
public import Tile.Negative.FiniteAlphabet

@[expose] public section


/-!
# Selection through replay: the finite-choice half of the negative capstone

This module joins the two halves of the paper's Section 3.4 argument that were
developed independently:

* `ProductionCore` supplies, for arbitrarily long arms, a finite simulator run
  whose decoded image is the equal-arm flagged Figure-4 assembly, together with
  its exact first critical transition (`exists_coveredFirstCriticalRun_ge`).
* `spliceAndReplay_toFigure7Forbidden` consumes one *pair-specific* translated
  double window whose two flat bond movies agree, and returns the spliced
  hybrid, the replayed finish state, and the forbidden endpoint macroblock.

The missing step, implemented here, is the finite selection between them.  The
paper counts window movies at every third macroblock and invokes the pigeonhole
principle.  Formally this is delicate for one reason: the counting argument
ranges over windows whose *auxiliary dummy-box gap* must be fixed in advance,
while the gap that the splice actually uses is discovered only after the two
repeated cuts are known.  We therefore

1. build one candidate window per sampled cut, all sharing the fixed auxiliary
   gap `3`;
2. pigeonhole their finite flat signatures to obtain two sampled cuts with a
   common signature and a displacement `delta` that is at least three
   macroblocks and a multiple of three;
3. build the pair-specific geometry at that displacement and transport the
   signature equality onto it, using the movie-congruence theorems
   `Figure4PrefixGeometry.firstBondMovie_eq_of_deltas` (same cut, different
   auxiliary gaps) and `Figure4PrefixGeometry.firstBondMovie_eq_secondBondMovie`
   (a candidate at the translated cut versus the pair's second descriptor).

Step 3 is what keeps the argument non-circular: the movie equality that the
splice consumes is *produced* by pigeonhole over the fixed-gap candidates and
then *transported*, never assumed of the pair.

## Why no finiteness assumption on `Label` is needed

The counting step needs a finite signature alphabet.  It does **not** get one
by assuming the ambient glue-label type is finite — that would be a proper
weakening of a negative theorem, leaving simulators over an infinite label type
unrefuted.  It gets one from the finiteness the model already has: the system's
`tileSet` is a `Finset`, every reachable assembly satisfies `UsesOnly`, and a
bond-movie event reads its glue off a tile actually placed there.  So every
signature the argument can encounter lies in the explicit `Finset` of codes
built in `Tile.Negative.FiniteAlphabet`, whose cardinality is
`signatureBoundOf scale S`.  See that module for the bridge lemma.
-/

namespace Tile
namespace Negative

open ATAM
open Witness.T18

/-! ## The pre-critical prefix as Figure-4 geometry -/

/-- Every hypothesis of `Figure4PrefixGeometry` other than the two cut
inequalities is already available at the pre-critical prefix of a covered
first-critical run: the decoded image is a pre-flagpole shape
(`before_isPreFlagpole`), the separate clean-mapping field `core.clean`
supplies cleanliness, and minimality of the critical step supplies
non-criticality.  Production coverage (`core.sound` and `core.complete`)
supplies the producible prefix and its decoded image; it does not supply clean
mapping.  Only the cut placement is a genuine choice, so it is the only thing
this constructor asks for. -/
theorem figure4PrefixGeometry_of_covered
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {repeats : ℕ}
    {R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue))}
    (data : CoveredFirstCriticalRun S scale repeats R)
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    {shape : Shape}
    (hshape : R.represented (Blocks.SliceEmbedding.sameDimension 2)
      data.critical.before.1 = shapeAssembly shape)
    (hpre : shape.PreFlagpole repeats)
    {cut delta : ℤ} (hwest : 3 ≤ cut)
    (heast : cut + delta ≤ (repeats : ℤ) - 2) (hgap : 3 ≤ delta) :
    Figure4PrefixGeometry scale repeats cut delta S.glue.interactionLaw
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

/-! ## Finite selection of a repeated flat movie signature -/

/-- Two sampled cuts with equal flat movie signatures, together with the
geometric separation the double-window construction needs.

The sampled cuts are `base, base + 3, base + 6, …`, one more of them than there
are signatures, so the pigeonhole principle applies.  Sampling every third
macroblock is not cosmetic: it is what makes the displacement between the two
chosen cuts at least three, which the dummy-box margins require.  All candidate
windows share the *fixed* auxiliary gap `3`; the pair-specific gap is the output
of this lemma, not an input to it. -/
theorem exists_repeatedCandidatePair
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {repeats : ℕ}
    {shape : Shape} {final : S.State}
    (placements : List S.Placement) (base : ℤ)
    (candidate : ∀ index : Fin (signatureBoundOf scale S + 1),
      Figure4PrefixGeometry scale repeats (sampledCut base index) 3
        S.glue.interactionLaw final.1 shape) :
    ∃ first second : Fin (signatureBoundOf scale S + 1),
      first < second ∧
        3 ≤ sampledCut base second - sampledCut base first ∧
          sampledCut base second - sampledCut base first =
            3 * ((second : ℕ) - (first : ℕ)) ∧
            flatMovieSignature scale (sampledCut base first)
                (Movies.bondMovieOf S.glue final.1
                  (candidate first).firstDescriptor.toWindow placements) =
              flatMovieSignature scale (sampledCut base second)
                (Movies.bondMovieOf S.glue final.1
                  (candidate second).firstDescriptor.toWindow placements) := by
  obtain ⟨first, second, hlt, hgap, hdelta, hequal⟩ :=
    exists_repeated_flatMovieSignature scale base S.glue final.2.1 placements
      (fun index => (candidate index).firstDescriptor.toWindow)
  exact ⟨first, second, hlt, hgap, hdelta, hequal⟩

/-! ## Transporting the counted equality onto the pair-specific window -/

/-- Move a flat signature equality from the two fixed-gap counting candidates
to the pair-specific translated double window.

This is the non-circularity step of the whole selection.  The counting argument
must range over windows fixed in advance, so its candidates all carry the
auxiliary dummy-box gap `3`; the splice, however, needs the window pair whose
gap is the displacement discovered by the pigeonhole.  The two movie-congruence
theorems say that neither substitution changes the observed bond movie: the
auxiliary gap does not affect the first window's flat carrier
(`firstBondMovie_eq_of_deltas`), and a candidate first window based at the
translated cut has the same movie as the pair's second window
(`firstBondMovie_eq_secondBondMovie`).  Hence the equality is *transported*,
never assumed of the pair. -/
theorem flatSignature_transport
    {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ} {shape : Shape}
    {final : S.State}
    (pair : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (candidateFirst : Figure4PrefixGeometry scale repeats cut 3
      S.glue.interactionLaw final.1 shape)
    (candidateSecond : Figure4PrefixGeometry scale repeats (cut + delta) 3
      S.glue.interactionLaw final.1 shape)
    (placements : List S.Placement)
    (hcounted : flatMovieSignature scale cut
          (Movies.bondMovieOf S.glue final.1
            candidateFirst.firstDescriptor.toWindow placements) =
        flatMovieSignature scale (cut + delta)
          (Movies.bondMovieOf S.glue final.1
            candidateSecond.firstDescriptor.toWindow placements)) :
    flatMovieSignature scale cut
        (Movies.bondMovieOf S.glue final.1
          pair.firstDescriptor.toWindow placements) =
      flatMovieSignature scale (cut + delta)
        (Movies.bondMovieOf S.glue final.1
          pair.secondDescriptor.toWindow placements) := by
  rw [Figure4PrefixGeometry.firstBondMovie_eq_of_deltas pair candidateFirst
      placements,
    ← Figure4PrefixGeometry.firstBondMovie_eq_secondBondMovie candidateSecond
      pair placements]
  exact hcounted

/-! ## The selection capstone -/

/-- The full `ProductionCore` bundle together with temperature one yields a
spliced, replayed Figure-7 endpoint.

The inputs have distinct roles.  Production coverage (`core.sound` and
`core.complete`) supplies the producible target prefix and covered
first-critical run; `core.clean` supplies the clean-map empty-region
eliminations; the target `PreFlagpole` envelope and first-event minimality
supply the geometric exclusions; and `htemperature` participates in both
critical-run selection and replay of the first critical tile.

This is the finite-selection half of the paper's Section 3.4 argument, with no
window, cut, displacement, or movie equality supplied from outside: the sampled
cuts are chosen far enough east of the fixed finite seed, the arm length is
chosen to exceed the finite signature alphabet, the repeated pair is produced by
pigeonhole, and the resulting equality is transported onto the pair-specific
double window before the splice consumes it.

The conclusion deliberately exposes the prefix geometry `context` itself rather
than only its window: the downstream arm classification needs
`context.firstDescriptor` in the raw-hybrid equation and needs the cut
inequalities of `context` to derive the arm-separation margins `2 ≤ short` and
`short + 3 ≤ repeats`.  It also exposes `R.EmptyUndefined`, which the decoding
step of the final contradiction consumes.  Nothing here is assumed: every
conjunct is produced. -/
theorem exists_spliceReplay_figure7Forbidden_of_productionCore
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+)
    (R : Blocks.Representation 2 2 scale
      (TileType 2 (GluePort Label))
      (TileType 2 (GluePort Glue)))
    (core : Tile.Simulation.ProductionCore R
      (Blocks.SliceEmbedding.sameDimension 2) S Witness.T18.system)
    (htemperature : S.TemperatureOne) :
    ∃ (repeats short : ℕ) (shape : Shape) (cut delta : ℤ)
      (before hybrid finish : S.State) (endpoint : Geometry.Position 2)
      (context : Figure4PrefixGeometry scale repeats cut delta
        S.glue.interactionLaw before.1 shape),
      (short : ℤ) + delta = (repeats : ℤ) ∧
      3 ≤ delta ∧
      R.EmptyUndefined ∧
      S.FiniteProduces S.seedState before ∧
      R.represented (Blocks.SliceEmbedding.sameDimension 2) before.1 =
        shapeAssembly shape ∧
      shape.PreFlagpole repeats ∧
      ¬CriticalEvent scale ((repeats : ℤ) + 1) S.glue.interactionLaw before.1 ∧
      S.FiniteProduces S.seedState hybrid ∧
      hybrid.1 = Movies.hybridRaw context.firstDescriptor.toWindow
        (Blocks.scaleVector scale (Witness.T18.point delta 0)) before.1
        before.1 ∧
      S.FiniteProduces hybrid finish ∧
      ArmRowsUnchanged scale hybrid.1 finish.1 ∧
      Blocks.OccupiedBlock scale finish.1 (Blocks.blockIndex scale endpoint) ∧
      Figure7Forbidden repeats short (Blocks.blockIndex scale endpoint) := by
  classical
  -- Step 1: a scale-aligned base cut with the seed's one-cell neighbor margin.
  obtain ⟨base, hbase3, hbaseMargin⟩ :
      ∃ base : ℤ, (3 : ℤ) ≤ base ∧
        SupportWestWithNeighborMargin S.seed.support
          (Blocks.scaleInt scale * base) :=
    exists_supportWestWithNeighborMargin_ge S.seed_finite scale 3
  -- Step 2: a covered first-critical run whose arm exceeds the signature
  -- alphabet, so that every sampled cut still satisfies the east margin.
  obtain ⟨repeats, hrepeats, ⟨data⟩⟩ :=
    exists_coveredFirstCriticalRun_ge S scale R core htemperature
      (base + 3 * (signatureBoundOf scale S : ℤ) + 5).toNat
  have hrepeatsZ : base + 3 * (signatureBoundOf scale S : ℤ) + 5
      ≤ (repeats : ℤ) := by omega
  -- Step 3: the pre-critical prefix decodes to a pre-flagpole shape.
  obtain ⟨shape, _hreachable, hshape, hpre⟩ :=
    data.before_isPreFlagpole core (by omega)
  -- Step 4: one counting candidate per sampled cut, all at auxiliary gap `3`.
  have candidate : ∀ index : Fin (signatureBoundOf scale S + 1),
      Figure4PrefixGeometry scale repeats (sampledCut base index) 3
        S.glue.interactionLaw data.critical.before.1 shape := by
    intro index
    refine figure4PrefixGeometry_of_covered data core hshape hpre ?_ ?_ ?_
    · simp only [sampledCut]; omega
    · simp only [sampledCut]; omega
    · omega
  -- Step 5: pigeonhole the finitely many flat signatures.
  obtain ⟨first, second, hlt, hgapPair, _hmultiple, hsig⟩ :=
    exists_repeatedCandidatePair data.critical.leading base candidate
  have hltNat : (first : ℕ) < (second : ℕ) := hlt
  -- Step 6: the pair-specific geometry at the discovered displacement.
  set cut : ℤ := sampledCut base first with hcutDef
  set delta : ℤ := sampledCut base second - sampledCut base first with hdeltaDef
  have hcut : cut + delta = sampledCut base second := by
    simp only [hcutDef, hdeltaDef]; ring
  have hpair : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw data.critical.before.1 shape := by
    refine figure4PrefixGeometry_of_covered data core hshape hpre ?_ ?_ hgapPair
    · simp only [hcutDef, sampledCut]; omega
    · rw [hcut]; simp only [sampledCut]; omega
  -- The second counting candidate, retyped at the syntactic cut `cut + delta`.
  obtain ⟨candidateSecond, hcounted⟩ :
      ∃ cs : Figure4PrefixGeometry scale repeats (cut + delta) 3
        S.glue.interactionLaw data.critical.before.1 shape,
        flatMovieSignature scale cut
            (Movies.bondMovieOf S.glue data.critical.before.1
              (candidate first).firstDescriptor.toWindow
              data.critical.leading) =
          flatMovieSignature scale (cut + delta)
            (Movies.bondMovieOf S.glue data.critical.before.1
              cs.firstDescriptor.toWindow data.critical.leading) := by
    rw [hcut]
    exact ⟨candidate second, hsig⟩
  -- The transported, pair-specific signature equality.
  have htransport := flatSignature_transport hpair (candidate first)
    candidateSecond data.critical.leading hcounted
  -- Step 7: the seed margin transports east from `base` to the chosen cut.
  have hcutOrder : Blocks.scaleInt scale * base ≤ Blocks.scaleInt scale * cut :=
    Int.mul_le_mul_of_nonneg_left
      (by simp only [hcutDef, sampledCut]; omega)
      (Blocks.scaleInt_pos scale).le
  have hseed : SupportWestWithNeighborMargin S.seed.support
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
    spliceAndReplay_toFigure7Forbidden data.critical.step hpair hseed
      data.critical.leading_run htemperature hshort htransport
  exact ⟨repeats, (((repeats : ℤ) - delta).toNat), shape, cut, delta,
    data.critical.before, hybrid, finish, endpoint, hpair, hshort, hgapPair,
    data.emptyUndefined, data.critical.leading_run.toFiniteProduces S, hshape,
    hpre, data.critical.step.not_before, hhybridProduces, hhybridRaw,
    hfinishProduces, hrows, hoccupied, hforbidden⟩

end Negative
end Tile
