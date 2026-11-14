/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Reseed
public import Tile.Simulation.IntrinsicUniversality

@[expose] public section


/-!
# Reseeding a simulation at a hereditary canonical fiber

An arbitrary realization of a represented target assembly need not remain
future-complete: irreversible simulator growth may already have committed to
one target successor.  Consequently a black-box `Simulates` proof cannot in
general be reseeded at an arbitrary realization.

This module records the exact additional producer needed by finite-macroseed
constructions.  A `CanonicalTailBasis` supplies structural representatives
above one proposed simulator seed, is closed under every target continuation,
and lies cofinally below every realization in each relative decoding fiber.
Under this hereditary condition, reseeding both systems preserves every clause
of Definitions 2.1--2.4, including finite-or-omega production, terminal-image
equality, and the direction of the models/cofinality clause.
-/

namespace Tile
namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-! ## 1. Platform preservation -/

/-- Replacing the seed preserves membership in a fixed tile platform because
the glue physics, inventory, and temperature are definitionally unchanged. -/
theorem TilePlatform.ProgramsAt.reseed
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ} {simulator : System simulatorDim SimulatorLabel}
    (programmed : platform.ProgramsAt temperature simulator)
    (newSeed : simulator.State) (hfinite : newSeed.1.support.Finite) :
    platform.ProgramsAt temperature (simulator.reseed newSeed hfinite) where
  glue_eq := programmed.glue_eq
  tileSet_eq := programmed.tileSet_eq
  temperature_eq := programmed.temperature_eq

/-! ## 2. The hereditary relative-fiber producer -/

/-- A hereditary family of future-complete simulator representatives relative
to one target state and one proposed simulator seed.

The fields are constructive obligations, not simulation clauses in disguise:
`reps` is a structural family supplied by a concrete construction; `forward`
must land in the next structural family; and `cofinal` must put a representative
between the proposed seed and every realization.  In particular `root_mem`
makes the family nonempty at the new seed and rules out the empty-family
vacuity available to a bare `ModelsWitness`.  Arbitrary realizations in a
fiber need not be future-complete and are never rolled back: `cofinal` instead
places an earlier selected representative below each such realization, in the
direction required by Definition 2.3. -/
structure CanonicalTailBasis
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) (source : simulator.State) where
  /-- The proposed simulator seed was genuinely reachable from the original
  simulator seed. -/
  source_producible : simulator.Producible source
  /-- The proposed simulator seed decodes exactly to the proposed target
  seed. -/
  source_decodes : R.represented slice source.1 = alpha.1
  /-- Structural canonical representatives for every original target state. -/
  reps : target.State → Set simulator.State
  /-- The proposed simulator seed is itself a canonical representative. -/
  root_mem : source ∈ reps alpha
  /-- Every representative in a relative descendant fiber is reachable from
  the proposed seed and has the advertised decoding. -/
  typed : ∀ {beta : target.State}, target.Produces alpha beta →
    ∀ state ∈ reps beta,
      simulator.Produces source state ∧
        R.represented slice state.1 = beta.1
  /-- Every relative target continuation can be realized while landing in the
  next canonical fiber. -/
  forward : ∀ {beta gamma : target.State},
    target.Produces alpha beta → target.Produces beta gamma →
      ∀ state ∈ reps beta,
        ∃ finish ∈ reps gamma, simulator.Produces state finish
  /-- Every realization above the proposed seed has a canonical predecessor
  in the same relative decoding fiber. -/
  cofinal : ∀ {beta : target.State} {realization : simulator.State},
    target.Produces alpha beta →
      simulator.Produces source realization →
        R.represented slice realization.1 = beta.1 →
          ∃ core ∈ reps beta,
            simulator.Produces source core ∧
              simulator.Produces core realization

namespace CanonicalTailBasis

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State} {source : simulator.State}

/-- The decoded target state of a canonical tail basis is target-producible in
the original simulation. -/
theorem target_producible
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target) :
    target.Producible alpha := by
  rcases hsimulates.equivalentProductions.image_sound
      basis.source_producible with ⟨state, hstate, hraw⟩
  have hstateEq : state = alpha := by
    apply Subtype.ext
    exact hraw.trans basis.source_decodes
  simpa [hstateEq] using hstate

/-- Clean mapping to the finite proposed target seed forces the proposed
simulator seed itself to have finite physical support. -/
theorem source_finite
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite) : source.1.support.Finite := by
  have hclean := hsimulates.equivalentProductions.clean source
    basis.source_producible
  unfold Blocks.Representation.MapsCleanly at hclean
  rw [basis.source_decodes] at hclean
  exact Blocks.finite_support_of_mapsCleanlyTo hclean halphaFinite

/-! ## 3. Relative production and clean-image transport -/

/-- The producible raw images of the reseeded simulator are exactly the
producible raw assemblies of the reseeded target. -/
theorem producible_images_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    representedProducible R slice
        (simulator.reseed source hsourceFinite) =
      (target.reseed alpha halphaFinite).producibleAssemblies := by
  ext raw
  constructor
  · rintro ⟨state, hstate, hraw⟩
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    have htail : simulator.Produces source originalState :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        simulator source hsourceFinite state).mp hstate
    have hstateOriginal : simulator.Producible originalState :=
      basis.source_producible.trans simulator htail
    have htargetRaw := hsimulates.follows basis.source_producible
      hstateOriginal htail
    rcases htargetRaw with
      ⟨before, after, hbeforeRaw, hafterRaw, hbeforeAfter⟩
    have hbeforeEq : before = alpha := by
      apply Subtype.ext
      exact hbeforeRaw.trans basis.source_decodes
    subst before
    let targetState := ATAM.System.Reseed.ofOriginalState
      target alpha halphaFinite after
    have htargetTail : (target.reseed alpha halphaFinite).Producible
        targetState := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact hbeforeAfter
    refine ⟨targetState, htargetTail, ?_⟩
    change after.1 = raw
    exact hafterRaw.trans hraw
  · rintro ⟨targetState, htargetState, hraw⟩
    let beta := ATAM.System.Reseed.toOriginalState
      target alpha halphaFinite targetState
    have halphaBeta : target.Produces alpha beta :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        target alpha halphaFinite targetState).mp htargetState
    have halphaRefl : target.Produces alpha alpha :=
      ATAM.System.FiniteProduces.toProduces target
        (target.dynamics.produces_refl alpha)
    rcases basis.forward halphaRefl halphaBeta source basis.root_mem with
      ⟨finish, hfinishMem, _hsourceFinish⟩
    have htyped := basis.typed halphaBeta finish hfinishMem
    let finishState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite finish
    have hfinishTail : (simulator.reseed source hsourceFinite).Producible
        finishState := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact htyped.1
    refine ⟨finishState, hfinishTail, ?_⟩
    change R.represented slice finish.1 = raw
    exact htyped.2.trans hraw

/-- Every state producible after reseeding remains cleanly mapped, because it
is an originally producible tail descendant of the canonical source. -/
theorem clean_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (hsourceFinite : source.1.support.Finite)
    (state : (simulator.reseed source hsourceFinite).State)
    (hstate : (simulator.reseed source hsourceFinite).Producible state) :
    R.MapsCleanly slice state.1 := by
  let originalState := ATAM.System.Reseed.toOriginalState
    simulator source hsourceFinite state
  have htail : simulator.Produces source originalState :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      simulator source hsourceFinite state).mp hstate
  have hproducible : simulator.Producible originalState :=
    basis.source_producible.trans simulator htail
  exact hsimulates.equivalentProductions.clean originalState hproducible

/-- The follows clause restricts to the two tail systems: transport the
simulator transition to the original system, apply the old clause, and
transport its target witnesses back. -/
theorem follows_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    Follows R slice (simulator.reseed source hsourceFinite)
      (target.reseed alpha halphaFinite) := by
  intro before after hbefore hafter hbeforeAfter
  let originalBefore := ATAM.System.Reseed.toOriginalState
    simulator source hsourceFinite before
  let originalAfter := ATAM.System.Reseed.toOriginalState
    simulator source hsourceFinite after
  have hsourceBefore : simulator.Produces source originalBefore :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      simulator source hsourceFinite before).mp hbefore
  have hsourceAfter : simulator.Produces source originalAfter :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      simulator source hsourceFinite after).mp hafter
  have hbeforeOriginal : simulator.Producible originalBefore :=
    basis.source_producible.trans simulator hsourceBefore
  have hafterOriginal : simulator.Producible originalAfter :=
    basis.source_producible.trans simulator hsourceAfter
  have hstepOriginal : simulator.Produces originalBefore originalAfter :=
    ATAM.System.Reseed.produces_toOriginal
      simulator source hsourceFinite hbeforeAfter
  rcases hsimulates.follows hbeforeOriginal hafterOriginal hstepOriginal with
    ⟨targetBefore, targetAfter, htargetBefore, htargetAfter, htargetStep⟩
  let tailBefore := ATAM.System.Reseed.ofOriginalState
    target alpha halphaFinite targetBefore
  let tailAfter := ATAM.System.Reseed.ofOriginalState
    target alpha halphaFinite targetAfter
  refine ⟨tailBefore, tailAfter, ?_, ?_, ?_⟩
  · exact htargetBefore
  · exact htargetAfter
  · exact ATAM.System.Reseed.produces_ofOriginal
      target alpha halphaFinite htargetStep

/-! ## 4. Hereditary fibers after reseeding -/

/-- A canonical tail basis supplies the complete models clause for the two
reseeded systems.  Representatives are transported states whose original
images belong to the structural relative fiber; the cofinal direction is
therefore `core -> realization`, exactly as in Definition 2.3. -/
theorem models_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    Models R slice (simulator.reseed source hsourceFinite)
      (target.reseed alpha halphaFinite) := by
  apply (models_iff_cofinalModels R slice
    (simulator.reseed source hsourceFinite)
    (target.reseed alpha halphaFinite)).mpr
  intro targetState htargetState
  let beta := ATAM.System.Reseed.toOriginalState
    target alpha halphaFinite targetState
  have halphaBeta : target.Produces alpha beta :=
    (ATAM.System.Reseed.producible_iff_tailProduces
      target alpha halphaFinite targetState).mp htargetState
  refine ⟨{
    reps := {state | ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state ∈ basis.reps beta}
    typed := ?_
    forward := ?_
    cofinal := ?_ }⟩
  · intro state hstate
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    have htyped := basis.typed halphaBeta originalState hstate
    constructor
    · rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact htyped.1
    · exact htyped.2
  · intro gamma hgammaProducible hbetaGamma state hstate
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    let originalGamma := ATAM.System.Reseed.toOriginalState
      target alpha halphaFinite gamma
    have hbetaGammaOriginal : target.Produces beta originalGamma :=
      ATAM.System.Reseed.produces_toOriginal
        target alpha halphaFinite hbetaGamma
    have halphaGamma : target.Produces alpha originalGamma :=
      halphaBeta.trans target hbetaGammaOriginal
    rcases basis.forward halphaBeta hbetaGammaOriginal originalState hstate with
      ⟨finish, hfinishMem, hstateFinish⟩
    have hfinishTyped := basis.typed halphaGamma finish hfinishMem
    let finishState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite finish
    refine ⟨finishState, ?_, ?_, ?_⟩
    · rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact hfinishTyped.1
    · exact hfinishTyped.2
    · have htransport := ATAM.System.Reseed.produces_ofOriginal
        simulator source hsourceFinite hstateFinish
      simpa [originalState, finishState] using htransport
  · intro realization hrealization hdecode
    let originalRealization := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite realization
    have hsourceRealization : simulator.Produces source originalRealization :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        simulator source hsourceFinite realization).mp hrealization
    rcases basis.cofinal halphaBeta hsourceRealization hdecode with
      ⟨core, hcoreMem, _hsourceCore, hcoreRealization⟩
    let coreState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite core
    refine ⟨coreState, hcoreMem, ?_⟩
    have htransport := ATAM.System.Reseed.produces_ofOriginal
      simulator source hsourceFinite hcoreRealization
    simpa [coreState, originalRealization] using htransport

/-! ## 5. Terminal-image transport -/

/-- Terminal represented images are preserved by hereditary reseeding.  The
reverse direction extends a canonical representative to a terminal simulator
state; target terminality then forces the decoded target continuation to be
reflexive. -/
theorem terminal_images_reseed
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (hsimulates : Simulates R slice simulator target)
    (halphaFinite : alpha.1.support.Finite)
    (hsourceFinite : source.1.support.Finite) :
    representedTerminal R slice (simulator.reseed source hsourceFinite) =
      (target.reseed alpha halphaFinite).terminalAssemblies := by
  ext raw
  constructor
  · rintro ⟨state, hstateProducible, hstateTerminal, hraw⟩
    let originalState := ATAM.System.Reseed.toOriginalState
      simulator source hsourceFinite state
    have hsourceState : simulator.Produces source originalState :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        simulator source hsourceFinite state).mp hstateProducible
    have hstateOriginal : simulator.Producible originalState :=
      basis.source_producible.trans simulator hsourceState
    have hterminalOriginal : simulator.Terminal originalState :=
      (ATAM.System.Reseed.terminal_iff
        simulator source hsourceFinite state).mp hstateTerminal
    rcases hsimulates.equivalentProductions.terminal_sound
        hstateOriginal hterminalOriginal with
      ⟨terminalTarget, htargetProducible, htargetTerminal, htargetRaw⟩
    rcases hsimulates.follows basis.source_producible hstateOriginal
        hsourceState with
      ⟨beforeTarget, afterTarget, hbeforeRaw, hafterRaw, htargetStep⟩
    have hbeforeEq : beforeTarget = alpha := by
      apply Subtype.ext
      exact hbeforeRaw.trans basis.source_decodes
    subst beforeTarget
    have hafterEq : afterTarget = terminalTarget := by
      apply Subtype.ext
      exact hafterRaw.trans htargetRaw.symm
    subst afterTarget
    let tailTarget := ATAM.System.Reseed.ofOriginalState
      target alpha halphaFinite terminalTarget
    have htailProducible : (target.reseed alpha halphaFinite).Producible
        tailTarget := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact htargetStep
    have htailTerminal : (target.reseed alpha halphaFinite).Terminal
        tailTarget := by
      apply (ATAM.System.Reseed.terminal_iff
        target alpha halphaFinite tailTarget).mpr
      simpa [tailTarget] using htargetTerminal
    refine ⟨tailTarget, htailProducible, htailTerminal, ?_⟩
    change terminalTarget.1 = raw
    exact htargetRaw.trans hraw
  · rintro ⟨targetState, htargetProducible, htargetTerminal, hraw⟩
    let beta := ATAM.System.Reseed.toOriginalState
      target alpha halphaFinite targetState
    have halphaBeta : target.Produces alpha beta :=
      (ATAM.System.Reseed.producible_iff_tailProduces
        target alpha halphaFinite targetState).mp htargetProducible
    have hbetaTerminal : target.Terminal beta :=
      (ATAM.System.Reseed.terminal_iff
        target alpha halphaFinite targetState).mp htargetTerminal
    have halphaRefl : target.Produces alpha alpha :=
      ATAM.System.FiniteProduces.toProduces target
        (target.dynamics.produces_refl alpha)
    rcases basis.forward halphaRefl halphaBeta source basis.root_mem with
      ⟨core, hcoreMem, _hsourceCore⟩
    have hcoreTyped := basis.typed halphaBeta core hcoreMem
    rcases simulator.exists_terminalExtension core with
      ⟨finish, hcoreFinish, hfinishTerminal⟩
    have hcoreProducible : simulator.Producible core :=
      basis.source_producible.trans simulator hcoreTyped.1
    have hfinishProducible : simulator.Producible finish :=
      hcoreProducible.trans simulator hcoreFinish
    rcases hsimulates.follows hcoreProducible hfinishProducible hcoreFinish with
      ⟨beforeTarget, afterTarget, hbeforeRaw, hafterRaw, htargetStep⟩
    have hbeforeEq : beforeTarget = beta := by
      apply Subtype.ext
      exact hbeforeRaw.trans hcoreTyped.2
    subst beforeTarget
    have hafterEq : afterTarget = beta :=
      hbetaTerminal.eq_of_produces target htargetStep
    subst afterTarget
    have hfinishDecodes : R.represented slice finish.1 = beta.1 :=
      hafterRaw.symm
    have hsourceFinish : simulator.Produces source finish :=
      hcoreTyped.1.trans simulator hcoreFinish
    let finishState := ATAM.System.Reseed.ofOriginalState
      simulator source hsourceFinite finish
    have hfinishTail : (simulator.reseed source hsourceFinite).Producible
        finishState := by
      rw [ATAM.System.Reseed.producible_iff_tailProduces]
      exact hsourceFinish
    have hfinishTerminalTail :
        (simulator.reseed source hsourceFinite).Terminal finishState := by
      apply (ATAM.System.Reseed.terminal_iff
        simulator source hsourceFinite finishState).mpr
      simpa [finishState] using hfinishTerminal
    refine ⟨finishState, hfinishTail, hfinishTerminalTail, ?_⟩
    change R.represented slice finish.1 = raw
    exact hfinishDecodes.trans hraw

/-! ## 6. Complete simulation preservation -/

/-- Reseeding at a hereditary canonical representative preserves the complete
simulation relation.  The simulator seed's finiteness is derived from clean
mapping and the finite decoded target seed; it is not an extra hypothesis. -/
theorem Simulates.reseed_of_canonicalTail
    (hsimulates : Simulates R slice simulator target)
    (basis : CanonicalTailBasis R slice simulator target alpha source)
    (halphaFinite : alpha.1.support.Finite) :
    Simulates R slice
      (simulator.reseed source
        (basis.source_finite hsimulates halphaFinite))
      (target.reseed alpha halphaFinite) := by
  let hsourceFinite := basis.source_finite hsimulates halphaFinite
  change Simulates R slice
    (simulator.reseed source hsourceFinite)
    (target.reseed alpha halphaFinite)
  refine {
    equivalentProductions := {
      producible_images := basis.producible_images_reseed hsimulates
        halphaFinite hsourceFinite
      terminal_images := basis.terminal_images_reseed hsimulates
        halphaFinite hsourceFinite
      clean := ?_ }
    follows := basis.follows_reseed hsimulates halphaFinite hsourceFinite
    models := basis.models_reseed halphaFinite hsourceFinite }
  intro state hstate
  exact basis.clean_reseed hsimulates hsourceFinite state hstate

end CanonicalTailBasis

end Simulation
end Tile
