/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalSimulation
public import Tile.Simulation.Reseed

@[expose] public section


/-!
# Restricting global canonical fibers after reseeding

A global canonical-fiber family is sufficient for the ordinary models clause,
but it need not remain cofinal above a chosen representative.  A global core
below a realization may lie before that representative or on an incomparable
branch.  Reseeding therefore needs one additional interval statement: every
realization reachable from a selected canonical source contains a canonical
representative between that source and the realization.

This module isolates exactly that extra construction invariant.  Relative
representatives are defined, rather than supplied, by restricting the global
family to descendants of the selected source.  Their typing, nonemptiness, and
forward closure follow from the global family and transitivity.  Only relative
cofinality consumes the new interval-core field.  No fairness, confluence, or
deterministic scheduler is assumed.
-/

namespace Tile
namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-! ## 1. Source-relative restriction of a global family -/

namespace CanonicalFiberFamily

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}

/-- The canonical representatives of `beta` that remain reachable after
choosing `source` as a new simulator seed. -/
def tailReps
    (fibers : CanonicalFiberFamily R slice simulator target)
    (source : simulator.State) (beta : target.State) : Set simulator.State :=
  {state | state ∈ fibers.reps beta ∧ simulator.Produces source state}

/-- Membership in the source-relative restriction exposes both global
canonical membership and the required ancestry from the selected source. -/
theorem mem_tailReps_iff
    (fibers : CanonicalFiberFamily R slice simulator target)
    (source : simulator.State) (beta : target.State)
    (state : simulator.State) :
    state ∈ fibers.tailReps source beta ↔
      state ∈ fibers.reps beta ∧ simulator.Produces source state :=
  Iff.rfl

/-- Global forward closure makes the source-relative fiber of every target
descendant nonempty. -/
theorem tailReps_nonempty
    (fibers : CanonicalFiberFamily R slice simulator target)
    {alpha beta : target.State} {source : simulator.State}
    (halpha : target.Producible alpha)
    (hsource : source ∈ fibers.reps alpha)
    (halphaBeta : target.Produces alpha beta) :
    (fibers.tailReps source beta).Nonempty := by
  rcases fibers.forward halpha halphaBeta source hsource with
    ⟨finish, hfinish, hsourceFinish⟩
  exact ⟨finish, hfinish, hsourceFinish⟩

end CanonicalFiberFamily

/-! ## 2. The one additional reseeding invariant -/

/-- Hereditary interval cofinality for a global canonical-fiber family.

For every target descendant and every matching realization above a selected
canonical source, `interval_core` places another global canonical
representative in the closed reachability interval from the source to that
realization.  This property is strictly stronger than the global cofinality
used by `Models`: the latter does not require its representative to remain
above the selected source. -/
structure CanonicalReseedInvariant
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (fibers : CanonicalFiberFamily R slice simulator target) : Prop where
  /-- A source-reachable realization contains a canonical checkpoint in the
  same target fiber which is also reachable from the selected source. -/
  interval_core :
    ∀ {alpha beta : target.State} {source realization : simulator.State},
      target.Producible alpha →
      source ∈ fibers.reps alpha →
      target.Produces alpha beta →
      simulator.Produces source realization →
      R.represented slice realization.1 = beta.1 →
      ∃ core : simulator.State,
        core ∈ fibers.reps beta ∧
          simulator.Produces source core ∧
            simulator.Produces core realization

namespace CanonicalReseedInvariant

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {fibers : CanonicalFiberFamily R slice simulator target}

/-- Restricting a global canonical family to descendants of one canonical
source yields the hereditary tail basis required by the reseeding theorem.

The global `typed` and `forward` fields supply relative typing and continuation
closure.  Broad production transitivity keeps each lifted representative above
the selected source.  The new interval-core field is used only for relative
cofinality. -/
def tailBasis
    (invariant : CanonicalReseedInvariant R slice simulator target fibers)
    {alpha : target.State} {source : simulator.State}
    (halpha : target.Producible alpha)
    (hsource : source ∈ fibers.reps alpha) :
    CanonicalTailBasis R slice simulator target alpha source where
  source_producible := (fibers.typed halpha source hsource).1
  source_decodes := (fibers.typed halpha source hsource).2
  reps := fibers.tailReps source
  root_mem := by
    refine ⟨hsource, ?_⟩
    exact ATAM.System.FiniteProduces.toProduces simulator
      (simulator.dynamics.produces_refl source)
  typed := by
    intro beta halphaBeta state hstate
    have hbeta : target.Producible beta :=
      halpha.trans target halphaBeta
    exact ⟨hstate.2, (fibers.typed hbeta state hstate.1).2⟩
  forward := by
    intro beta gamma halphaBeta hbetaGamma state hstate
    have hbeta : target.Producible beta :=
      halpha.trans target halphaBeta
    rcases fibers.forward hbeta hbetaGamma state hstate.1 with
      ⟨finish, hfinish, hstateFinish⟩
    refine ⟨finish, ⟨hfinish, ?_⟩, hstateFinish⟩
    exact hstate.2.trans simulator hstateFinish
  cofinal := by
    intro beta realization halphaBeta hsourceRealization hdecode
    rcases invariant.interval_core halpha hsource halphaBeta
        hsourceRealization hdecode with
      ⟨core, hcore, hsourceCore, hcoreRealization⟩
    exact ⟨core, ⟨hcore, hsourceCore⟩, hsourceCore, hcoreRealization⟩

end CanonicalReseedInvariant

end Simulation
end Tile
