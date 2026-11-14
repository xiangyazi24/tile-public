/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SingletonRoot
public import Tile.Simulation.Reseed

@[expose] public section


/-!
# Lifting canonical singleton-seed simulations to arbitrary finite seeds

Section 4 of Meunier--Patitz--Summers--Theyssier--Winslow--Woods constructs
simulator seeds only for singleton-seed target systems.  A black-box
`PointwiseSimulation` of those targets does not imply the corresponding
finite-seed statement: an arbitrary realization of a larger target seed may
have made an irreversible branch choice.

This module isolates the exact extra producer needed by the strongest repair.
A `CanonicalPointwiseSimulation` supplies a hereditary canonical tail basis at
every target state reachable from the singleton seed.  The original finite
target seed can then be grown from one of its tiles, lifted to a canonical
simulator state, and made the distinguished simulator seed.  The generic
reseeding theorem preserves every clause of full simulation.

The result below is a conditional bridge.  It does not construct the fixed
universal platform, its compiler, or the canonical bases required by the
positive Section 4 reconstruction.  Those remain construction obligations;
this file proves that, once supplied for singleton seeds, no separate
multi-macrotile seed geometry is needed to cover the standard finite-seed
aTAM class.
-/

namespace Tile
namespace Simulation

open ATAM

universe u v

/-! ## 1. Canonical pointwise simulations -/

/-- A full target-specific simulation together with a hereditary canonical
tail basis at every target state reachable from the distinguished seed.

The additional field is deliberately stronger than Definition 2.3.  Its
representatives must be reachable from one chosen source state, closed under
all target continuations, and coinitial in every decoding fiber above that
state.  These are construction facts needed for sound reseeding, not extra
semantic axioms of the aTAM. -/
structure CanonicalPointwiseSimulation
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (target : PackedSystem.{u} targetDim) where
  /-- The ordinary target-specific output: scale, initialized simulator,
  representation, and complete simulation proof. -/
  pointwise : PointwiseSimulation platform temperature slice target
  /-- Every target state reachable from the original seed has a simulator
  realization carrying a hereditary canonical tail basis.  The witness is
  proposition-valued because the finite-seed semantic theorem needs only its
  existence at the one target seed being lifted.  Computing the compiled
  scale, simulator seed, and representation is a separate compiler
  obligation and is not encoded by selecting representatives here. -/
  canonicalTail :
    ∀ alpha : target.system.State, target.system.Producible alpha →
      Nonempty (Σ source : pointwise.simulator.State,
        CanonicalTailBasis pointwise.representation slice
          pointwise.simulator target.system alpha source)

/-- Pointwise universality strengthened by canonical tail bases at every
reachable target state.  This is the reusable semantic output expected from
the positive construction before finite-seed lifting. -/
def CanonicalPointwiseUniversalAt
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  ∀ target, targetClass target →
    Nonempty (CanonicalPointwiseSimulation platform temperature slice target)

/-- Forgetting the canonical tail producer yields ordinary pointwise
universality for the same target class. -/
theorem CanonicalPointwiseUniversalAt.toPointwiseUniversalAt
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {targetClass : PackedSystem.{u} targetDim → Prop}
    (huniversal : CanonicalPointwiseUniversalAt
      platform temperature slice targetClass) :
    PointwiseUniversalAt platform temperature slice targetClass := by
  intro target htarget
  rcases huniversal target htarget with ⟨certified⟩
  exact ⟨certified.pointwise⟩

/-! ## 2. The strongest finite-seed lift -/

/-- Canonical singleton-seed universality implies ordinary universality for
every finite stable temperature-one target seed.

For a target `T`, choose one occupied seed tile and grow the complete seed in
the singleton-rooted presentation `T₀`.  The canonical producer at that
reached target state supplies a simulator source whose selected tail
representatives are future-complete.  Reseeding both systems there preserves
full simulation, while reseeding `T₀` at the grown state recovers `T` exactly.

This is a pointwise semantic theorem.  An executable compiler must additionally
compute and serialize the chosen simulator source; a post-hoc existential
choice of that finite seed does not establish the paper's computability claim.

The theorem is dimension-generic.  Its intended application takes a fixed
three-dimensional temperature-one platform, the planar embedding, and
two-dimensional targets. -/
theorem CanonicalPointwiseUniversalAt.finiteSeed_of_singleton
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    (huniversal : CanonicalPointwiseUniversalAt.{u, v} platform 1 slice
      SingletonSeedTemperatureOneATAM.{u}) :
    PointwiseUniversalAt platform 1 slice
      FiniteSeedTemperatureOneATAM.{u} := by
  intro target htarget
  let T := target.system
  have htemperature : T.TemperatureOne := htarget.1
  rcases ATAM.System.SingletonRoot.exists_singleton_rooting T htemperature with
    ⟨root, rootTile, hroot, _hglue, _htileSet, _htemperature,
      hsingleton, _hseedRaw, hseedRun⟩
  let T₀ : System targetDim target.Label :=
    ATAM.System.SingletonRoot.system T htemperature hroot
  let alpha : T₀.State :=
    ATAM.System.SingletonRoot.originalSeedState T htemperature hroot
  let rootedTarget : PackedSystem.{u} targetDim := {
    Label := target.Label
    labelDecidableEq := target.labelDecidableEq
    system := T₀ }
  have hrootedClass : SingletonSeedTemperatureOneATAM rootedTarget := by
    constructor
    · exact ATAM.System.SingletonRoot.system_temperatureOne
        T htemperature hroot
    · exact ⟨root, hsingleton⟩
  rcases huniversal rootedTarget hrootedClass with ⟨certified⟩
  have halphaProducible : T₀.Producible alpha :=
    ATAM.System.FiniteProduces.toProduces T₀ hseedRun
  rcases certified.canonicalTail alpha halphaProducible with
    ⟨⟨source, basis⟩⟩
  have halphaFinite : alpha.1.support.Finite := by
    simpa [alpha] using T.seed_finite
  let hsourceFinite : source.1.support.Finite :=
    basis.source_finite certified.pointwise.simulates halphaFinite
  have htargetSystem : T₀.reseed alpha halphaFinite = T := by
    exact ATAM.System.SingletonRoot.reseed_originalSeed_eq
      T htemperature hroot halphaFinite
  have hsimulates :
      Simulates certified.pointwise.representation slice
        (certified.pointwise.simulator.reseed source hsourceFinite)
        (T₀.reseed alpha halphaFinite) :=
    CanonicalTailBasis.Simulates.reseed_of_canonicalTail
      certified.pointwise.simulates basis halphaFinite
  refine ⟨{
    scale := certified.pointwise.scale
    simulator := certified.pointwise.simulator.reseed source hsourceFinite
    programmed := certified.pointwise.programmed.reseed source hsourceFinite
    representation := certified.pointwise.representation
    simulates := ?_ }⟩
  rw [htargetSystem] at hsimulates
  exact hsimulates

end Simulation
end Tile
