/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteBlockChain
public import Tile.Blocks.CodeOnlyRepresentation
public import Tile.Simulation.CanonicalPointwise
public import Tile.Simulation.CleanConfinement
public import Tile.Simulation.PaperSimulation

@[expose] public section


/-!
# The macrostep certificate: canonical fibers from local physical facts

The semantic endgame consumes, per admissible code, a canonical pointwise
simulation, obtained by `CanonicalPointwiseSimulation.ofCertificate` from a
`CanonicalSimulationCertificate` and a `CanonicalReseedInvariant`.  Until now
the only producer of the fiber family and of the interval invariant was the
identity witness.  This file is the generic producer for a **commit-pattern
decoder**: the representation is the seal-free code decoder
`CommitPattern.codeOnlyRepresentation`, and the physical construction supplies
a global quiescence predicate together with a small set of *source-relative*
facts:

* `oneStep_progress`: from any quiescent producible source decoding to
  `alpha` and any target step `alpha → beta`, a **finite** simulator
  production reaches a quiescent state decoding to `beta`;
* `quiescent_limit`: quiescence survives the pointwise union of a chain of
  quiescent boundaries (finite birth);
* `core_projection`: below any realization reachable from a quiescent source
  sits a quiescent core, reachable from the source, from which the realization
  can still be replayed, with the same decoding.

From these the fiber fields (`inhabited`, `typed`, `forward`, `cofinal`) and
the hereditary `interval_core` follow generically.  The broad finite-or-omega
`forward` clause is the one nontrivial generic argument: the finite case is a
reflexive-transitive induction, the omega case builds a simulator
`FiniteBlockChain` boundary by boundary and uses `exists_produces_limit`
together with decoder continuity `representedOmega_limit`.

The remaining certificate fields are the existing generic bridges: the paper
one-step commit soundness gives image soundness and `Follows`, support
confinement gives clean mapping, and terminal soundness is a direct physical
field.  Local shelf facts (cell census, code present implies took, took
liveness, same-id branch neutrality) are the intended physical route to
`oneStep_progress` and `core_projection`; they are not fields here because no
generic proof consumes them.
-/

namespace Tile
namespace Simulation
namespace CommitMacrostepCertificate

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]

/-- The seal-free commit decoder of a pattern, as a macroblock representation. -/
abbrev CodeR
    (P : Blocks.CommitPattern simulatorDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))) :
    Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)) :=
  P.codeOnlyRepresentation targetDim

/-- Source-relative macrostep facts of a commit-pattern construction.  Every
field is a physical obligation; the generic theorems below consume them. -/
structure MacrostepData
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- The fixed commit pattern read by the decoder. -/
  pattern : Blocks.CommitPattern simulatorDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))
  /-- Global normal form: no in-flight growth anywhere. -/
  quiescent : simulator.State → Prop
  /-- Every pattern identifier names a target inventory tile. -/
  targetOf_mem : ∀ j : Fin pattern.targetCount, pattern.targetOf j ∈ target.tileSet
  /-- The simulator seed decodes exactly to the target seed. -/
  seed_decodes : (CodeR pattern).represented slice simulator.seed = target.seed
  /-- The simulator seed is quiescent. -/
  seed_quiescent : quiescent simulator.seedState
  /-- One target step is realized by a finite quiescent-to-quiescent
  production from every quiescent source with the right decoding. -/
  oneStep_progress :
    ∀ {alpha beta : target.State}, target.Producible alpha → target.OneStep alpha beta →
      ∀ {source : simulator.State}, simulator.Producible source → quiescent source →
        (CodeR pattern).represented slice source.1 = alpha.1 →
          ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
            quiescent finish ∧ (CodeR pattern).represented slice finish.1 = beta.1
  /-- Quiescence survives the pointwise union of quiescent boundaries. -/
  quiescent_limit :
    ∀ {initial : simulator.State} (chain : simulator.FiniteBlockChain initial),
      (∀ n, quiescent (chain.boundary n)) →
        ∀ finish : simulator.State, finish.1 = chain.limitRaw → quiescent finish
  /-- Below every realization above a quiescent source sits a quiescent core
  with the same decoding, reachable from the source, from which the realization
  is still reachable. -/
  core_projection :
    ∀ {source realization : simulator.State}, simulator.Producible source →
      quiescent source → simulator.Produces source realization →
        ∃ core : simulator.State, quiescent core ∧ simulator.Produces source core ∧
          simulator.Produces core realization ∧
            (CodeR pattern).represented slice core.1 =
              (CodeR pattern).represented slice realization.1
  /-- Every simulator placement is decoder-neutral or one legal target step. -/
  paper_commit_sound :
    Tile.Section4.Paper.Simulation.PaperOneStepCommitSound (CodeR pattern) slice simulator target
  /-- Every producible state is support-confined near its represented blocks. -/
  support_confined : ∀ source : simulator.State, simulator.Producible source →
    (CodeR pattern).SupportConfined slice source.1
  /-- Terminal simulator results decode to terminal target results. -/
  terminal_sound : ∀ source : simulator.State, simulator.Producible source →
    simulator.Terminal source → target.RawTerminal ((CodeR pattern).represented slice source.1)

/-- Limits of immutable chains depend only on the stage configurations. -/
theorem omegaChain_limit_congr {location payload : Type*}
    {chain chain' : Configuration.OmegaChain location payload}
    (h : chain.state = chain'.state) : chain.limit = chain'.limit := by
  cases chain
  cases chain'
  cases h
  rfl

namespace MacrostepData

variable {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- The representation of a macrostep datum. -/
abbrev R (M : MacrostepData (scale := scale) slice simulator target) :=
  CodeR M.pattern

/-! ## 1. Lifting target productions -/

/-- Finite target productions lift, boundary by boundary. -/
theorem liftFiniteProduces (M : MacrostepData (scale := scale) slice simulator target)
    {alpha beta : target.State} (halpha : target.Producible alpha)
    (hab : target.FiniteProduces alpha beta) {source : simulator.State}
    (hsource : simulator.Producible source) (hQ : M.quiescent source)
    (hdecode : M.R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
      M.quiescent finish ∧ M.R.represented slice finish.1 = beta.1 := by
  change Relation.ReflTransGen target.OneStep alpha beta at hab
  induction hab with
  | refl => exact ⟨source, Relation.ReflTransGen.refl, hQ, hdecode⟩
  | tail hprefix hstep ih =>
    obtain ⟨mid, hsm, hQm, hdm⟩ := ih
    obtain ⟨finish, hmf, hQf, hdf⟩ := M.oneStep_progress
      (halpha.trans target (System.FiniteProduces.toProduces target hprefix)) hstep
      (hsource.trans simulator (System.FiniteProduces.toProduces simulator hsm)) hQm hdm
    exact ⟨finish, Relation.ReflTransGen.trans hsm hmf, hQf, hdf⟩

/-- Omega target productions lift: one quiescent simulator boundary per target
stage, then the pointwise union. -/
theorem liftOmegaProduces (M : MacrostepData (scale := scale) slice simulator target)
    {alpha : target.State} (halpha : target.Producible alpha)
    (run : target.OmegaSequence alpha) {source : simulator.State}
    (hsource : simulator.Producible source) (hQ : M.quiescent source)
    (hdecode : M.R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.Produces source finish ∧
      M.quiescent finish ∧ M.R.represented slice finish.1 = (run.limitState target).1 := by
  classical
  let Good : ℕ → simulator.State → Prop := fun n s =>
    simulator.Producible s ∧ M.quiescent s ∧ M.R.represented slice s.1 = (run.state n).1
  have hstep : ∀ n (s : simulator.State), Good n s →
      ∃ s' : simulator.State, simulator.FiniteProduces s s' ∧ Good (n + 1) s' := by
    intro n s hs
    obtain ⟨hprod, hQs, hds⟩ := hs
    obtain ⟨s', hss', hQ', hd'⟩ := M.oneStep_progress
      (halpha.trans target (System.FiniteProduces.toProduces target (run.finiteProduces_state n)))
      (run.step n) hprod hQs hds
    exact ⟨s', hss', hprod.trans simulator (System.FiniteProduces.toProduces simulator hss'),
      hQ', hd'⟩
  choose next hnext using hstep
  have hstart : Good 0 source := ⟨hsource, hQ, by rw [hdecode, run.start]⟩
  let seq : ∀ n : ℕ, {s : simulator.State // Good n s} := fun n =>
    Nat.rec (motive := fun n => {s : simulator.State // Good n s}) ⟨source, hstart⟩
      (fun n p => ⟨next n p.1 p.2, (hnext n p.1 p.2).2⟩) n
  let chain : simulator.FiniteBlockChain source :=
    { boundary := fun n => (seq n).1
      boundary_zero := rfl
      block := fun n => (hnext n (seq n).1 (seq n).2).1 }
  obtain ⟨finish, hfin, hlim⟩ := chain.exists_produces_limit
  refine ⟨finish, hfin, M.quiescent_limit chain (fun n => (seq n).2.2.1) finish hlim, ?_⟩
  rw [hlim]
  change M.R.represented slice chain.toOmegaChain.limit = (run.toOmegaChain target).limit
  rw [← Blocks.Representation.representedOmega_limit]
  exact omegaChain_limit_congr (funext fun n => (seq n).2.2.2)

/-- Broad finite-or-omega target productions lift to quiescent finishes. -/
theorem liftProduces (M : MacrostepData (scale := scale) slice simulator target)
    {alpha beta : target.State} (halpha : target.Producible alpha)
    (hab : target.Produces alpha beta) {source : simulator.State}
    (hsource : simulator.Producible source) (hQ : M.quiescent source)
    (hdecode : M.R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.Produces source finish ∧
      M.quiescent finish ∧ M.R.represented slice finish.1 = beta.1 := by
  rcases hab with hfinite | ⟨run, rfl⟩
  · obtain ⟨finish, hsf, hQf, hdf⟩ := M.liftFiniteProduces halpha hfinite hsource hQ hdecode
    exact ⟨finish, System.FiniteProduces.toProduces simulator hsf, hQf, hdf⟩
  · exact M.liftOmegaProduces halpha run hsource hQ hdecode

/-! ## 2. The canonical fibers and the interval invariant -/

/-- Global normal-form representatives of a target state. -/
def reps (M : MacrostepData (scale := scale) slice simulator target)
    (alpha : target.State) : Set simulator.State :=
  {source | simulator.Producible source ∧ M.quiescent source ∧
    M.R.represented slice source.1 = alpha.1}

/-- The hereditary branch-neutral fiber family. -/
def toFibers (M : MacrostepData (scale := scale) slice simulator target) :
    CanonicalFiberFamily M.R slice simulator target where
  reps := M.reps
  inhabited := by
    intro alpha halpha
    obtain ⟨finish, hsf, hQf, hdf⟩ := M.liftProduces target.seed_producible halpha
      simulator.seed_producible M.seed_quiescent M.seed_decodes
    exact ⟨finish, simulator.seed_producible.trans simulator hsf, hQf, hdf⟩
  typed := by
    intro alpha _ source hsource
    obtain ⟨h1, -, h3⟩ := hsource
    exact ⟨h1, h3⟩
  forward := by
    intro alpha beta halpha hab source hsource
    obtain ⟨h1, h2, h3⟩ := hsource
    obtain ⟨finish, hsf, hQf, hdf⟩ := M.liftProduces halpha hab h1 h2 h3
    exact ⟨finish, ⟨h1.trans simulator hsf, hQf, hdf⟩, hsf⟩
  cofinal := by
    intro alpha realization _ hreal hdecode
    obtain ⟨core, hQ, hsc, hcr, hsame⟩ :=
      M.core_projection simulator.seed_producible M.seed_quiescent hreal
    exact ⟨core, ⟨simulator.seed_producible.trans simulator hsc, hQ, hsame.trans hdecode⟩, hcr⟩

/-- The interval invariant is one application of the projection field. -/
theorem toInvariant (M : MacrostepData (scale := scale) slice simulator target) :
    CanonicalReseedInvariant M.R slice simulator target M.toFibers where
  interval_core := by
    intro alpha beta source realization _ hsource _ hsr hdecode
    obtain ⟨h1, h2, -⟩ := hsource
    obtain ⟨core, hQ, hsc, hcr, hsame⟩ := M.core_projection h1 h2 hsr
    exact ⟨core, ⟨h1.trans simulator hsc, hQ, hsame.trans hdecode⟩, hsc, hcr⟩

/-! ## 3. The remaining certificate fields -/

/-- The code representation ranges in the target inventory. -/
theorem rangeIn_target (M : MacrostepData (scale := scale) slice simulator target) :
    M.R.RangeIn target.tileSet := by
  intro content tile hdecode
  obtain ⟨id, -, rfl⟩ := (M.pattern.codeOnlyDecode_eq_some_iff).mp hdecode
  exact M.targetOf_mem id

/-- The decoded seed witness consumed by the paper one-step bridge. -/
theorem decodedSeedWitness (M : MacrostepData (scale := scale) slice simulator target) :
    ConstructiveImageSound.DecodedSeedWitness M.R slice simulator target :=
  ⟨target.seedState, target.seed_producible, M.seed_decodes.symm⟩

theorem image_sound (M : MacrostepData (scale := scale) slice simulator target) :
    ∀ source : simulator.State, simulator.Producible source →
      target.RawProducible (M.R.represented slice source.1) :=
  Tile.Section4.Paper.Simulation.representedImageSound_of_paperOneStepCommitSound
    M.decodedSeedWitness M.paper_commit_sound

theorem follows (M : MacrostepData (scale := scale) slice simulator target) :
    Follows M.R slice simulator target :=
  Tile.Section4.Paper.Simulation.follows_of_paperOneStepCommitSound
    M.decodedSeedWitness M.paper_commit_sound

theorem clean (M : MacrostepData (scale := scale) slice simulator target) :
    ∀ source : simulator.State, simulator.Producible source →
      M.R.MapsCleanly slice source.1 :=
  fun source hsource => (M.support_confined source hsource).mapsCleanly

/-- **The canonical simulation certificate of a macrostep datum.** -/
def toCertificate (M : MacrostepData (scale := scale) slice simulator target) :
    CanonicalSimulationCertificate M.R slice simulator target where
  image_sound := M.image_sound
  terminal_sound := M.terminal_sound
  clean := M.clean
  follows := M.follows
  fibers := M.toFibers

/-- The interval invariant re-indexed to the certificate's fiber field. -/
theorem toCertificateInvariant (M : MacrostepData (scale := scale) slice simulator target) :
    CanonicalReseedInvariant M.R slice simulator target M.toCertificate.fibers :=
  M.toInvariant

end MacrostepData

/-- **The canonical pointwise simulation of a packed target** from a macrostep
datum on a programmed platform. -/
def toPointwise {platform : TilePlatform simulatorDim SimulatorLabel} {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {packed : PackedSystem.{u} targetDim} {simulator : System simulatorDim SimulatorLabel}
    (M : MacrostepData (scale := scale) slice simulator packed.system)
    (programmed : platform.ProgramsAt temperature simulator) :
    CanonicalPointwiseSimulation platform temperature slice packed :=
  CanonicalPointwiseSimulation.ofCertificate programmed M.toCertificate M.toCertificateInvariant

end CommitMacrostepCertificate
end Simulation
end Tile

#print axioms Tile.Simulation.CommitMacrostepCertificate.MacrostepData.liftProduces
#print axioms Tile.Simulation.CommitMacrostepCertificate.MacrostepData.toFibers
#print axioms Tile.Simulation.CommitMacrostepCertificate.MacrostepData.toInvariant
#print axioms Tile.Simulation.CommitMacrostepCertificate.MacrostepData.toCertificate
#print axioms Tile.Simulation.CommitMacrostepCertificate.toPointwise
