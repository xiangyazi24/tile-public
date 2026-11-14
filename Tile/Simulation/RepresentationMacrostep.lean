/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CommitMacrostepCertificate

@[expose] public section


/-!
# The macrostep certificate over an arbitrary representation

`CommitMacrostepCertificate` builds the whole bridge from local physical facts
to a canonical pointwise simulation, and it does so for a commit-pattern
decoder.  Reading it closely, only one of its theorems actually looks at the
pattern: `rangeIn_target`, which needs the pattern's identifiers to name target
tiles.  Every other proof -- the finite lift, the omega lift, the fibers, the
interval invariant, image soundness, `Follows`, cleanliness -- mentions the
representation only through `represented`.

So the commit pattern was never the interface, and this file says so in the
type: the same obligations over an arbitrary `Blocks.Representation`, with the
range condition promoted from a derived theorem to a field, yield the same
certificate and the same pointwise simulation.

Why it matters here rather than as tidying: the construction's decoder is
shaping up to be a traced one -- an anchor cell naming the winning superside
and a walk that follows that winner's own structure -- which is not a commit
pattern at all.  Without this file that decoder could not reach the endgame no
matter what was proved about it.

`ofCommit` keeps the existing route: a commit-pattern macrostep datum is one of
these, with its own `rangeIn_target` supplying the new field, so nothing that
already depends on the pattern route has to move.
-/

namespace Tile
namespace Simulation
namespace RepresentationMacrostep

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel : Type v} {TargetLabel : Type u}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  [DecidableEq (TileType simulatorDim (GluePort SimulatorLabel))]

/-- Macroblock representations of the shape the endgame consumes. -/
abbrev Rep (simulatorDim targetDim : ℕ) (scale : ℕ+)
    (SimulatorLabel : Type v) (TargetLabel : Type u) :=
  Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))

/-- Source-relative macrostep facts, stated over an arbitrary representation.
Every field is a physical obligation; the theorems below consume them. -/
structure Macrostep
    (R : Rep simulatorDim targetDim scale SimulatorLabel TargetLabel)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- Decoded tiles are target inventory tiles. -/
  rangeIn : R.RangeIn target.tileSet
  /-- Global normal form: no in-flight growth anywhere. -/
  quiescent : simulator.State → Prop
  /-- The simulator seed decodes exactly to the target seed. -/
  seed_decodes : R.represented slice simulator.seed = target.seed
  /-- The simulator seed is quiescent. -/
  seed_quiescent : quiescent simulator.seedState
  /-- One target step is realized by a finite quiescent-to-quiescent
  production from every quiescent source with the right decoding. -/
  oneStep_progress :
    ∀ {alpha beta : target.State}, target.Producible alpha → target.OneStep alpha beta →
      ∀ {source : simulator.State}, simulator.Producible source → quiescent source →
        R.represented slice source.1 = alpha.1 →
          ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
            quiescent finish ∧ R.represented slice finish.1 = beta.1
  /-- Quiescence survives the pointwise union of quiescent boundaries. -/
  quiescent_limit :
    ∀ {initial : simulator.State} (chain : simulator.FiniteBlockChain initial),
      (∀ n, quiescent (chain.boundary n)) →
        ∀ finish : simulator.State, finish.1 = chain.limitRaw → quiescent finish
  /-- Below every realization above a quiescent source sits a quiescent core
  with the same decoding. -/
  core_projection :
    ∀ {source realization : simulator.State}, simulator.Producible source →
      quiescent source → simulator.Produces source realization →
        ∃ core : simulator.State, quiescent core ∧ simulator.Produces source core ∧
          simulator.Produces core realization ∧
            R.represented slice core.1 = R.represented slice realization.1
  /-- Every simulator placement is decoder-neutral or one legal target step. -/
  paper_commit_sound :
    Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice simulator target
  /-- Every producible state maps cleanly under the representation. -/
  clean : ∀ source : simulator.State, simulator.Producible source →
    R.MapsCleanly slice source.1
  /-- Terminal simulator results decode to terminal target results. -/
  terminal_sound : ∀ source : simulator.State, simulator.Producible source →
    simulator.Terminal source → target.RawTerminal (R.represented slice source.1)

namespace Macrostep

variable {R : Rep simulatorDim targetDim scale SimulatorLabel TargetLabel}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-! ## 1. Lifting target productions -/

/-- Finite target productions lift, boundary by boundary. -/
theorem liftFinite (M : Macrostep R slice simulator target)
    {alpha beta : target.State} (halpha : target.Producible alpha)
    (hab : target.FiniteProduces alpha beta) {source : simulator.State}
    (hsource : simulator.Producible source) (hQ : M.quiescent source)
    (hdecode : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
      M.quiescent finish ∧ R.represented slice finish.1 = beta.1 := by
  change Relation.ReflTransGen target.OneStep alpha beta at hab
  induction hab with
  | refl => exact ⟨source, Relation.ReflTransGen.refl, hQ, hdecode⟩
  | tail hprefix hstep ih =>
    obtain ⟨mid, hsm, hQm, hdm⟩ := ih
    obtain ⟨finish, hmf, hQf, hdf⟩ := M.oneStep_progress
      (halpha.trans target (System.FiniteProduces.toProduces target hprefix)) hstep
      (hsource.trans simulator (System.FiniteProduces.toProduces simulator hsm)) hQm hdm
    exact ⟨finish, Relation.ReflTransGen.trans hsm hmf, hQf, hdf⟩

/-- Omega target productions lift: one quiescent boundary per target stage,
then the pointwise union. -/
theorem liftOmega (M : Macrostep R slice simulator target)
    {alpha : target.State} (halpha : target.Producible alpha)
    (run : target.OmegaSequence alpha) {source : simulator.State}
    (hsource : simulator.Producible source) (hQ : M.quiescent source)
    (hdecode : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.Produces source finish ∧
      M.quiescent finish ∧ R.represented slice finish.1 = (run.limitState target).1 := by
  classical
  let Good : ℕ → simulator.State → Prop := fun n s =>
    simulator.Producible s ∧ M.quiescent s ∧ R.represented slice s.1 = (run.state n).1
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
  change R.represented slice chain.toOmegaChain.limit = (run.toOmegaChain target).limit
  rw [← Blocks.Representation.representedOmega_limit]
  exact CommitMacrostepCertificate.omegaChain_limit_congr
    (funext fun n => (seq n).2.2.2)

/-- Broad finite-or-omega target productions lift to quiescent finishes. -/
theorem lift (M : Macrostep R slice simulator target)
    {alpha beta : target.State} (halpha : target.Producible alpha)
    (hab : target.Produces alpha beta) {source : simulator.State}
    (hsource : simulator.Producible source) (hQ : M.quiescent source)
    (hdecode : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.Produces source finish ∧
      M.quiescent finish ∧ R.represented slice finish.1 = beta.1 := by
  rcases hab with hfinite | ⟨run, rfl⟩
  · obtain ⟨finish, hsf, hQf, hdf⟩ := M.liftFinite halpha hfinite hsource hQ hdecode
    exact ⟨finish, System.FiniteProduces.toProduces simulator hsf, hQf, hdf⟩
  · exact M.liftOmega halpha run hsource hQ hdecode

/-! ## 2. The canonical fibers and the interval invariant -/

/-- Global normal-form representatives of a target state. -/
def normalForms (M : Macrostep R slice simulator target)
    (alpha : target.State) : Set simulator.State :=
  {source | simulator.Producible source ∧ M.quiescent source ∧
    R.represented slice source.1 = alpha.1}

/-- The hereditary branch-neutral fiber family. -/
def fibers (M : Macrostep R slice simulator target) :
    CanonicalFiberFamily R slice simulator target where
  reps := M.normalForms
  inhabited := by
    intro alpha halpha
    obtain ⟨finish, hsf, hQf, hdf⟩ := M.lift target.seed_producible halpha
      simulator.seed_producible M.seed_quiescent M.seed_decodes
    exact ⟨finish, simulator.seed_producible.trans simulator hsf, hQf, hdf⟩
  typed := by
    intro alpha _ source hsource
    obtain ⟨h1, -, h3⟩ := hsource
    exact ⟨h1, h3⟩
  forward := by
    intro alpha beta halpha hab source hsource
    obtain ⟨h1, h2, h3⟩ := hsource
    obtain ⟨finish, hsf, hQf, hdf⟩ := M.lift halpha hab h1 h2 h3
    exact ⟨finish, ⟨h1.trans simulator hsf, hQf, hdf⟩, hsf⟩
  cofinal := by
    intro alpha realization _ hreal hdecode
    obtain ⟨core, hQ, hsc, hcr, hsame⟩ :=
      M.core_projection simulator.seed_producible M.seed_quiescent hreal
    exact ⟨core, ⟨simulator.seed_producible.trans simulator hsc, hQ, hsame.trans hdecode⟩, hcr⟩

/-- The interval invariant is one application of the projection field. -/
theorem invariant (M : Macrostep R slice simulator target) :
    CanonicalReseedInvariant R slice simulator target M.fibers where
  interval_core := by
    intro alpha beta source realization _ hsource _ hsr hdecode
    obtain ⟨h1, h2, -⟩ := hsource
    obtain ⟨core, hQ, hsc, hcr, hsame⟩ := M.core_projection h1 h2 hsr
    exact ⟨core, ⟨h1.trans simulator hsc, hQ, hsame.trans hdecode⟩, hsc, hcr⟩

/-! ## 3. The remaining certificate fields -/

theorem seedWitness (M : Macrostep R slice simulator target) :
    ConstructiveImageSound.DecodedSeedWitness R slice simulator target :=
  ⟨target.seedState, target.seed_producible, M.seed_decodes.symm⟩

theorem imageSound (M : Macrostep R slice simulator target) :
    ∀ source : simulator.State, simulator.Producible source →
      target.RawProducible (R.represented slice source.1) :=
  Tile.Section4.Paper.Simulation.representedImageSound_of_paperOneStepCommitSound
    M.seedWitness M.paper_commit_sound

theorem followsTarget (M : Macrostep R slice simulator target) :
    Follows R slice simulator target :=
  Tile.Section4.Paper.Simulation.follows_of_paperOneStepCommitSound
    M.seedWitness M.paper_commit_sound

theorem cleanly (M : Macrostep R slice simulator target) :
    ∀ source : simulator.State, simulator.Producible source →
      R.MapsCleanly slice source.1 :=
  M.clean

/-- **The canonical simulation certificate over an arbitrary representation.** -/
def certificate (M : Macrostep R slice simulator target) :
    CanonicalSimulationCertificate R slice simulator target where
  image_sound := M.imageSound
  terminal_sound := M.terminal_sound
  clean := M.cleanly
  follows := M.followsTarget
  fibers := M.fibers

theorem certificateInvariant (M : Macrostep R slice simulator target) :
    CanonicalReseedInvariant R slice simulator target M.certificate.fibers :=
  M.invariant

end Macrostep

/-- **The canonical pointwise simulation**, over any representation. -/
def toPointwise {platform : TilePlatform simulatorDim SimulatorLabel} {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {packed : PackedSystem.{u} targetDim} {simulator : System simulatorDim SimulatorLabel}
    {R : Rep simulatorDim targetDim scale SimulatorLabel packed.Label}
    (M : Macrostep R slice simulator packed.system)
    (programmed : platform.ProgramsAt temperature simulator) :
    CanonicalPointwiseSimulation platform temperature slice packed :=
  CanonicalPointwiseSimulation.ofCertificate programmed M.certificate M.certificateInvariant

/-- The commit-pattern route is a special case, so nothing that already depends
on it has to move. -/
def ofCommit {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    (M : CommitMacrostepCertificate.MacrostepData (scale := scale) slice simulator target) :
    Macrostep M.R slice simulator target where
  rangeIn := M.rangeIn_target
  quiescent := M.quiescent
  seed_decodes := M.seed_decodes
  seed_quiescent := M.seed_quiescent
  oneStep_progress := M.oneStep_progress
  quiescent_limit := M.quiescent_limit
  core_projection := M.core_projection
  paper_commit_sound := M.paper_commit_sound
  clean := M.clean
  terminal_sound := M.terminal_sound

end RepresentationMacrostep
end Simulation
end Tile

namespace Tile.Simulation.RepresentationMacrostep
#print axioms Macrostep.liftOmega
#print axioms Macrostep.fibers
#print axioms Macrostep.certificate
#print axioms toPointwise
#print axioms ofCommit
end Tile.Simulation.RepresentationMacrostep
