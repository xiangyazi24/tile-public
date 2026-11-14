/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.ConstructiveImageSound

@[expose] public section


/-!
# The paper's one-event simulation interfaces

Definition 2.2's source-facing one-event specialization says directly that
one producible simulator event induces target raw production between the two
represented assemblies.  The construction-facing C7 obligation is stronger:
it is relative to a supplied producible
target state whose raw assembly matches the represented simulator state before
the event.  This avoids using represented-image soundness to prove the very
one-step theorem from which represented-image soundness is derived.

The paper-specific theorem saying that only a completed winning tile-number
selection can change the representation belongs upstream of this semantic
interface.  Once the relative event theorem and decoded-seed witness exist,
the generic constructive-image and local-step bridges yield broad `Follows`,
including strict omega productions.
-/

set_option autoImplicit false

namespace Tile.Section4.Paper.Simulation

open Tile.ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- One actual simulator placement is either representation-neutral or is an
immediate legal target step from every supplied matching producible target
state.  No image-soundness premise occurs here. -/
def PaperOneStepCommitSound
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before →
    simulator.OneStepEvent before after →
    ∀ alpha : target.State,
      target.Producible alpha →
      alpha.1 = R.represented slice before.1 →
        R.represented slice before.1 = R.represented slice after.1 ∨
          ∃ beta : target.State,
            beta.1 = R.represented slice after.1 ∧
              target.OneStep alpha beta

/-- Minimal one-event specialization of paper Definition 2.2.  A represented
simulator event induces the paper's target production relation; the interface
accepts no externally supplied predecessor binder and builds in no
one-target-step strengthening. -/
def PaperOneEventFollowsGate
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before →
    simulator.OneStepEvent before after →
      target.RawProduces
        (R.represented slice before.1)
        (R.represented slice after.1)

/-- Binder-for-binder one-event form of the displayed Definition 2.2 clause.
The successor-producibility premise is derivable in the event form above. -/
def PaperOneEventFollowsDisplayed
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before →
    simulator.Producible after →
    simulator.OneStep before after →
      target.RawProduces
        (R.represented slice before.1)
        (R.represented slice after.1)

variable
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- Forget the event annotation while retaining its exact legal placement. -/
theorem sourceGate_oneStep_of_event
    {before after : simulator.State}
    (event : simulator.OneStepEvent before after) :
    simulator.OneStep before after := by
  rw [event.after_eq]
  exact simulator.canAttach_oneStep
    before event.position event.tile event.canAttach

/-- A genuine event from a producible state has a producible successor. -/
theorem sourceGate_after_producible
    {before after : simulator.State}
    (hbefore : simulator.Producible before)
    (event : simulator.OneStepEvent before after) :
    simulator.Producible after := by
  have hfinite : simulator.FiniteProduces before after :=
    Relation.ReflTransGen.single
      (sourceGate_oneStep_of_event (simulator := simulator) event)
  exact hbefore.trans simulator (Or.inl hfinite)

/-- The minimized event form and the displayed source form are equivalent on
the current aTAM event API. -/
theorem paperOneEventFollowsGate_iff_displayed :
    PaperOneEventFollowsGate R slice simulator target ↔
      PaperOneEventFollowsDisplayed R slice simulator target := by
  constructor
  · intro hgate before after hbefore _hafter hstep
    rcases hstep.event_nonempty simulator with ⟨event⟩
    exact hgate hbefore event
  · intro hdisplay before after hbefore event
    exact hdisplay hbefore
      (sourceGate_after_producible
        (simulator := simulator) hbefore event)
      (sourceGate_oneStep_of_event (simulator := simulator) event)

/-- The relative C7 event theorem supplies the constructive one-step bridge
without any represented-image premise. -/
theorem constructiveDecodedStep_of_paperOneStepCommitSound
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.ConstructiveImageSound.ConstructiveDecodedStep
      R slice simulator target := by
  intro before after hbefore hevent alpha halpha hdecode
  rcases hcommit hbefore hevent alpha halpha hdecode with
    hstutter | hprogress
  · refine ⟨alpha, halpha, ?_, Relation.ReflTransGen.refl⟩
    exact hdecode.trans hstutter
  · rcases hprogress with ⟨beta, hbeta, hstep⟩
    have hfinite : target.FiniteProduces alpha beta :=
      Relation.ReflTransGen.single hstep
    have hbetaProducible : target.Producible beta :=
      halpha.trans target (Or.inl hfinite)
    exact ⟨beta, hbetaProducible, hbeta, hfinite⟩

/-- Seed decoding plus relative C7 yields represented-image soundness for all
finite-or-omega simulator-producible states. -/
theorem representedImageSound_of_paperOneStepCommitSound
    (hseed : Tile.Simulation.ConstructiveImageSound.DecodedSeedWitness
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.LocalStepFollows.RepresentedImageSound
      R slice simulator target := by
  intro source hsource
  exact Tile.Simulation.ConstructiveImageSound.image_sound
    hseed (constructiveDecodedStep_of_paperOneStepCommitSound hcommit)
    source hsource

/-- The stronger relative construction interface implies the source-facing
one-event gate once represented-image soundness supplies the matching target
predecessor. -/
theorem paperOneEventFollowsGate_of_imageSound_commit
    (hsound : Tile.Simulation.LocalStepFollows.RepresentedImageSound
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    PaperOneEventFollowsGate R slice simulator target := by
  intro before after hbefore event
  obtain ⟨alpha, halpha, hdecode⟩ := hsound before hbefore
  rcases hcommit hbefore event alpha halpha hdecode with
    hstutter | hprogress
  · refine ⟨alpha, alpha, hdecode, hdecode.trans hstutter, ?_⟩
    exact ATAM.System.FiniteProduces.toProduces target
      (target.dynamics.produces_refl alpha)
  · rcases hprogress with ⟨beta, hbeta, hstep⟩
    refine ⟨alpha, beta, hdecode, hbeta, ?_⟩
    exact ATAM.System.FiniteProduces.toProduces target
      (Relation.ReflTransGen.single hstep)

/-- The decoded-seed bootstrap plus relative C7 discharges the source-facing
gate without adding image soundness to that gate's statement. -/
theorem paperOneEventFollowsGate_of_seed_commit
    (hseed : Tile.Simulation.ConstructiveImageSound.DecodedSeedWitness
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    PaperOneEventFollowsGate R slice simulator target := by
  exact paperOneEventFollowsGate_of_imageSound_commit
    (representedImageSound_of_paperOneStepCommitSound hseed hcommit)
    hcommit

/-- After image soundness has been derived, choose a matching target state and
adapt relative C7 to the generic unconditional event classifier. -/
theorem representedOneStepClassifier_of_paperOneStepCommitSound
    (hsound : Tile.Simulation.LocalStepFollows.RepresentedImageSound
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.LocalStepFollows.RepresentedOneStepClassifier
      R slice simulator target := by
  intro before after hbefore hevent
  obtain ⟨alpha, halpha, hdecode⟩ := hsound before hbefore
  rcases hcommit hbefore hevent alpha halpha hdecode with
    hstutter | hprogress
  · exact Or.inl hstutter
  · rcases hprogress with ⟨beta, hbeta, hstep⟩
    exact Or.inr ⟨alpha, beta, hdecode, hbeta, hstep⟩

/-- Given concrete decoded-seed and commit producers for the same simulator,
representation, slice, and target, the generic constructive-image and one-step
bridges imply the paper's broad source-facing `Follows` clause. -/
theorem follows_of_paperOneStepCommitSound
    (hseed : Tile.Simulation.ConstructiveImageSound.DecodedSeedWitness
      R slice simulator target)
    (hcommit : PaperOneStepCommitSound R slice simulator target) :
    Tile.Simulation.Follows R slice simulator target := by
  have hsound := representedImageSound_of_paperOneStepCommitSound
    hseed hcommit
  have hclassify := representedOneStepClassifier_of_paperOneStepCommitSound
    hsound hcommit
  exact Tile.Simulation.LocalStepFollows.follows_of_classifier
    hsound hclassify

#print axioms constructiveDecodedStep_of_paperOneStepCommitSound
#print axioms sourceGate_oneStep_of_event
#print axioms sourceGate_after_producible
#print axioms paperOneEventFollowsGate_iff_displayed
#print axioms paperOneEventFollowsGate_of_imageSound_commit
#print axioms paperOneEventFollowsGate_of_seed_commit
#print axioms representedImageSound_of_paperOneStepCommitSound
#print axioms representedOneStepClassifier_of_paperOneStepCommitSound
#print axioms follows_of_paperOneStepCommitSound

end Tile.Section4.Paper.Simulation
