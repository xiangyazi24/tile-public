/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Blocks.BlockLocality
public import Tile.Simulation.PaperSimulation

@[expose] public section


/-!
# Paper one-step commit soundness for an arbitrary block representation

`Tile.Simulation.CodeOnlyCommitSound` reduces the paper's one-step commit
soundness to one physical obligation, but only for the code-only decoder of a
`Blocks.CommitPattern`.  Nothing in that argument is special to commit
patterns: the two decoder-neutral branches follow from block locality
(`Tile.Section4.K7` : one placement can change at most one represented target
coordinate) and from the validity field of `Blocks.Representation`, which is
exactly monotonicity.

This module runs that argument for an arbitrary `Blocks.Representation`, so the
compiled trace decoder of `Tile.Section4.Paper.CompilerC7` is covered as well.
What is left is `CommitAttachable`: whenever one placement resolves a block
from undecoded to a target tile, that tile attaches in every producible target
state carrying the before-image.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation
namespace RepresentationCommitSound

open ATAM Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  (R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel)))
  (slice : Blocks.SliceEmbedding targetDim simulatorDim)
  (simulator : System simulatorDim SimulatorLabel)
  (target : System targetDim TargetLabel)

/-- **The physical obligation.**  A placement that resolves block `x` from
undecoded to the target tile `t` names a tile attachable at `x` in every
producible target state whose contents are the before-image. -/
def CommitAttachable : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.OneStepEvent before after →
    simulator.Producible before →
    ∀ (x : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel)),
      R.represented slice before.1 x = none →
      R.represented slice after.1 x = some t →
      ∀ alpha : target.State, target.Producible alpha →
        alpha.1 = R.represented slice before.1 →
          target.CanAttach alpha x t

/-- The placed assembly of a one-step event. -/
theorem event_after_val {before after : simulator.State}
    (event : simulator.OneStepEvent before after) :
    after.1 = before.1.place event.position event.tile := by
  obtain ⟨p, t, hc, rfl⟩ := event
  exact System.attachState_val simulator before p t hc

/-- A one-step event extends the assembly. -/
theorem event_isSubconfiguration {before after : simulator.State}
    (event : simulator.OneStepEvent before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  have hafter := event_after_val simulator event
  have hvac : before.1 event.position = none := event.canAttach.2.1
  intro q a hq
  rw [hafter]
  by_cases hqp : q = event.position
  · subst hqp
    rw [hvac] at hq
    cases hq
  · rw [Configuration.place_of_ne _ _ hqp]
    exact hq

/-- **Paper one-step commit soundness of an arbitrary block representation**
from the commit obligation.  The neutral branches use only block locality and
representation monotonicity. -/
theorem paperOneStepCommitSound_of_commitAttachable
    (h : CommitAttachable R slice simulator target) :
    Tile.Section4.Paper.Simulation.PaperOneStepCommitSound R slice simulator target := by
  intro before after hbefore event alpha halpha hdecode
  have hafter : after.1 = before.1.place event.position event.tile :=
    event_after_val simulator event
  have hsub : Configuration.IsSubconfiguration before.1 after.1 :=
    event_isSubconfiguration simulator event
  by_cases hall : ∀ y, R.represented slice after.1 y = R.represented slice before.1 y
  · exact Or.inl (funext hall).symm
  · right
    push_neg at hall
    obtain ⟨x, hx⟩ := hall
    have hbeforeX : R.represented slice before.1 x = none := by
      cases hb : R.represented slice before.1 x with
      | none => rfl
      | some v =>
          have hkeep := R.represented_mono slice hsub x v hb
          rw [hb] at hx
          exact absurd hkeep hx
    cases ha : R.represented slice after.1 x with
    | none =>
        rw [ha, hbeforeX] at hx
        exact absurd rfl hx
    | some t =>
        have hcan := h event hbefore x t hbeforeX ha alpha halpha hdecode
        refine ⟨target.attachState alpha x t hcan, ?_,
          target.canAttach_oneStep alpha x t hcan⟩
        rw [System.attachState_val, hdecode]
        funext y
        by_cases hy : y = x
        · subst hy
          rw [Configuration.place_same, ha]
        · rw [Configuration.place_of_ne _ _ hy]
          by_contra hne
          refine hy ?_
          refine Tile.Section4.K7.represented_place_changes_at_most_one
            R slice before.1 event.position event.tile ?_ ?_
          · rw [← hafter]
            exact Ne.symm hne
          · rw [← hafter]
            exact hx

end RepresentationCommitSound
end Simulation
end Tile

namespace Tile.Simulation.RepresentationCommitSound
#print axioms CommitAttachable
#print axioms event_after_val
#print axioms event_isSubconfiguration
#print axioms paperOneStepCommitSound_of_commitAttachable
end Tile.Simulation.RepresentationCommitSound
