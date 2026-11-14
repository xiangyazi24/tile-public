/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.AnchorMacrostep

/-!
# The build obligation splits at the handoff

`AnchorBuildOneBlock` is the hardest of the campaign's residuals: from a
checkpoint whose image is `alpha`, every legal target attachment must be
realizable by a finite simulator production ending at another checkpoint.  It
is one statement covering the whole of a macrostep -- the parent's output
superside, the child's input superside, its probe, the competition, the return
path, and the selection row.

It does not have to stay one statement.  The construction has an obvious seam:
the moment the child macroblock stops being empty.  Before it, everything
happens in the parent and the image does not move; after it, everything happens
in the child and ends with the child's anchor.

`AnchorBuildStages` is that seam, with the interface left open.  `Launched` is
whatever the construction wants to call "the block over `y` has been started,
for the target tile `t`, by a parent that already decodes"; the two fields then
say that a checkpoint can always reach a launched state without moving its
image, and that a launched state can always be run to the next checkpoint with
the image advanced by exactly that one target placement.

Nothing here is physics.  The point is that the two halves are about disjoint
parts of the construction and can be attacked separately, and that the
statement of the seam is forced to be written down.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM
open Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {anchor : Blocks.Offset simulatorDim scale}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- **One macrostep, cut at the handoff.** -/
structure AnchorBuildStages
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) where
  /-- The seam.  `Launched y t s` is read as: in `s`, the macroblock over `y`
  has been started by a parent that already decodes, and started in a way that
  still admits the target tile `t`. -/
  Launched : Geometry.Position targetDim →
    TileType targetDim (GluePort TargetLabel) → simulator.State → Prop
  /-- **The parent half.**  A checkpoint can reach a launched state without
  moving its image or leaving the checkpoint set.  This is the output
  superside: the parent block over some neighbour of `y` finishes its side and
  the child's input superside appears. -/
  handoff : ∀ (alpha : target.State), target.Producible alpha →
    ∀ (y : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel)),
      target.CanAttach alpha y t →
      ∀ source : simulator.State, simulator.Producible source →
        R.AnchorDecoded slice anchor source.1 →
        R.represented slice source.1 = alpha.1 →
          ∃ launched : simulator.State,
            simulator.FiniteProduces source launched ∧
              R.AnchorDecoded slice anchor launched.1 ∧
                R.represented slice launched.1 = alpha.1 ∧
                  Launched y t launched
  /-- **The child half.**  A launched state can be run to the next checkpoint,
  with the image advanced by exactly the one target placement.  This is the
  probe, the competition, the return path, the selection row and the anchor. -/
  commit : ∀ (alpha : target.State), target.Producible alpha →
    ∀ (y : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel)),
      target.CanAttach alpha y t →
    ∀ launched : simulator.State, simulator.Producible launched →
      R.AnchorDecoded slice anchor launched.1 →
      R.represented slice launched.1 = alpha.1 →
      Launched y t launched →
        ∃ finish : simulator.State,
          simulator.FiniteProduces launched finish ∧
            R.AnchorDecoded slice anchor finish.1 ∧
              R.represented slice finish.1 = alpha.1.place y t

namespace AnchorBuildStages

/-- **The build obligation, from the two halves.** -/
theorem anchorBuildOneBlock (D : AnchorBuildStages R slice anchor simulator target) :
    AnchorBuildOneBlock R slice anchor simulator target := by
  intro alpha halpha y t hattach source hsource hQ hdecode _
  obtain ⟨launched, hreach, hlaunchedQ, hlaunchedDecode, hlaunched⟩ :=
    D.handoff alpha halpha y t hattach source hsource hQ hdecode
  obtain ⟨finish, hrun, hfinishQ, hfinishDecode⟩ :=
    D.commit alpha halpha y t hattach launched
      (System.Produces.trans simulator hsource (Or.inl hreach))
      hlaunchedQ hlaunchedDecode hlaunched
  exact ⟨finish, hreach.trans hrun, hfinishQ, hfinishDecode⟩

end AnchorBuildStages

/-! ## The seam is not free -/

/-- Taking the seam to be "nothing has happened" turns the parent half into a
triviality and makes the child half the whole obligation again.  Recorded so
that the split is never mistaken for progress on its own. -/
def anchorBuildStages_trivialSeam
    (build : AnchorBuildOneBlock R slice anchor simulator target)
    (vacant : ∀ (alpha : target.State) (y : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel)),
      target.CanAttach alpha y t →
      ∀ source : simulator.State, R.AnchorDecoded slice anchor source.1 →
        R.represented slice source.1 = alpha.1 →
        source.1 (Blocks.cellOf scale (slice.embed y) anchor) = none) :
    AnchorBuildStages R slice anchor simulator target where
  Launched := fun _ _ _ => True
  handoff := by
    intro alpha _ _ _ _ source _ hQ hdecode
    exact ⟨source, simulator.dynamics.produces_refl source, hQ, hdecode, trivial⟩
  commit := by
    intro alpha halpha y t hattach launched hlaunched hQ hdecode _
    obtain ⟨finish, hrun, hfinishQ, hfinishDecode⟩ :=
      build alpha halpha y t hattach launched hlaunched hQ hdecode
        (vacant alpha y t hattach launched hQ hdecode)
    exact ⟨finish, hrun, hfinishQ, hfinishDecode⟩

end Simulation
end Tile

namespace Tile.Simulation
#check AnchorBuildStages
#check AnchorBuildStages.anchorBuildOneBlock

#print axioms AnchorBuildStages.anchorBuildOneBlock
#print axioms anchorBuildStages_trivialSeam
end Tile.Simulation
