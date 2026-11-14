/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.DecodedCore

@[expose] public section


/-!
# One target step, from an empty macroblock

`oneStep_progress` is the field that looks least like the paper.  The paper's
Definition 2.3 selects, for each target assembly, a set of representatives and
asks that the next target step be realizable from each of them; the field here
asks that it be realizable from *every* quiescent state with the right image.
Those differ, and the difference is not cosmetic: over arbitrary producible
states the universal form is false for this construction.  A macroblock whose
probe has already claimed the centre but whose selection row has not finished
still decodes to empty, yet its centre race is decided forever, so a target tile
that is legal only through a different neighbour can no longer be realized from
it.

The fully decoded normal form is exactly the repair.  In such a state a target
cell that does not decode has an entirely empty macroblock -- not an unclaimed
centre, no tiles at all -- so no race has been decided there and no continuation
has been excluded.  That is the branch-neutrality the universal form needs, and
it is a theorem here rather than an assumption.

This file spends it.  `oneStep_progress_of_buildOneBlock` hands the construction
the emptiness of the target cell's macroblock for free, and leaves it exactly
one obligation: grow that empty block into a decoded one representing the tile
the target step places, ending fully decoded.  Every quantifier over races,
schedules and interleavings has already been discharged.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {simulator : System simulatorDim SimulatorLabel}
  {target : System targetDim TargetLabel}

/-- **The obligation, with the empty block supplied.**

From a fully decoded simulator state whose image is `alpha`, whose macroblock at
the target cell `y` is entirely vacant, and a legal target attachment of `t` at
`y`, grow to a fully decoded state whose image is `alpha` plus `t` at `y`. -/
def BuildOneBlock
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ (alpha : target.State), target.Producible alpha →
    ∀ (y : Geometry.Position targetDim)
      (t : TileType targetDim (GluePort TargetLabel)),
      target.CanAttach alpha y t →
      ∀ (source : simulator.State), simulator.Producible source →
        R.FullyDecoded slice source.1 →
        R.represented slice source.1 = alpha.1 →
        (∀ cell : Geometry.Position simulatorDim,
          Blocks.blockIndex scale cell = slice.embed y →
            Configuration.Vacant source.1 cell) →
          ∃ finish : simulator.State,
            simulator.FiniteProduces source finish ∧
              R.FullyDecoded slice finish.1 ∧
                R.represented slice finish.1 = alpha.1.place y t

/-- **The macroblock of the next target cell is empty.**  This is the whole
value of the normal form for this field, and it is a theorem, not a hypothesis
on the construction. -/
theorem vacant_block_of_canAttach
    {alpha : target.State} {y : Geometry.Position targetDim}
    {t : TileType targetDim (GluePort TargetLabel)}
    (hattach : target.CanAttach alpha y t)
    {source : simulator.State}
    (hquiescent : R.FullyDecoded slice source.1)
    (hdecode : R.represented slice source.1 = alpha.1)
    (cell : Geometry.Position simulatorDim)
    (hcell : Blocks.blockIndex scale cell = slice.embed y) :
    Configuration.Vacant source.1 cell := by
  refine hquiescent.vacant_of_not_represented ?_ hcell
  rw [hdecode]
  exact hattach.2.1

/-- **`oneStep_progress` for the fully decoded normal form.** -/
theorem oneStep_progress_of_buildOneBlock
    (hbuild : BuildOneBlock R slice simulator target)
    {alpha beta : target.State} (halpha : target.Producible alpha)
    (hstep : target.OneStep alpha beta)
    {source : simulator.State} (hsource : simulator.Producible source)
    (hquiescent : R.FullyDecoded slice source.1)
    (hdecode : R.represented slice source.1 = alpha.1) :
    ∃ finish : simulator.State, simulator.FiniteProduces source finish ∧
      R.FullyDecoded slice finish.1 ∧ R.represented slice finish.1 = beta.1 := by
  obtain ⟨y, t, hattach, rfl⟩ :=
    (target.oneStep_iff_exists_canAttach alpha beta).mp hstep
  obtain ⟨finish, hproduces, hfinishQ, hfinishDecode⟩ :=
    hbuild alpha halpha y t hattach source hsource hquiescent hdecode
      (fun cell hcell => vacant_block_of_canAttach hattach hquiescent hdecode cell hcell)
  refine ⟨finish, hproduces, hfinishQ, ?_⟩
  rw [hfinishDecode, target.attachState_val alpha y t hattach]

end Simulation
end Tile

namespace Tile.Simulation
#check BuildOneBlock
#check vacant_block_of_canAttach
#check oneStep_progress_of_buildOneBlock

#print axioms BuildOneBlock
#print axioms vacant_block_of_canAttach
#print axioms oneStep_progress_of_buildOneBlock
end Tile.Simulation
