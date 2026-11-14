/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.FreshBlockBond
public import Tile.Simulation.AnchorDecoded

@[expose] public section


/-!
# One provenance discipline for both halves of the obligation

Two of the campaign's obligations are about where a tile's support comes from.

* `FreshBlockBondedToDecoded` -- the *launch* obligation -- constrains the first
  attachment into a macroblock that is **completely empty**: its bonded parent
  must sit in a macroblock on the target slice that already decodes.
* `AnchorCoreExists` -- the *erasure* obligation -- needs, for every retained
  cell, a parent that is also retained, so that the realization restricted to
  the retained cells is itself a production.

They look unrelated and they are not.  `SafeSupportDiscipline` is the single
statement that carries both: for every legal attachment out of a checkpoint,
**one** positive support parent can be chosen whose provenance is safe --

* it sits in the same macroblock, or
* it was already there in the checkpoint, or
* its macroblock is on the slice and already decodes,

and, if the destination macroblock was empty, the third alternative holds
outright.  That last clause is the launch obligation; the first three are what
an erasure argument walks back along.

The quantifier matters.  It is "**some** positive parent is safe", not "every
positive neighbour is safe".  At temperature one one parent is all an attachment
needs, and the causal-restriction machinery
(`ATAM.System.PlacementRun.KeptSupportClosed`) asks for exactly one retained
parent per retained placement.  A universal version would be refuted by harmless
incidental contact at a macroblock interface.

This file defines the discipline and proves the half that is immediate: the
discipline implies the launch obligation.  The erasure half is
`Tile/Simulation/RetainedCore.lean`, which retains the checkpoint together with
every occupied cell of a finally decoding macroblock -- no closure along chosen
parents is needed, because a retained placement's block decodes and each of the
three provenances lands back in the set.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- A macroblock that is the canonical block of a target cell which decodes. -/
def DecodedOnSlice
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (cfg : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel)))
    (b : Geometry.Position simulatorDim) : Prop :=
  ∃ y : Geometry.Position targetDim,
    slice.embed y = b ∧ (R.represented slice cfg y).isSome

/-- **A decoded block stays decoded.**  Extending the configuration cannot undo
a reading, by `Blocks.Representation.represented_mono`.  So a parent whose block
decoded when it was chosen still has a decoding block in every later state --
which is what lets an erasure argument, working against the final realization,
use a fact that was established at an earlier moment. -/
theorem DecodedOnSlice.mono
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {small large : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))}
    (hsub : Configuration.IsSubconfiguration small large)
    {b : Geometry.Position simulatorDim}
    (h : DecodedOnSlice R slice small b) : DecodedOnSlice R slice large b := by
  obtain ⟨y, hy, hsome⟩ := h
  obtain ⟨target, htarget⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨y, hy, by rw [R.represented_mono slice hsub y target htarget]; rfl⟩

/-- **Every attachment out of a checkpoint has one safe positive parent.** -/
def SafeSupportDiscipline
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (s before : S.State), R.AnchorDecoded slice anchor s.1 → S.Producible s →
    S.Produces s before →
    ∀ (p : Geometry.Position simulatorDim)
      (t : TileType simulatorDim (GluePort SimulatorLabel)),
      S.CanAttach before p t →
      ∃ (e : Geometry.Direction simulatorDim)
        (u : TileType simulatorDim (GluePort SimulatorLabel)),
        0 < contribution S.glue.interactionLaw before.1 p t e ∧
          before.1 (Geometry.Position.translate e.step p) = some u ∧
          (Blocks.blockIndex scale (Geometry.Position.translate e.step p)
                = Blocks.blockIndex scale p ∨
              Geometry.Position.translate e.step p ∈ s.1.support ∨
              DecodedOnSlice R slice before.1
                (Blocks.blockIndex scale
                  (Geometry.Position.translate e.step p))) ∧
            (¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale p) →
              DecodedOnSlice R slice before.1
                (Blocks.blockIndex scale
                  (Geometry.Position.translate e.step p)))

/-! ## The seed instance is the whole hypothesis

The discipline quantifies over every checkpoint, which looks like a family of
obligations.  It is one.  Instantiated at the seed it already covers every
producible state -- a state produced from any checkpoint is produced from the
seed -- and the witness it returns transports back to an arbitrary checkpoint,
because the seed sits below every producible state, so a cell of the seed is a
cell of that checkpoint.  Neither direction touches the anchor condition.

So the construction proves one statement, at the seed, and gets the quantified
form for free.

That statement is a *provenance* claim about every attachment out of a producible
state, and this repository already has an engine for exactly that shape:
`ATAM.PrivateOrigin` carries an invariant along every production from a one-step
classifier hypothesis plus a scan of the seed, and `ATAM.ClassifierFromBonds`
derives the classifier from finite bond facts, one coordinate identity per gadget
instance, and two shape facts about the causal order.  A concrete platform should
route this obligation through that engine rather than re-deriving an induction on
histories. -/

/-- **The discipline at the seed alone.** -/
def SeedSupportDiscipline
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ before : S.State, S.Producible before →
    ∀ (p : Geometry.Position simulatorDim)
      (t : TileType simulatorDim (GluePort SimulatorLabel)),
      S.CanAttach before p t →
      ∃ (e : Geometry.Direction simulatorDim)
        (u : TileType simulatorDim (GluePort SimulatorLabel)),
        0 < contribution S.glue.interactionLaw before.1 p t e ∧
          before.1 (Geometry.Position.translate e.step p) = some u ∧
          (Blocks.blockIndex scale (Geometry.Position.translate e.step p)
                = Blocks.blockIndex scale p ∨
              Geometry.Position.translate e.step p ∈ S.seedState.1.support ∨
              DecodedOnSlice R slice before.1
                (Blocks.blockIndex scale
                  (Geometry.Position.translate e.step p))) ∧
            (¬ Blocks.OccupiedBlock scale before.1 (Blocks.blockIndex scale p) →
              DecodedOnSlice R slice before.1
                (Blocks.blockIndex scale
                  (Geometry.Position.translate e.step p)))

/-- **One statement at the seed gives the quantified discipline.** -/
theorem safeSupportDiscipline_of_seed
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {anchor : Blocks.Offset simulatorDim scale}
    {S : System simulatorDim SimulatorLabel}
    (H : SeedSupportDiscipline R slice S) :
    SafeSupportDiscipline R slice anchor S := by
  intro s before _ hs hbefore p t hattach
  obtain ⟨e, u, hcontrib, hq, hprov, hempty⟩ :=
    H before (System.Produces.trans S hs hbefore) p t hattach
  refine ⟨e, u, hcontrib, hq, ?_, hempty⟩
  rcases hprov with hsame | hseed | hdec
  · exact Or.inl hsame
  · exact Or.inr (Or.inl
      ((System.Produces.isSubconfiguration S hs).support_mono hseed))
  · exact Or.inr (Or.inr hdec)

/-- **The discipline subsumes the launch obligation.**

Instantiated at the seed, which the compiled platform proves is a checkpoint,
the last clause of the discipline *is* `FreshBlockBondedToDecoded`: a first
attachment into an empty macroblock has a positively bonded parent whose block
is on the slice and decodes. -/
theorem freshBlockBondedToDecoded_of_safeSupport
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {anchor : Blocks.Offset simulatorDim scale}
    {S : System simulatorDim SimulatorLabel}
    (H : SafeSupportDiscipline R slice anchor S)
    (hseed : R.AnchorDecoded slice anchor S.seedState.1) :
    FreshBlockBondedToDecoded R slice S := by
  intro before cell tile hprod hattach hfresh
  obtain ⟨e, u, hcontrib, hocc, -, hempty⟩ :=
    H S.seedState before hseed (System.seed_producible _) hprod cell tile hattach
  obtain ⟨y, hy, hsome⟩ := hempty hfresh
  obtain ⟨target, htarget⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨e, u, hcontrib, hocc, y, hy, target, ?_⟩
  rw [← R.represented_apply slice before.1 y]
  exact htarget

end Simulation
end Tile

namespace Tile.Simulation
#check @DecodedOnSlice
#check @DecodedOnSlice.mono
#check @SafeSupportDiscipline
#check @SeedSupportDiscipline
#check @safeSupportDiscipline_of_seed
#check @freshBlockBondedToDecoded_of_safeSupport

#print axioms freshBlockBondedToDecoded_of_safeSupport
end Tile.Simulation
