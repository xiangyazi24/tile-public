/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.AnchorCore
public import Tile.ATAM.OmegaKeptSupportProjection

@[expose] public section


/-!
# The erasure obligation is a causal restriction

`AnchorErasureIsAProduction` reads as a scheduling statement: every production
out of an anchor-decoded state factors through the state obtained by deleting
the anchors of the blocks that are claimed but do not yet decode.  Stated that
way it invites a bespoke rescheduling argument.

It does not need one.  `Tile/ATAM/CausalProjection.lean` and its kept-support
and omega companions already prove the general theorem: a production restricted
to a set of cells whose occurrences each retain one supporting parent inside
that set is itself a production, and the original production replays from it.
`ATAM.System.OmegaCausalProjection.Produces.exists_restrictionCore` is that
theorem for finite-or-omega productions at once, and its conclusion --
`source` produces `core`, `core` sits below `realization`, `core` has exactly
the retained support, and `core` produces `realization` -- is this obligation's
conclusion with the support equation in place of the erasure equation.

So the whole content of the erasure field is the hypothesis
`PlacementRun.KeptSupportClosed`, and that hypothesis is **existential**: every
tile that survives must keep *some* positive-bond parent that also survives.  A
tile bonded to a deleted anchor is not a problem as long as it has another
parent.  That is a far weaker demand than "nothing bonds to the claimed centre",
and it is what a concrete construction actually has to check.

This file performs the reduction and nothing else.  It supplies no physics: the
kept-support hypothesis is a parameter, named `AnchorSupportSurvives`, and
discharging it for the paper's construction is the remaining work.
-/

set_option autoImplicit false

namespace Tile
namespace Simulation

open ATAM
open Blocks
open Blocks.Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {anchor : Blocks.Offset simulatorDim scale}
  {S : System simulatorDim SimulatorLabel}

/-! ## 1. The retained cells -/

/-- The cells the erasure keeps: everything the realization occupies, except the
anchors of its blocks that do not decode. -/
def keptCells (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (cfg : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))) :
    Set (Geometry.Position simulatorDim) :=
  {cell | cfg cell ≠ none ∧ ¬ UndecodedAnchor R slice anchor cfg cell}

omit [DecidableEq SimulatorLabel] in
theorem support_anchorRestrict
    (cfg : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))) :
    (anchorRestrict R slice anchor cfg).support = keptCells R slice anchor cfg := by
  ext cell
  by_cases hu : UndecodedAnchor R slice anchor cfg cell
  · simp [Configuration.mem_support, anchorRestrict, keptCells, hu]
  · simp [Configuration.mem_support, anchorRestrict, keptCells, hu]

omit [DecidableEq SimulatorLabel] in
theorem keptCells_subset_support
    (cfg : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))) :
    keptCells R slice anchor cfg ⊆ cfg.support := fun _ h => h.1

omit [DecidableEq SimulatorLabel] in
/-- A configuration below the realization whose support is exactly the retained
set **is** the erasure.  This is what turns the general theorem's support
equation into this obligation's erasure equation. -/
theorem eq_anchorRestrict_of_support
    {core cfg : Configuration (Geometry.Position simulatorDim)
      (TileType simulatorDim (GluePort SimulatorLabel))}
    (hsub : Configuration.IsSubconfiguration core cfg)
    (hsupport : core.support = keptCells R slice anchor cfg) :
    core = anchorRestrict R slice anchor cfg := by
  funext cell
  by_cases hcore : core cell = none
  · rw [hcore]
    have hnot : cell ∉ keptCells R slice anchor cfg := by
      rw [← hsupport]
      simpa [Configuration.mem_support] using hcore
    by_cases hu : UndecodedAnchor R slice anchor cfg cell
    · rw [anchorRestrict, if_pos hu]
    · rw [anchorRestrict, if_neg hu]
      by_contra hne
      exact hnot ⟨hne ∘ Eq.symm, hu⟩
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hcore
    have hmem : cell ∈ keptCells R slice anchor cfg := by
      rw [← hsupport]
      simpa [Configuration.mem_support] using hcore
    rw [ht, anchorRestrict, if_neg hmem.2, hsub cell t ht]

/-! ## 2. Productions only add tiles -/

theorem isSubconfiguration_of_produces {before after : S.State}
    (h : S.Produces before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  rcases h with hfin | ⟨run, hres⟩
  · obtain ⟨placements, prun⟩ := System.PlacementRun.exists_of_finiteProduces S hfin
    exact prun.isSubconfiguration S
  · subst hres
    exact (System.OmegaSequence.initial_le_state S run 0).trans
      (System.OmegaSequence.stage_le_limitRaw S run 0)

/-! ## 3. The reduction -/

/-- **The physical hypothesis the erasure obligation really rests on.**  In every
history of every production out of an anchor-decoded state, each placement at a
retained cell keeps at least one supporting parent at a retained cell.  Nothing
here forbids a tile from bonding to a deleted anchor; it forbids only a tile
whose *sole* support is one. -/
structure AnchorSupportSurvives
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (S : System simulatorDim SimulatorLabel) : Prop where
  /-- Along a finite history. -/
  finite : ∀ (source realization : S.State), S.Producible source →
    R.AnchorDecoded slice anchor source.1 →
    ∀ {placements : List S.Placement}
      (run : S.PlacementRun source placements realization),
      run.KeptSupportClosed S (keptCells R slice anchor realization.1)
  /-- Along an omega history. -/
  omega : ∀ (source realization : S.State), S.Producible source →
    R.AnchorDecoded slice anchor source.1 →
    ∀ (run : S.OmegaSequence source)
      (trace : System.OmegaCausalProjection.OmegaPlacementTrace S run),
      run.limitState S = realization →
      trace.KeptSupportClosed (keptCells R slice anchor realization.1)

/-- **The erasure obligation, from the general causal restriction theorem.** -/
theorem anchorErasureIsAProduction_of_supportSurvives
    (htemperature : S.TemperatureOne)
    (hsurvives : AnchorSupportSurvives R slice anchor S) :
    AnchorErasureIsAProduction R slice anchor S := by
  intro source realization hsource hquiescent hproduces
  have hsub : Configuration.IsSubconfiguration source.1 realization.1 :=
    isSubconfiguration_of_produces hproduces
  have hsourceK : source.1.support ⊆ keptCells R slice anchor realization.1 := by
    rw [← support_anchorRestrict (R := R) (slice := slice) (anchor := anchor)]
    intro cell hcell
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hcell
    have := isSubconfiguration_anchorRestrict (R := R) (slice := slice)
      (anchor := anchor) hquiescent hsub cell t ht
    simp [Configuration.mem_support, this]
  obtain ⟨core, hsc, hbelow, hsupport, hcr⟩ :=
    System.OmegaCausalProjection.Produces.exists_restrictionCore S htemperature
      hproduces (keptCells R slice anchor realization.1) hsourceK
      (keptCells_subset_support (R := R) (slice := slice) (anchor := anchor) _)
      (fun {_} run => hsurvives.finite source realization hsource hquiescent run)
      (fun run trace hlimit =>
        hsurvives.omega source realization hsource hquiescent run trace hlimit)
  exact ⟨core, eq_anchorRestrict_of_support hbelow hsupport, hsc, hcr⟩

end Simulation
end Tile

namespace Tile.Simulation
#print axioms keptCells
#print axioms support_anchorRestrict
#print axioms eq_anchorRestrict_of_support
#print axioms isSubconfiguration_of_produces
#print axioms AnchorSupportSurvives
#print axioms anchorErasureIsAProduction_of_supportSurvives
end Tile.Simulation
