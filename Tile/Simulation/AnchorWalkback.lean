/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.AnchorErasureReduction

@[expose] public section


/-!
# The checkpoint ancestor need not be the literal erasure

The macrostep's `core_projection` field asks only this: every production out of
a checkpoint passes through *some* checkpoint with the realization's image.  It
is existential in the checkpoint.

`AnchorErasureIsAProduction` answers it by naming one -- the realization with
the anchors of its undecoded blocks deleted, and nothing else deleted.  That is
a strong way to answer an existential question, and the strength is not free.
Deleting an anchor and keeping everything the anchor carried leaves the kept set
having to be closed under support, so any tile whose only support was the
deleted anchor makes the answer false.  Section 4.2.3, printed p. 30, and
Figure 15 describe exactly that shape: the path grows back down the winning
probe from the claimed centre to the superside the probe came from.  (Section
4.2.4 is the information layer, which is where that path later climbs; the
return itself is 4.2.3's.)

`AnchorCoreExists` is the field's own demand, with nothing added.
`AnchorWalkback` is the general producer: a choice of retained cells for each
realization, closed under support along every history, containing the source,
and restoring the checkpoint and the image.  Taking the retained cells to be
"everything except the centres of undecoded blocks" recovers the old residual;
taking them to be "everything except the centres of undecoded blocks *and
whatever those centres carried*" is the walk-back the construction actually
supports, and it is no longer expressible as `anchorRestrict`.

So this file removes a constraint the campaign had no reason to carry.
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

/-! ## 1. What the field actually asks -/

/-- **The macrostep's own demand.**  Every production out of a checkpoint passes
through a checkpoint with the realization's image. -/
def AnchorCoreExists
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (source realization : S.State), S.Producible source →
    R.AnchorDecoded slice anchor source.1 → S.Produces source realization →
      ∃ core : S.State, R.AnchorDecoded slice anchor core.1 ∧
        S.Produces source core ∧ S.Produces core realization ∧
          R.represented slice core.1 = R.represented slice realization.1

/-- The old residual answers the new one.  This is `anchor_core_projection`,
packaged so the two can be compared. -/
theorem anchorCoreExists_of_erasure
    (hvacant : ∀ content : Blocks.Content simulatorDim scale
      (TileType simulatorDim (GluePort SimulatorLabel)),
      content anchor = none → R.decode content = none)
    (herasure : AnchorErasureIsAProduction R slice anchor S) :
    AnchorCoreExists R slice anchor S := by
  intro source realization hsource hquiescent hproduces
  exact anchor_core_projection hvacant herasure hsource hquiescent hproduces

/-! ## 2. The general producer -/

/-- **A walk-back.**  For each realization a set of cells to retain, closed under
support along every history out of a checkpoint, containing the source, and such
that any subconfiguration of the realization with exactly those cells is again a
checkpoint with the realization's image.

The last field is where the construction speaks: it says that throwing away the
unretained cells neither uncommits a committed block nor commits an uncommitted
one. -/
structure AnchorWalkback
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (S : System simulatorDim SimulatorLabel) where
  /-- The cells kept, as a function of the realization. -/
  kept : S.State → Set (Geometry.Position simulatorDim)
  /-- Nothing is invented. -/
  kept_subset : ∀ realization : S.State, kept realization ⊆ realization.1.support
  /-- The starting checkpoint survives. -/
  source_subset : ∀ source realization : S.State, S.Producible source →
    R.AnchorDecoded slice anchor source.1 → S.Produces source realization →
      source.1.support ⊆ kept realization
  /-- Closed under support along a finite history. -/
  finite_closed : ∀ source realization : S.State, S.Producible source →
    R.AnchorDecoded slice anchor source.1 →
    ∀ {placements : List S.Placement}
      (run : S.PlacementRun source placements realization),
      run.KeptSupportClosed S (kept realization)
  /-- Closed under support along an omega history. -/
  omega_closed : ∀ source realization : S.State, S.Producible source →
    R.AnchorDecoded slice anchor source.1 →
    ∀ (run : S.OmegaSequence source)
      (trace : System.OmegaCausalProjection.OmegaPlacementTrace S run),
      run.limitState S = realization →
      trace.KeptSupportClosed (kept realization)
  /-- Retaining exactly those cells restores the checkpoint and the image, for
  every producible realization.  The consumer below always has this in hand:
  it is exactly what the causal restriction theorem needs to be applicable. -/
  restores : ∀ realization core : S.State,
    S.Producible realization →
    Configuration.IsSubconfiguration core.1 realization.1 →
    core.1.support = kept realization →
      R.AnchorDecoded slice anchor core.1 ∧
        R.represented slice core.1 = R.represented slice realization.1

namespace AnchorWalkback

/-- **The field, from a walk-back.** -/
theorem anchorCoreExists (htemperature : S.TemperatureOne)
    (W : AnchorWalkback R slice anchor S) :
    AnchorCoreExists R slice anchor S := by
  intro source realization hsource hquiescent hproduces
  obtain ⟨core, hsc, hbelow, hsupport, hcr⟩ :=
    System.OmegaCausalProjection.Produces.exists_restrictionCore S htemperature
      hproduces (W.kept realization)
      (W.source_subset source realization hsource hquiescent hproduces)
      (W.kept_subset realization)
      (fun {_} run => W.finite_closed source realization hsource hquiescent run)
      (fun run trace hlimit =>
        W.omega_closed source realization hsource hquiescent run trace hlimit)
  have hrealization : S.Producible realization := hsource.trans S hproduces
  obtain ⟨hdecoded, himage⟩ :=
    W.restores realization core hrealization hbelow hsupport
  exact ⟨core, hdecoded, hsc, hcr, himage⟩

end AnchorWalkback

/-! ## 3. The old residual is a walk-back -/

/-- The anchor erasure is the walk-back whose retained cells are `keptCells`.
Recorded so the two producers sit side by side and the new one is visibly a
weakening, not a replacement. -/
theorem anchorCoreExists_of_supportSurvives (htemperature : S.TemperatureOne)
    (hvacant : ∀ content : Blocks.Content simulatorDim scale
      (TileType simulatorDim (GluePort SimulatorLabel)),
      content anchor = none → R.decode content = none)
    (hsurvives : AnchorSupportSurvives R slice anchor S) :
    AnchorCoreExists R slice anchor S :=
  anchorCoreExists_of_erasure hvacant
    (anchorErasureIsAProduction_of_supportSurvives htemperature hsurvives)

end Simulation
end Tile

namespace Tile.Simulation
#check AnchorCoreExists
#check AnchorWalkback
#check AnchorWalkback.anchorCoreExists

#print axioms anchorCoreExists_of_erasure
#print axioms AnchorWalkback.anchorCoreExists
#print axioms anchorCoreExists_of_supportSurvives
end Tile.Simulation
