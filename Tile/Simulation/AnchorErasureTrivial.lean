/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.AnchorMacrostep

/-!
# When the erasure is nothing

`Simulation.AnchorErasureIsAProduction` asks that the anchors of a
realization's undecoded macroblocks can be deleted and put back.  It is one of
the certificate's residual obligations, and it is worth knowing exactly when it
has content.

It has none when the realization is already a normal form.  `anchorRestrict`
deletes the anchor of a block that does not decode; in an `AnchorDecoded` state
such a block has a vacant anchor already, so the deletion removes nothing and
the erasure is the identity.

Two consequences.  A construction all of whose producible states keep every
claimed centre decoded owes nothing here at all.  And, read the other way, the
obligation is exactly a statement about states that have claimed a centre and
not yet finished selecting -- which is the interval Section 4.2.3 and 4.2.5
create and which the normal form exists to exclude from the representatives.
-/

set_option autoImplicit false

namespace Tile
namespace Blocks
namespace Representation

open Classical

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
  {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {anchor : Offset simulatorDim scale}
  {cfg : Configuration (Geometry.Position simulatorDim) simulatorTile}

/-- **A normal form erases to itself.** -/
theorem anchorRestrict_eq_self (h : R.AnchorDecoded slice anchor cfg) :
    anchorRestrict R slice anchor cfg = cfg := by
  funext cell
  by_cases hu : UndecodedAnchor R slice anchor cfg cell
  · rw [anchorRestrict, if_pos hu]
    obtain ⟨y, hy, hnone⟩ := hu
    rw [← hy]
    exact (h.vacant_anchor_of_not_represented hnone).symm
  · exact if_neg hu

end Representation
end Blocks

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {anchor : Blocks.Offset simulatorDim scale}
  {S : System simulatorDim SimulatorLabel}

/-- **A construction that never leaves a claimed centre undecoded owes nothing
for the erasure.** -/
theorem anchorErasureIsAProduction_of_always_normal
    (hall : ∀ source : S.State, S.Producible source →
      R.AnchorDecoded slice anchor source.1) :
    AnchorErasureIsAProduction R slice anchor S := by
  intro source realization hsource _ hproduces
  refine ⟨realization, ?_, hproduces, ?_⟩
  · exact (Blocks.Representation.anchorRestrict_eq_self
      (hall realization (hsource.trans S hproduces))).symm
  · exact ATAM.System.FiniteProduces.toProduces S (S.dynamics.produces_refl realization)

end Simulation
end Tile

namespace Tile
#check Blocks.Representation.anchorRestrict_eq_self
#check Simulation.anchorErasureIsAProduction_of_always_normal

#print axioms Blocks.Representation.anchorRestrict_eq_self
#print axioms Simulation.anchorErasureIsAProduction_of_always_normal
end Tile
