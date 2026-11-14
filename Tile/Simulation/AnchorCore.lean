/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.AnchorDecoded

@[expose] public section


/-!
# The core below a realization, for the corrected normal form

Root 1670 built the core by erasing every cell of every undecoded macroblock.
Under the corrected normal form that is both too much and unnecessary: too much,
because an undecoded block legitimately holds the input superside its parent
built for it, and erasing that would delete structure the parent placed;
unnecessary, because `AnchorDecoded` only asks that a block with an occupied
anchor decode.

So the core erases exactly the anchor cells of undecoded blocks, and nothing
else.  Four facts follow by configuration algebra:

* it is a subconfiguration;
* a decoded block keeps every cell, because the anchor of one block never lies
  in another;
* an undecoded block keeps every cell but its anchor, and therefore still
  decodes to nothing -- for which the decoder must be anchored, which is exactly
  the hypothesis `decode_of_vacant_anchor`, discharged by
  `Blocks.AnchoredDecoder` and by the paper's own centre decoder;
* a normal-form state below the realization stays below the core, because its
  own occupied anchors sit in blocks that decode.

What is left is the same two production facts as before, now about a much
smaller erasure.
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

/-- The cell is the anchor of a macroblock that does not decode. -/
def UndecodedAnchor
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (anchor : Offset simulatorDim scale)
    (cfg : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (cell : Geometry.Position simulatorDim) : Prop :=
  ∃ y : Geometry.Position targetDim,
    cellOf scale (slice.embed y) anchor = cell ∧ R.represented slice cfg y = none

/-- Erase the anchors of the undecoded macroblocks, and nothing else. -/
noncomputable def anchorRestrict
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (anchor : Offset simulatorDim scale)
    (cfg : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Configuration (Geometry.Position simulatorDim) simulatorTile := fun cell =>
  if UndecodedAnchor R slice anchor cfg cell then none else cfg cell

theorem anchorRestrict_isSubconfiguration :
    Configuration.IsSubconfiguration (anchorRestrict R slice anchor cfg) cfg := by
  intro cell a h
  by_cases hu : UndecodedAnchor R slice anchor cfg cell
  · rw [anchorRestrict, if_pos hu] at h; exact absurd h (by simp)
  · rwa [anchorRestrict, if_neg hu] at h

/-- A decoded block keeps every cell: the anchor of one block never lies in
another. -/
theorem extract_anchorRestrict_of_represented {y : Geometry.Position targetDim}
    (hy : R.represented slice cfg y ≠ none) :
    extract scale (anchorRestrict R slice anchor cfg) (slice.embed y) =
      extract scale cfg (slice.embed y) := by
  funext r
  refine if_neg ?_
  rintro ⟨y', hy', hnone⟩
  have hblock : slice.embed y' = slice.embed y := by
    have := congrArg (blockIndex scale) hy'
    rwa [blockIndex_cellOf, blockIndex_cellOf] at this
  rw [slice.embed_injective hblock] at hnone
  exact hy hnone

/-- An undecoded block keeps everything but its anchor. -/
theorem extract_anchorRestrict_anchor_of_not_represented
    {y : Geometry.Position targetDim} (hy : R.represented slice cfg y = none) :
    extract scale (anchorRestrict R slice anchor cfg) (slice.embed y) anchor
      = none :=
  if_pos ⟨y, rfl, hy⟩

/-- **The core decodes to the same target assembly**, for any decoder that
returns nothing when its anchor is vacant. -/
theorem represented_anchorRestrict
    (hvacant : ∀ content : Content simulatorDim scale simulatorTile,
      content anchor = none → R.decode content = none) :
    R.represented slice (anchorRestrict R slice anchor cfg) =
      R.represented slice cfg := by
  funext y
  by_cases hy : R.represented slice cfg y = none
  · rw [represented_apply, hy]
    exact hvacant _ (extract_anchorRestrict_anchor_of_not_represented hy)
  · rw [represented_apply, extract_anchorRestrict_of_represented hy,
      ← represented_apply]

/-- **The core is a legal normal form.** -/
theorem anchorDecoded_anchorRestrict
    (hvacant : ∀ content : Content simulatorDim scale simulatorTile,
      content anchor = none → R.decode content = none) :
    R.AnchorDecoded slice anchor (anchorRestrict R slice anchor cfg) := by
  intro y hoccupied
  rw [represented_anchorRestrict hvacant]
  by_contra hnone
  exact hoccupied (if_pos ⟨y, rfl, hnone⟩)

/-- A normal form below the realization stays below the core. -/
theorem isSubconfiguration_anchorRestrict
    {small : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsmall : R.AnchorDecoded slice anchor small)
    (hsub : Configuration.IsSubconfiguration small cfg) :
    Configuration.IsSubconfiguration small (anchorRestrict R slice anchor cfg) := by
  intro cell a h
  refine (if_neg ?_).trans (hsub cell a h)
  rintro ⟨y, hy, hnone⟩
  have hsmallOccupied : small (cellOf scale (slice.embed y) anchor) ≠ none := by
    rw [hy, h]; exact Option.some_ne_none a
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (hsmall y hsmallOccupied)
  rw [R.represented_mono slice hsub y t ht] at hnone
  exact Option.some_ne_none t hnone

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

/-- **The two production facts**, at the anchor erasure. -/
def AnchorErasureIsAProduction
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (anchor : Blocks.Offset simulatorDim scale)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (source realization : S.State), S.Producible source →
    R.AnchorDecoded slice anchor source.1 → S.Produces source realization →
      ∃ core : S.State,
        core.1 = Blocks.Representation.anchorRestrict R slice anchor realization.1 ∧
          S.Produces source core ∧ S.Produces core realization

/-- **`core_projection` for the corrected normal form.** -/
theorem anchor_core_projection
    (hvacant : ∀ content : Blocks.Content simulatorDim scale
      (TileType simulatorDim (GluePort SimulatorLabel)),
      content anchor = none → R.decode content = none)
    (herasure : AnchorErasureIsAProduction R slice anchor S)
    {source realization : S.State} (hsource : S.Producible source)
    (hquiescent : R.AnchorDecoded slice anchor source.1)
    (hproduces : S.Produces source realization) :
    ∃ core : S.State, R.AnchorDecoded slice anchor core.1 ∧
      S.Produces source core ∧ S.Produces core realization ∧
        R.represented slice core.1 = R.represented slice realization.1 := by
  obtain ⟨core, hcore, hsc, hcr⟩ :=
    herasure source realization hsource hquiescent hproduces
  refine ⟨core, ?_, hsc, hcr, ?_⟩
  · rw [hcore]; exact Blocks.Representation.anchorDecoded_anchorRestrict hvacant
  · rw [hcore]; exact Blocks.Representation.represented_anchorRestrict hvacant

end Simulation
end Tile

namespace Tile
#check Blocks.Representation.anchorRestrict
#check Blocks.Representation.represented_anchorRestrict
#check Simulation.AnchorErasureIsAProduction
#check Simulation.anchor_core_projection

#print axioms Blocks.Representation.anchorRestrict_isSubconfiguration
#print axioms Blocks.Representation.represented_anchorRestrict
#print axioms Blocks.Representation.anchorDecoded_anchorRestrict
#print axioms Blocks.Representation.isSubconfiguration_anchorRestrict
#print axioms Simulation.anchor_core_projection
end Tile
