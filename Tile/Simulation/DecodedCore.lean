/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.FullyDecodedFrontier

@[expose] public section


/-!
# The core below a realization

With the normal form fixed as `Blocks.Representation.FullyDecoded`, the field
`core_projection` asks for a fully decoded state below an arbitrary realization
with the same decoded image.  There is only one candidate, and this file builds
it and proves everything about it that is not physics.

`decodedRestrict` erases every cell whose macroblock does not decode.  Three
facts follow by pure configuration algebra:

* it is a subconfiguration of the realization;
* it has the *same decoded image* -- decoded blocks keep all their cells, and an
  undecoded block becomes empty, which decodes to nothing exactly when the empty
  content does;
* it is fully decoded, so it is a legal normal form.

A fourth fact places it correctly in the interval: a fully decoded source below
the realization is below the erasure too, because its own blocks decode and
decoding is monotone.

What is left is exactly two production facts -- the erasure is reachable from
the source, and the realization is reachable from the erasure -- and those are
physics: they say that the growth of the decoded supertiles can be run without
the undecoded ones, and that the undecoded ones can then be run.
`ErasureIsAProduction` names them, and `core_projection_of_erasure` shows that
naming them is all that is left of the field.

The empty-content side condition is not an extra assumption in practice.  In a
fully decoded state an undecoded target cell has an entirely empty macroblock
(root 1667), so any fully decoded state with an undecoded cell already proves
that the empty content decodes to nothing; `decode_empty_of_fullyDecoded` is
that derivation.
-/

set_option autoImplicit false

namespace Tile
namespace Blocks
namespace Representation

open Classical

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-! ## 1. Which macroblocks decode -/

/-- The macroblock `p` lies on the slice and decodes. -/
def DecodedBlock
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (cfg : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) : Prop :=
  ∃ y : Geometry.Position targetDim, slice.embed y = p ∧
    R.represented slice cfg y ≠ none

variable {R : Representation simulatorDim targetDim scale simulatorTile targetTile}
  {slice : SliceEmbedding targetDim simulatorDim}
  {cfg : Configuration (Geometry.Position simulatorDim) simulatorTile}

theorem decodedBlock_embed_iff {y : Geometry.Position targetDim} :
    DecodedBlock R slice cfg (slice.embed y) ↔ R.represented slice cfg y ≠ none := by
  constructor
  · rintro ⟨y', hy', hne⟩
    rwa [slice.embed_injective hy'] at hne
  · exact fun h => ⟨y, rfl, h⟩

/-! ## 2. The erasure -/

/-- Keep exactly the cells whose macroblock decodes. -/
noncomputable def decodedRestrict
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (cfg : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Configuration (Geometry.Position simulatorDim) simulatorTile := fun cell =>
  if DecodedBlock R slice cfg (blockIndex scale cell) then cfg cell else none

theorem decodedRestrict_apply_of_decodedBlock
    {cell : Geometry.Position simulatorDim}
    (h : DecodedBlock R slice cfg (blockIndex scale cell)) :
    decodedRestrict R slice cfg cell = cfg cell := if_pos h

theorem decodedRestrict_apply_of_not_decodedBlock
    {cell : Geometry.Position simulatorDim}
    (h : ¬ DecodedBlock R slice cfg (blockIndex scale cell)) :
    decodedRestrict R slice cfg cell = none := if_neg h

/-- The erasure is a subconfiguration. -/
theorem decodedRestrict_isSubconfiguration :
    Configuration.IsSubconfiguration (decodedRestrict R slice cfg) cfg := by
  intro cell a h
  by_cases hb : DecodedBlock R slice cfg (blockIndex scale cell)
  · rwa [decodedRestrict_apply_of_decodedBlock hb] at h
  · rw [decodedRestrict_apply_of_not_decodedBlock hb] at h; exact absurd h (by simp)

/-! ## 3. The erasure has the same image -/

/-- A decoded block keeps every cell. -/
theorem extract_decodedRestrict_of_represented {y : Geometry.Position targetDim}
    (hy : R.represented slice cfg y ≠ none) :
    extract scale (decodedRestrict R slice cfg) (slice.embed y) =
      extract scale cfg (slice.embed y) := by
  funext r
  refine decodedRestrict_apply_of_decodedBlock ?_
  rw [blockIndex_cellOf scale (slice.embed y) r]
  exact decodedBlock_embed_iff.mpr hy

/-- An undecoded block loses every cell. -/
theorem extract_decodedRestrict_of_not_represented {y : Geometry.Position targetDim}
    (hy : R.represented slice cfg y = none) :
    extract scale (decodedRestrict R slice cfg) (slice.embed y) = fun _ => none := by
  funext r
  refine decodedRestrict_apply_of_not_decodedBlock ?_
  rw [blockIndex_cellOf scale (slice.embed y) r]
  exact fun h => (decodedBlock_embed_iff.mp h) hy

/-- **The erasure decodes to the same target assembly.** -/
theorem represented_decodedRestrict
    (hempty : R.decode (fun _ => none) = none) :
    R.represented slice (decodedRestrict R slice cfg) = R.represented slice cfg := by
  funext y
  by_cases hy : R.represented slice cfg y = none
  · rw [represented_apply, extract_decodedRestrict_of_not_represented hy, hempty, hy]
  · rw [represented_apply, extract_decodedRestrict_of_represented hy, ← represented_apply]

/-- **The erasure is a legal normal form.** -/
theorem fullyDecoded_decodedRestrict
    (hempty : R.decode (fun _ => none) = none) :
    R.FullyDecoded slice (decodedRestrict R slice cfg) := by
  intro p hp
  obtain ⟨cell, hcell, hmem⟩ := (occupiedBlock_iff_exists_physical _ p).mp hp
  have hindex : blockIndex scale cell = p := (mem_cells_iff scale p cell).mp hcell
  by_cases hb : DecodedBlock R slice cfg (blockIndex scale cell)
  · obtain ⟨y, hy, hne⟩ := hb
    refine ⟨y, hy.trans hindex, ?_⟩
    rw [Configuration.mem_support, represented_decodedRestrict hempty]
    exact hne
  · rw [Configuration.mem_support, decodedRestrict_apply_of_not_decodedBlock hb] at hmem
    exact absurd rfl hmem

/-- A fully decoded state below the realization is below the erasure. -/
theorem isSubconfiguration_decodedRestrict
    {small : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsmall : R.FullyDecoded slice small)
    (hsub : Configuration.IsSubconfiguration small cfg) :
    Configuration.IsSubconfiguration small (decodedRestrict R slice cfg) := by
  intro cell a h
  have hoccupied : OccupiedBlock scale small (blockIndex scale cell) :=
    (occupiedBlock_iff_exists_physical small (blockIndex scale cell)).mpr
      ⟨cell, (mem_cells_iff scale (blockIndex scale cell) cell).mpr rfl,
        by rw [Configuration.mem_support, h]; simp⟩
  obtain ⟨y, hy, hmem⟩ := hsmall (blockIndex scale cell) hoccupied
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp ((Configuration.mem_support _ _).mp hmem)
  refine (decodedRestrict_apply_of_decodedBlock ⟨y, hy, ?_⟩).trans (hsub cell a h)
  rw [R.represented_mono slice hsub y t ht]
  exact Option.some_ne_none t

/-- The empty content decodes to nothing, derived rather than assumed: a fully
decoded state with an undecoded target cell has an empty macroblock there. -/
theorem decode_empty_of_fullyDecoded
    (h : R.FullyDecoded slice cfg) {y : Geometry.Position targetDim}
    (hy : R.represented slice cfg y = none) :
    R.decode (fun _ => none) = none := by
  rw [← h.extract_eq_empty_of_not_represented hy, ← represented_apply]
  exact hy

end Representation
end Blocks

/-! ## 4. The field, and the two production facts left in it -/

namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}

/-- **The two production facts.**  The erasure of a realization's undecoded
blocks is reachable from a fully decoded source, and reaches the realization. -/
def ErasureIsAProduction
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (S : System simulatorDim SimulatorLabel) : Prop :=
  ∀ (source realization : S.State), S.Producible source →
    R.FullyDecoded slice source.1 → S.Produces source realization →
      ∃ core : S.State,
        core.1 = Blocks.Representation.decodedRestrict R slice realization.1 ∧
          S.Produces source core ∧ S.Produces core realization

/-- **`core_projection` for the fully decoded normal form.**  Everything but the
two production facts is discharged. -/
theorem core_projection_of_erasure
    (hempty : R.decode (fun _ => none) = none)
    (herasure : ErasureIsAProduction R slice S)
    {source realization : S.State} (hsource : S.Producible source)
    (hquiescent : R.FullyDecoded slice source.1)
    (hproduces : S.Produces source realization) :
    ∃ core : S.State, R.FullyDecoded slice core.1 ∧ S.Produces source core ∧
      S.Produces core realization ∧
        R.represented slice core.1 = R.represented slice realization.1 := by
  obtain ⟨core, hcore, hsc, hcr⟩ := herasure source realization hsource hquiescent hproduces
  refine ⟨core, ?_, hsc, hcr, ?_⟩
  · rw [hcore]; exact Blocks.Representation.fullyDecoded_decodedRestrict hempty
  · rw [hcore]; exact Blocks.Representation.represented_decodedRestrict hempty

end Simulation
end Tile

namespace Tile
#check Blocks.Representation.decodedRestrict
#check Blocks.Representation.represented_decodedRestrict
#check Blocks.Representation.fullyDecoded_decodedRestrict
#check Simulation.ErasureIsAProduction
#check Simulation.core_projection_of_erasure

#print axioms Blocks.Representation.decodedRestrict_isSubconfiguration
#print axioms Blocks.Representation.represented_decodedRestrict
#print axioms Blocks.Representation.fullyDecoded_decodedRestrict
#print axioms Blocks.Representation.isSubconfiguration_decodedRestrict
#print axioms Blocks.Representation.decode_empty_of_fullyDecoded
#print axioms Simulation.core_projection_of_erasure
end Tile
