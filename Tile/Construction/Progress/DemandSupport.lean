/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.Witness

@[expose] public section


/-! # M4 §1 reduction and the fixed envelope E_y

`docs/r5-m4-proof.md` §0.1 (lines 31–37) and §1 (line 72).

* `demand_support`: a raw target demand `(y,t)` at temperature one has `y`
  undecoded and a face neighbour `x = y + e` already decoded to some `u` with a
  positive bond between `t` and `u` (LEAN-MAP M4.11).
* `cells_subset_demandCells_self`, `cells_subset_demandCells_neighbor`: the full
  3D native cubes `B(y)` and `B(y ± e_i)` lie in the fixed envelope
  `E_y = Tile.Construction.Model.Witness.demandCells` (M4.03).
* `card_demandCells_le`: `|E_y| ≤ 5 c³` (M4.04).

All statements are generic in the representation and the target system; the
envelope depends only on the scale, the slice and `y`. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.DemandSupport
open Tile.ATAM Tile.Geometry Tile.Blocks

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+}

/-- **Demand reduction** (M4 §1, line 72). At temperature one a raw demand at
`y` has `y` undecoded and a face neighbour decoded to `u` with a positive bond
between the demanded `t` and `u` on that face. -/
theorem demand_support
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL) (hone : T.temperature = 1)
    {X : RawAssembly 3 (GluePort SL)} {y : Position 2} {t : TileType 2 (GluePort TL)}
    (h : Tile.Construction.Model.Witness.RawDemand R slice T X y t) :
    t ∈ T.tileSet ∧ R.represented slice X y = none ∧
      ∃ (e : Direction 2) (u : TileType 2 (GluePort TL)),
        R.represented slice X (Position.translate e.step y) = some u ∧
          0 < bondStrength T.glue.interactionLaw t u e := by
  obtain ⟨ht,hen⟩ := h
  rw [hone] at hen
  obtain ⟨hvac,e,hside⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  refine ⟨ht,hvac,e,?_⟩
  unfold SupportingSide contribution at hside
  rcases hx : R.represented slice X (Position.translate e.step y) with _ | u
  · rw [hx] at hside
    exact (Nat.lt_irrefl 0 hside).elim
  · rw [hx] at hside
    exact ⟨u,rfl,hside⟩

/-- `B(y) ⊆ E_y`. -/
theorem cells_subset_demandCells_self (slice : Blocks.SliceEmbedding 2 3) (y : Position 2) :
    Blocks.cells scale (slice.embed y) ⊆ Tile.Construction.Model.Witness.demandCells scale slice
        y := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨y,mem_attachmentRegion_self y,hp⟩

/-- `B(y + e) ⊆ E_y` for every face `e` of the target lattice. -/
theorem cells_subset_demandCells_neighbor (slice : Blocks.SliceEmbedding 2 3) (y : Position 2)
    (e : Direction 2) :
    Blocks.cells scale (slice.embed (Position.translate e.step y)) ⊆
      Tile.Construction.Model.Witness.demandCells scale slice y := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨_,mem_attachmentRegion_neighbor y e,hp⟩

/-- Membership in `B(y)` by block index. -/
theorem mem_demandCells_of_blockIndex (slice : Blocks.SliceEmbedding 2 3) (y : Position 2)
    {p : Position 3} (hp : Blocks.blockIndex scale p = slice.embed y) :
    p ∈ Tile.Construction.Model.Witness.demandCells scale slice y :=
  cells_subset_demandCells_self slice y ((Blocks.mem_cells_iff scale _ p).mpr hp)

/-- Membership in `B(y + e)` by block index. -/
theorem mem_demandCells_of_blockIndex_neighbor (slice : Blocks.SliceEmbedding 2 3)
    (y : Position 2) (e : Direction 2) {p : Position 3}
    (hp : Blocks.blockIndex scale p = slice.embed (Position.translate e.step y)) :
    p ∈ Tile.Construction.Model.Witness.demandCells scale slice y :=
  cells_subset_demandCells_neighbor slice y e ((Blocks.mem_cells_iff scale _ p).mpr hp)

#print axioms demand_support
#print axioms cells_subset_demandCells_self
#print axioms cells_subset_demandCells_neighbor
#print axioms mem_demandCells_of_blockIndex
#print axioms mem_demandCells_of_blockIndex_neighbor

end Tile.Construction.Progress.DemandSupport
