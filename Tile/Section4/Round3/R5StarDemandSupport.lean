/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5Witness

@[expose] public section


/-! # M4 §1 reduction and the fixed envelope E_y

`docs/r5-m4-proof.md` §0.1 (lines 31–37) and §1 (line 72).

* `demand_support`: a raw target demand `(y,t)` at temperature one has `y`
  undecoded and a face neighbour `x = y + e` already decoded to some `u` with a
  positive bond between `t` and `u` (LEAN-MAP M4.11).
* `cells_subset_demandCells_self`, `cells_subset_demandCells_neighbor`: the full
  3D native cubes `B(y)` and `B(y ± e_i)` lie in the fixed envelope
  `E_y = R5Witness.demandCells` (M4.03).
* `card_demandCells_le`: `|E_y| ≤ 5 c³` (M4.04).

All statements are generic in the representation and the target system; the
envelope depends only on the scale, the slice and `y`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDemandSupport
open Tile.ATAM Tile.Geometry Tile.Blocks

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+}

/-- **Demand reduction** (M4 §1, line 72). At temperature one a raw demand at
`y` has `y` undecoded and a face neighbour decoded to `u` with a positive bond
between the demanded `t` and `u` on that face. -/
theorem demand_support
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL) (hone : T.temperature = 1)
    {X : RawAssembly 3 (GluePort SL)} {y : Position 2} {t : TileType 2 (GluePort TL)}
    (h : R5Witness.RawDemand R slice T X y t) :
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
    Blocks.cells scale (slice.embed y) ⊆ R5Witness.demandCells scale slice y := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨y,mem_attachmentRegion_self y,hp⟩

/-- `B(y + e) ⊆ E_y` for every face `e` of the target lattice. -/
theorem cells_subset_demandCells_neighbor (slice : Blocks.SliceEmbedding 2 3) (y : Position 2)
    (e : Direction 2) :
    Blocks.cells scale (slice.embed (Position.translate e.step y)) ⊆
      R5Witness.demandCells scale slice y := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨_,mem_attachmentRegion_neighbor y e,hp⟩

/-- Membership in `B(y)` by block index. -/
theorem mem_demandCells_of_blockIndex (slice : Blocks.SliceEmbedding 2 3) (y : Position 2)
    {p : Position 3} (hp : Blocks.blockIndex scale p = slice.embed y) :
    p ∈ R5Witness.demandCells scale slice y :=
  cells_subset_demandCells_self slice y ((Blocks.mem_cells_iff scale _ p).mpr hp)

/-- Membership in `B(y + e)` by block index. -/
theorem mem_demandCells_of_blockIndex_neighbor (slice : Blocks.SliceEmbedding 2 3)
    (y : Position 2) (e : Direction 2) {p : Position 3}
    (hp : Blocks.blockIndex scale p = slice.embed (Position.translate e.step y)) :
    p ∈ R5Witness.demandCells scale slice y :=
  cells_subset_demandCells_neighbor slice y e ((Blocks.mem_cells_iff scale _ p).mpr hp)

/-- The target attachment region has at most five sites. -/
theorem card_attachmentRegion_le (y : Position 2) : (attachmentRegion y).card ≤ 5 := by
  classical
  unfold attachmentRegion
  have himg : (Finset.univ.image fun direction : Direction 2 =>
      Position.translate direction.step y).card ≤ 4 := by
    have hcard : Fintype.card (Direction 2) = 4 := by decide
    calc _ ≤ (Finset.univ : Finset (Direction 2)).card := Finset.card_image_le
      _ = 4 := by rw [Finset.card_univ, hcard]
  calc _ ≤ _ + 1 := Finset.card_insert_le _ _
    _ ≤ 5 := by omega

/-- `|E_y| ≤ 5 c³` (M4 §0.1, line 37). -/
theorem card_demandCells_le (slice : Blocks.SliceEmbedding 2 3) (y : Position 2) :
    (R5Witness.demandCells scale slice y).card ≤ 5 * (scale : ℕ) ^ 3 := by
  classical
  unfold R5Witness.demandCells
  calc _ ≤ ∑ z ∈ attachmentRegion y, (Blocks.cells scale (slice.embed z)).card :=
        Finset.card_biUnion_le
    _ = (attachmentRegion y).card * (scale : ℕ) ^ 3 := by
        simp only [Blocks.card_cells, Finset.sum_const, smul_eq_mul]
    _ ≤ 5 * (scale : ℕ) ^ 3 := Nat.mul_le_mul_right _ (card_attachmentRegion_le y)

#print axioms demand_support
#print axioms cells_subset_demandCells_self
#print axioms cells_subset_demandCells_neighbor
#print axioms mem_demandCells_of_blockIndex
#print axioms mem_demandCells_of_blockIndex_neighbor
#print axioms card_attachmentRegion_le
#print axioms card_demandCells_le

end Tile.Section4.Round3.R5StarDemandSupport
