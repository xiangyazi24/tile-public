/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossTdnPhase

@[expose] public section


/-!
# Source phase and physical slot of generated TDN cells

This refines the all-word local shape with the actual `fullSched` phase and
physical slot. In particular a west segment cannot occur at slot zero.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossTdnPhysicalShape

open Tile.Section4.Round3
open Tile.Section4.Round3.PassDriverTdnKPass
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.R5ChainTdnBox
open Tile.Section4.Round3.R5ChainTemplatesGen
open Tile.Section4.Round3.RetentionR5Home (Lz)
open Tile.Section4.Round3.PassDriverTDNPieceGenerated (Cell Entry)

/-- Exact source-list phase and the slot constraint attached to that phase. -/
def TdnPieceAt (m k : ℕ) (c : Cell) : Prop :=
  (∃ p b, c ∈ stationCells p b) ∨
  (∃ p, c ∈ prefixCells p ∧ k = 0) ∨
  (∃ p east, c ∈ segCells p east ∧
    ((east = true ∧ k = 0) ∨ (east = false ∧ 1 ≤ k))) ∨
  (∃ p, c ∈ headCells p ∧ k = m)

/-- Every original generated TDN cell has a literal source phase and its
physical slot; the result remains uniform over all generated words. -/
theorem tdnCells_physical_shape (n : ℕ)
    {v : Tile.Section4.Round3.ScaleR5.Pt}
    (hv : v ∈ tdnCells n) :
    ∃ (m k : ℕ) (c : Cell), (m : ℤ) + 1 = Lz n ∧ k ≤ m ∧
      TdnPieceAt m k c ∧
      v = (c.1 - 32 * (k : ℤ) + 32 * (m : ℤ), c.2.1, c.2.2) := by
  obtain ⟨j, S, p, b, w, u, hw, pl, hpl, rfl⟩ := hv
  refine ⟨w.length, ?_⟩
  unfold fullSched at hpl
  rcases List.mem_append.mp hpl with hpl | hpl
  · rcases List.mem_append.mp hpl with hpl | hpl
    · rcases List.mem_append.mp hpl with hpl | hpl
      · obtain ⟨t, ht, e, he, hpos⟩ := passSched_cell j pl hpl
        refine ⟨t.2.2.length, e.cell, hw, ?_, ?_, ?_⟩
        · have h := (tdnDriver j p).stations_length_lt _ _ t ht
          simp only [List.length_cons] at h
          omega
        · exact Or.inl ⟨p, t.2.1, mem_mkE he⟩
        · rw [hpos, legLocal_cAt_slot]
      · obtain ⟨e, he, hpos⟩ := preSched_cell j pl hpl
        refine ⟨0, e.cell, hw, Nat.zero_le _, ?_, ?_⟩
        · exact Or.inr (Or.inl ⟨p, mem_mkE he, rfl⟩)
        · rw [hpos, ← slot_zero e.cell, legLocal_cAt_slot]
          simp
    · obtain ⟨t, ht, e, he, hpos, hphase⟩ :=
        R5ChainCrossTdnPhase.segSched_phase_slot j S p b w u pl hpl
      refine ⟨w.length - t.2.2.length, e.cell, hw, Nat.sub_le _ _, ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl ⟨p, t.1, mem_mkE he, hphase⟩))
      · rw [hpos, legLocal_cAt_slot]
  · simp only [hdSched, Tile.Section4.Round3.PassDriverTdnKPass.piece,
      List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨e, he, rfl⟩ := hpl
    refine ⟨w.length, e.cell, hw, Nat.le_refl _, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr ⟨p, mem_mkE he, rfl⟩))
    · show legLocal w u (Geometry.Position.translate
          (Geometry.Position.translate u (west w.length))
          (Tile.Section4.Round3.PassDriverTDNPieceGenerated.cellPos e.cell)) = _
      rw [hd_pos, legLocal_cAt_slot]

end Tile.Section4.Round3.R5ChainCrossTdnPhysicalShape

#print axioms Tile.Section4.Round3.R5ChainCrossTdnPhysicalShape.tdnCells_physical_shape
