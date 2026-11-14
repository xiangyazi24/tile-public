/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralLo3Core
public import Tile.Section4.U4.Z10BStructuralLo3Drop
public import Tile.Section4.U4.R5PartialCatalog

@[expose] public section


/-! Exact source-structural LO3 fibre of the installed frame-zero Z10B.
The odd station component supplies its physical LU singleton. Every other
component is excluded using source constructors and label namespaces. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralLo3
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling

/-- The unframed source union has exactly the odd station's LU receiver at LO3.
This is unconditional in both the source state and the arbitrary read bit. -/
theorem base_lo3_fibre (s : State) (b : Bool) :
    Z10BStructural.base.fibre zm (some (labelSpell (.north (.lo true s 3)))) =
      {physicalSpell (readerTile true s b .lu)} := by
  apply Finset.ext
  intro t
  rw [Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    rcases (Z10BStructural.mem_base_stock t).mp ht with hs | hd | hc
    · exact False.elim (seed_no_lo3 s t hs hf)
    · have hm := Family.mem_fibre.mpr ⟨hd,hf⟩
      rw [Z10BStructuralLo3Drop.drop_lo3_empty s] at hm
      exact False.elim (Finset.notMem_empty t hm)
    · rcases (Z10BStructuralCore.mem_core_stock t).mp hc with
        ho | hr | hret | hseal | hp | hpr
      · have hm := Family.mem_fibre.mpr ⟨ho,hf⟩
        rw [Q6StructuralStringLo3.string_lo3_fibre s b] at hm
        exact Finset.mem_singleton.mp hm
      · exact False.elim (reset_no_lo3 s t hr hf)
      · exact False.elim (return_no_lo3 s t hret hf)
      · exact False.elim (seal_no_lo3 s t hseal hf)
      · exact False.elim (probe_station_no_lo3 s t hp hf)
      · exact False.elim (probe_reset_no_lo3 s t hpr hf)
  · rintro rfl
    have hm : physicalSpell (readerTile true s b .lu) ∈
        Q6StructuralOddFamily.stringFamily.fibre zm
          (some (labelSpell (.north (.lo true s 3)))) := by
      rw [Q6StructuralStringLo3.string_lo3_fibre s b]
      exact Finset.mem_singleton_self _
    obtain ⟨ht,hf⟩ := Family.mem_fibre.mp hm
    exact ⟨(Z10BStructural.mem_base_stock _).mpr
      (Or.inr (Or.inr ((Z10BStructuralCore.mem_core_stock _).mpr (Or.inl ht)))),hf⟩

/-- Installed frame zero has exactly one physical receiver for the semantic
odd LO3 wire, namely the LU tile. Frame-zero stock identity connects the
source union to the catalog without a frozen-stock enumeration. -/
theorem z10b0_lo3_fibre (s : State) (b : Bool) :
    (R5Inventory.z10bFamily 0).fibre zm
      (some (labelSpell (.north (.lo true s 3)))) =
      {physicalSpell (readerTile true s b .lu)} := by
  change (R5Inventory.z10bFamily 0).stock.filter _ = _
  rw [R5Inventory.z10bFamily_zero_stock]
  exact base_lo3_fibre s b

#print axioms base_lo3_fibre
#print axioms z10b0_lo3_fibre
end Tile.Section4.U4.Z10BStructuralLo3
