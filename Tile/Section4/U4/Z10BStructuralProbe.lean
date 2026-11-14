/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralProbeFamily
public import Tile.Section4.Round3.Q6StructuralProbeResetLN
public import Tile.Section4.U4.Q6InventoryRepair

@[expose] public section


/-! These families use semantic station
and reset roles. They do not assert correspondence to the frozen Z10B leaf;
seed and DROP7 components are separate remaining obligations. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralProbe
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

/-- Apply the side-zero repair exactly when the original source tile is a
terminal decision fork. All other source station tiles retain their faces. -/
def repair (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  if Q6InventoryRepair.terminalFork t then Q6InventoryRepair.sideZeroFork t else t

/-- Source station family with repaired terminal forks; no fixture indices. -/
def stationFamily : Family String := Q6StructuralProbeFamily.stringFamily.map repair

/-- Repairing each source role has exactly the delete-and-replace stock semantics
used at the Z10B boundary. Physical duplicates are handled by Family.stock. -/
theorem station_stock_repair : stationFamily.stock =
    (Q6StructuralProbeFamily.stringFamily.restrict fun i =>
      Q6InventoryRepair.terminalFork (Q6StructuralProbeFamily.stringFamily.gen i) = false).stock ∪
    (Q6InventoryRepair.forkReplacement Q6StructuralProbeFamily.stringFamily).stock := by
  ext t
  simp only [stationFamily, Family.mem_stock, Family.map,
    Finset.mem_union, Q6InventoryRepair.forkReplacement, Family.restrict]
  constructor
  · rintro ⟨i, rfl⟩
    cases h : Q6InventoryRepair.terminalFork (Q6StructuralProbeFamily.stringFamily.gen i) with
    | false => exact Or.inl ⟨⟨i, h⟩, by simp [repair, h]⟩
    | true => exact Or.inr ⟨⟨i, h⟩, by simp [repair, h]⟩
  · rintro (⟨⟨i, hi⟩, ht⟩ | ⟨⟨i, hi⟩, ht⟩)
    · exact ⟨i, by simpa [repair, hi] using ht⟩
    · exact ⟨i, by simpa [repair, hi] using ht⟩

/-- The legacy bridge is the only removed reset source phase. Forks and the
all-blank occupancy guard remain. -/
def keepReset : Q6StructuralProbeResetLN.Role → Bool
  | .serial _ .bridge _ => false
  | _ => true

/-- Nonstation source reset roles after deleting the legacy bridge phase. -/
def resetFamily : Family String where
  Index := {r : Q6StructuralProbeResetLN.Role // keepReset r = true}
  gen := fun r => Q6StructuralProbeResetLN.faces r.1

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Q6StructuralProbeResetLN.Role,
      keepReset r = true ∧ Q6StructuralProbeResetLN.faces r = t := by
  rw [Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

/-- Every retained reset tile comes from the existing complete reset grammar. -/
theorem reset_stock_subset : resetFamily.stock ⊆ Q6StructuralProbeResetLN.family.stock := by
  intro t ht
  obtain ⟨r, _, hr⟩ := (mem_reset_stock t).mp ht
  exact (Q6StructuralProbeResetLN.mem_stock_iff t).mpr ⟨r, hr⟩

#print axioms station_stock_repair
#print axioms mem_reset_stock
#print axioms reset_stock_subset
end Tile.Section4.U4.Z10BStructuralProbe
