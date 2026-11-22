/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeFamily
public import Tile.Construction.Prefix.ProbeResetLN
public import Tile.Construction.Prefix.InventoryRepair

@[expose] public section


/-! These families use semantic station
and reset roles. They do not assert correspondence to the frozen Z10B leaf;
seed and DROP7 components are separate remaining obligations. -/
set_option autoImplicit false
namespace Tile.Construction.FrameZero.Probe
open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Apply the side-zero repair exactly when the original source tile is a
terminal decision fork. All other source station tiles retain their faces. -/
def repair (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  if Tile.Construction.Prefix.InventoryRepair.terminalFork t then
      Tile.Construction.Prefix.InventoryRepair.sideZeroFork t else t

/-- Source station family with repaired terminal forks; no fixture indices. -/
def stationFamily : Tile.Construction.Family.Family String :=
    Tile.Construction.Prefix.ProbeFamily.stringFamily.map repair

/-- The legacy bridge is the only removed reset source phase. Forks and the
all-blank occupancy guard remain. -/
def keepReset : Tile.Construction.Prefix.ProbeResetLN.Role → Bool
  | .serial _ .bridge _ => false
  | _ => true

/-- Nonstation source reset roles after deleting the legacy bridge phase. -/
def resetFamily : Tile.Construction.Family.Family String where
  Index := {r : Tile.Construction.Prefix.ProbeResetLN.Role // keepReset r = true}
  gen := fun r => Tile.Construction.Prefix.ProbeResetLN.faces r.1

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

/-- Every retained reset tile comes from the existing complete reset grammar. -/
theorem reset_stock_subset : resetFamily.stock ⊆
    Tile.Construction.Prefix.ProbeResetLN.family.stock := by
  intro t ht
  obtain ⟨r, _, hr⟩ := (mem_reset_stock t).mp ht
  exact (Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff t).mpr ⟨r, hr⟩

#print axioms mem_reset_stock
#print axioms reset_stock_subset
end Tile.Construction.FrameZero.Probe
