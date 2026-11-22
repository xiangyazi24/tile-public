/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectInput
import Tile.Construction.Orientation.SelectChecked
import Tile.Construction.Orientation.Seed

/-!
# Actual-seed occupancy for every even SELECT station occurrence

Every initialized physical alias has an occupied designated predecessor.
The initial input is downward. Every other input is a checked source face,
whose installed BF namespace differs from the actual seed port namespace.
No assertion that a SELECT tile cannot occur in the seed is needed.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectSeed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Select.CertNative
open Tile.Construction.Orientation.SelectOccurrence Tile.Construction.Orientation.SelectInput

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- The literal BF namespace fixes byte seven, independently of all suffixes. -/
theorem digitBF_char7 {k : Fin 4} {label : String} (h : DigitBF k label) :
    label.toList[7]? = some 'B' := by
  obtain ⟨rest, rfl⟩ := h
  rw [String.append_assoc, String.toList_append] <;> rfl

/-- The actual native seed port has byte seven 'n', so no BF label is a port. -/
theorem digitBF_not_port {k : Fin 4} {label : String} (h : DigitBF k label) :
    ¬ Tile.Construction.Seed.RootedNative.portP label := by
  rintro ⟨j, rfl⟩
  have hc := (digitBF_char7 h).symm.trans (Tile.Construction.Seed.RootedNative.port_char j)
  have hn := congrArg Char.toNat (Option.some.inj hc)
  change (66 : Nat) = 110 at hn
  omega

end Tile.Construction.Orientation.SelectSeed
