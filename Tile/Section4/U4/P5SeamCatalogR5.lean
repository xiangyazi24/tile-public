/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.P5SeamCatalog
public import Tile.Section4.U4.R5PartialCatalog

@[expose] public section


/-!
# P5 production repair, slice S2: the production instance

`r5InventorySeam` is the production inventory with the six old terminal-fork keys replaced
physically in every family (`P5SeamCatalog`). Whichever families install `oldFork j p` (`z10b j`,
the numeric `q6e j`, or any other), the key is replaced everywhere.

The `R5PartialCatalog` closure (315 unbuilt modules) does not fit the cloud.
The generic lemmas it instantiates are compiled in `P5SeamCatalog`.
-/

set_option autoImplicit false

-- Match the finite reduction budget of the production platform consumer.

namespace Tile.Section4.U4.P5SeamRepair

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open P5ForkReplacementDesign

/-- **The repaired production inventory.** -/
def r5InventorySeam : Inventory String :=
  mapInventory seamRepairAll R5Inventory.r5Inventory

set_option backward.isDefEq.respectTransparency false in
/-- Every old fork is installed in `r5Inventory`, already through `z10b j`. -/
theorem oldFork_mem_r5Inventory (j : Fin 4) (p : Bool) :
    oldFork j p ∈ R5Inventory.r5Inventory.stock := by
  rw [Inventory.mem_stock]
  refine ⟨R5Inventory.Fam.z10b j, ?_⟩
  change oldFork j p ∈ (R5Inventory.z10bFamily j).stock
  exact oldFork_mem_framed_base j p

/-- **Whole-catalog stock equation** for the production inventory. -/
theorem mem_r5InventorySeam_stock_iff (t : PhysicalTile 3 String) :
    t ∈ r5InventorySeam.stock ↔
      (t ∈ R5Inventory.r5Inventory.stock ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t = seamFork j p := by
    simpa only [r5InventorySeam] using
      (mem_seamStock_iff R5Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) t)

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = R5Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces R5Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

/-- No old key outside frame 2 remains installed. -/
theorem oldFork_not_mem_r5InventorySeam (j : Fin 4) (p : Bool) (hj : j ≠ 2) :
    oldFork j p ∉ r5InventorySeam.stock := by
  rw [mem_r5InventorySeam_stock_iff]
  rintro (⟨-, hd⟩ | ⟨k, q, -, he⟩)
  · exact hd ((delete6_oldFork_iff j p).mpr hj)
  · by_cases hjk : j = k
    · subst hjk
      exact seamFork_ne_oldFork j q p hj he.symm
    · exact seamFork_ne_oldFork_cross k j q p (Ne.symm hjk) he.symm

end Tile.Section4.U4.P5SeamRepair
