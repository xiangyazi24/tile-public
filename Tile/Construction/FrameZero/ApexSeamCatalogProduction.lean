/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ApexSeamCatalog
public import Tile.Construction.Labels.PartialCatalog

@[expose] public section


/-!
# P5 production repair, slice S2: the production instance

`r5InventorySeam` is the production inventory with the six old terminal-fork keys replaced
physically in every family (`Tile.Construction.FrameZero.ApexSeamCatalog`). Whichever families
install `oldFork j p` (`z10b j`, the numeric `q6e j`, or any other), the key is replaced everywhere.

The `Tile.Construction.Labels.PartialCatalog` closure (315 unbuilt modules) does not fit the cloud.
The generic lemmas it instantiates are compiled in `Tile.Construction.FrameZero.ApexSeamCatalog`.
-/

set_option autoImplicit false

-- Match the finite reduction budget of the production platform consumer.

namespace Tile.Construction.FrameZero.ApexSeamRepair

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- **The repaired production inventory.** -/
def r5InventorySeam : Tile.Construction.Family.Inventory String :=
  mapInventory seamRepairAll Tile.Construction.Labels.Inventory.r5Inventory

set_option backward.isDefEq.respectTransparency false in
/-- Every old fork is installed in `r5Inventory`, already through `z10b j`. -/
theorem oldFork_mem_r5Inventory (j : Fin 4) (p : Bool) :
    oldFork j p ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rw [Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.z10b j, ?_⟩
  change oldFork j p ∈ (Tile.Construction.Labels.Inventory.z10bFamily j).stock
  exact oldFork_mem_framed_base j p

/-- **Whole-catalog stock equation** for the production inventory. -/
theorem mem_r5InventorySeam_stock_iff (t : PhysicalTile 3 String) :
    t ∈ r5InventorySeam.stock ↔
      (t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t =
          seamFork j p := by
    simpa only [r5InventorySeam] using
      (mem_seamStock_iff Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) t)

/-- **Census transfer**: fibres away from the fork faces are unchanged. -/
theorem r5InventorySeam_fibre_eq (e : Direction 3) (g : GluePort String)
    (hof : ∀ j p, j ≠ 2 → oldFork j p e ≠ g) (hsf : ∀ j p, j ≠ 2 → seamFork j p e ≠ g) :
    r5InventorySeam.fibre e g = Tile.Construction.Labels.Inventory.r5Inventory.fibre e g := by
    simpa only [r5InventorySeam] using
      (seamFibre_eq_of_faces Tile.Construction.Labels.Inventory.r5Inventory
        (fun j p _ => oldFork_mem_r5Inventory j p) e g hof hsf)

end Tile.Construction.FrameZero.ApexSeamRepair
