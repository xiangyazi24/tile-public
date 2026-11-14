/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositRepairStock
public import Tile.Section4.U4.R5Platform

@[expose] public section


/-! The repaired physical platform and its own canonical tile numbering.
The order is the existing frozen six-face order; sorting is used only as a
finite construction, never as a stock census or an arbitrary equivalence. -/
set_option autoImplicit false
noncomputable section
namespace Tile.Section4.U4.R5StarPlatform
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock
open DelayDepositRepairStock

attribute [local irreducible] Inventory.stock starInventory E N
attribute [local irreducible] P5SeamRepair.r5InventorySeam
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-- Exactly the repaired inventory, with the existing native unit glue. -/
def platform : TilePlatform 3 String := starInventory.platform R5Platform.glue

theorem platform_stock : platform.tileSet = starInventory.stock := rfl

theorem platform_glue : platform.glue = R5Platform.glue := rfl

/-- The same comparison used by the original platform, exposed directly
so its constructive comparison is available to the finite sort. -/
def tileLE (left right : TileType 3 (GluePort String)) : Prop :=
  R5Platform.faceKey left ≤ R5Platform.faceKey right

local instance tileLEDecidable : DecidableRel tileLE := fun left right =>
  inferInstanceAs (Decidable (R5Platform.faceKey left ≤ R5Platform.faceKey right))

local instance tileLETrans : IsTrans (TileType 3 (GluePort String)) tileLE :=
  ⟨fun _ _ _ hab hbc => hab.trans hbc⟩

local instance tileLEAntisymm : Std.Antisymm tileLE :=
  ⟨fun _ _ hab hba => R5Platform.faceKey_injective (hab.antisymm hba)⟩

local instance tileLETotal : Std.Total tileLE :=
  ⟨fun left right => le_total (R5Platform.faceKey left) (R5Platform.faceKey right)⟩

/-- The repaired stock sorted by the unchanged physical six-face key. -/
def tileList : List (TileType 3 (GluePort String)) := starInventory.stock.sort tileLE

theorem tileList_nodup : tileList.Nodup := Finset.sort_nodup _ _

theorem mem_tileList_iff (t : TileType 3 (GluePort String)) :
    t ∈ tileList ↔ t ∈ starInventory.stock := Finset.mem_sort _

/-- New ids name precisely the repaired physical stock in canonical order. -/
def tileIndex : PlatformTileIndex platform where
  tileCount := tileList.length
  tileOf := tileList.get
  tileOf_mem := by
    intro i
    rw [platform_stock]
    exact (mem_tileList_iff _).mp (List.get_mem _ _)
  tileOf_injective := tileList_nodup.injective_get
  tileOf_surjective := by
    intro t ht
    rw [platform_stock] at ht
    exact List.mem_iff_get.mp ((mem_tileList_iff _).mpr ht)

theorem tileIndex_count : tileIndex.tileCount = starInventory.stock.card := by
  simpa only [platform_stock] using tileIndex.tileCount_eq_card

theorem mem_platform_iff (t : TileType 3 (GluePort String)) :
    t ∈ platform.tileSet ↔ (t ∈ P5SeamRepair.r5InventorySeam.stock ∧ t ∉ E) ∨ t ∈ N := by
  rw [platform_stock,mem_star_iff]

theorem glue_positive (a : String) : 0 < platform.glue.strength a := by
  change 0 < R5Platform.glue.strength a
  exact Nat.zero_lt_one

#print axioms platform
#print axioms platform_stock
#print axioms platform_glue
#print axioms tileLE
#print axioms tileLEDecidable
#print axioms tileLETrans
#print axioms tileLEAntisymm
#print axioms tileLETotal
#print axioms tileList
#print axioms tileList_nodup
#print axioms mem_tileList_iff
#print axioms tileIndex
#print axioms tileIndex_count
#print axioms mem_platform_iff
#print axioms glue_positive
#check platform
#check tileIndex
#check @mem_platform_iff
end Tile.Section4.U4.R5StarPlatform
