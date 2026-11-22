/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositRepairStock
public import Tile.Construction.Platform.TileNumbering

@[expose] public section


/-! The repaired physical platform and its own canonical tile numbering.
The order is the existing frozen six-face order; sorting is used only as a
finite construction, never as a stock census or an arbitrary equivalence. -/
set_option autoImplicit false
noncomputable section
namespace Tile.Construction.Platform.Platform
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N
attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Exactly the repaired inventory, with the existing native unit glue. -/
def platform : TilePlatform 3 String := starInventory.platform
    Tile.Construction.Platform.TileNumbering.glue

theorem platform_stock : platform.tileSet = starInventory.stock := rfl

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

/-- The same comparison used by the original platform, exposed directly
so its constructive comparison is available to the finite sort. -/
def tileLE (left right : TileType 3 (GluePort String)) : Prop :=
  Tile.Construction.Platform.TileNumbering.faceKey left ≤
      Tile.Construction.Platform.TileNumbering.faceKey right

local instance tileLEDecidable : DecidableRel tileLE := fun left right =>
  inferInstanceAs (Decidable (Tile.Construction.Platform.TileNumbering.faceKey left ≤
      Tile.Construction.Platform.TileNumbering.faceKey right))

local instance tileLETrans : IsTrans (TileType 3 (GluePort String)) tileLE :=
  ⟨fun _ _ _ hab hbc => hab.trans hbc⟩

local instance tileLEAntisymm : Std.Antisymm tileLE :=
  ⟨fun _ _ hab hba => Tile.Construction.Platform.TileNumbering.faceKey_injective (hab.antisymm hba)⟩

local instance tileLETotal : Std.Total tileLE :=
  ⟨fun left right => le_total (Tile.Construction.Platform.TileNumbering.faceKey left)
      (Tile.Construction.Platform.TileNumbering.faceKey right)⟩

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

theorem glue_positive (a : String) : 0 < platform.glue.strength a := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.strength a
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
#print axioms glue_positive
#check platform
#check tileIndex
end Tile.Construction.Platform.Platform
