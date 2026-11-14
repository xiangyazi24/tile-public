/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5PartialCatalog
public import Tile.Section4.U4.P5SeamCatalogR5
public import Tile.Simulation.PlatformIndex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.PiLex
public import Mathlib.Order.WithBot

@[expose] public section


/-!
# The concrete R5 platform and its stable tile numbering

The runtime compiler names platform tiles by natural-number ids.  This file
derives one explicit numbering from the completed 101-family inventory.  Tiles
are sorted lexicographically by their six ports in the frozen external order
`xm, xp, ym, yp, zm, zp`; blank ports precede labelled ports through the
standard order on `Option String`.

The construction contains no generated seven-million-row table and makes no
arbitrary `Classical.choice` of a finite equivalence.
-/

set_option autoImplicit false

noncomputable section

namespace Tile.Section4.U4.R5Platform

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock Tile.Section4.U4.R5Inventory.r5Inventory Tile.Section4.U4.P5SeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5Inventory

abbrev R5Tile := TileType 3 (GluePort String)

/-- The six physical faces in the frozen external order. -/
def faceDirection (i : Fin 6) : Direction 3 :=
  if i = 0 then ⟨0, .negative⟩
  else if i = 1 then ⟨0, .positive⟩
  else if i = 2 then ⟨1, .negative⟩
  else if i = 3 then ⟨1, .positive⟩
  else if i = 4 then ⟨2, .negative⟩
  else ⟨2, .positive⟩

/-- Every three-dimensional direction occurs at its prescribed external slot. -/
theorem faceDirection_surjective : Function.Surjective faceDirection := by
  rintro ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · exact ⟨0, by simp [faceDirection]⟩
  · exact ⟨1, by simp [faceDirection]⟩
  · exact ⟨2, by simp [faceDirection]⟩
  · exact ⟨3, by simp [faceDirection]⟩
  · exact ⟨4, by simp [faceDirection]⟩
  · exact ⟨5, by simp [faceDirection]⟩

/-- Six-face key, ordered lexicographically in external frozen order. -/
abbrev FaceKey := Πₗ _ : Fin 6, WithBot String

def faceKey (tile : R5Tile) : FaceKey :=
  toLex fun i => tile (faceDirection i)

theorem faceKey_injective : Function.Injective faceKey := by
  intro left right h
  funext direction
  obtain ⟨i, rfl⟩ := faceDirection_surjective direction
  exact congrArg (fun key : FaceKey => key i) h

/-- The canonical order on physical R5 tiles, transported from their six-face keys. -/
@[reducible] def tileLinearOrder : LinearOrder R5Tile :=
  LinearOrder.lift' faceKey faceKey_injective

abbrev tileLE (left right : R5Tile) : Prop := faceKey left ≤ faceKey right

local instance : DecidableRel tileLE := fun left right =>
  inferInstanceAs (Decidable (faceKey left ≤ faceKey right))

local instance : IsTrans R5Tile tileLE :=
  ⟨fun _ _ _ hab hbc => hab.trans hbc⟩

local instance : Std.Antisymm tileLE :=
  ⟨fun _ _ hab hba => faceKey_injective (hab.antisymm hba)⟩

local instance : Std.Total tileLE :=
  ⟨fun left right => le_total (faceKey left) (faceKey right)⟩

/-- The installed R5 inventory: the v7g catalog with the six old terminal-fork keys replaced by the
seam keys in every family (P5 repair S2, `U4/P5SeamCatalogR5`). -/
abbrev installedInventory : Inventory String := P5SeamRepair.r5InventorySeam

/-- The complete R5 stock, sorted by its six-face key. -/
def tileList : List R5Tile :=
  installedInventory.stock.sort tileLE

theorem tileList_nodup : tileList.Nodup := by
  exact Finset.sort_nodup installedInventory.stock tileLE

theorem mem_tileList_iff (tile : R5Tile) :
    tile ∈ tileList ↔ tile ∈ installedInventory.stock := by
  exact Finset.mem_sort tileLE

/-- Unit-strength standard glue physics used by the R5 construction. -/
def glue : GluePhysics String where
  strength := fun _ => 1

/-- The concrete fixed R5 platform. -/
def platform : TilePlatform 3 String :=
  installedInventory.platform glue

/-- Membership in the installed platform records the physical six-key replacement. -/
theorem mem_platform_iff (tile : R5Tile) :
    tile ∈ platform.tileSet ↔
      (tile ∈ r5Inventory.stock ∧ ¬ P5ForkReplacementDesign.Delete6 tile) ∨
        ∃ j p, j ≠ 2 ∧ tile = P5SeamRepair.seamFork j p := by
  change tile ∈ installedInventory.stock ↔ _
  exact P5SeamRepair.mem_r5InventorySeam_stock_iff tile

/-- An old installed tile survives when it is not one of the deleted keys. -/
theorem mem_platform_of_mem_old_stock (tile : R5Tile)
    (hstock : tile ∈ r5Inventory.stock)
    (hkeep : ¬ P5ForkReplacementDesign.Delete6 tile) :
    tile ∈ platform.tileSet :=
  (mem_platform_iff tile).2 (Or.inl ⟨hstock, hkeep⟩)

/-- Stable explicit runtime numbering of the complete R5 platform. -/
def tileIndex : PlatformTileIndex platform where
  tileCount := tileList.length
  tileOf := tileList.get
  tileOf_mem := by
    intro i
    have hmem : tileList.get i ∈ tileList := List.get_mem _ _
    simpa [platform, Inventory.platform] using (mem_tileList_iff _).1 hmem
  tileOf_injective := tileList_nodup.injective_get
  tileOf_surjective := by
    intro tile htile
    have hstock : tile ∈ installedInventory.stock := by
      simpa [platform, Inventory.platform] using htile
    exact List.mem_iff_get.1 ((mem_tileList_iff tile).2 hstock)

theorem tileIndex_count : tileIndex.tileCount = installedInventory.stock.card := by
  simpa [platform, Inventory.platform] using tileIndex.tileCount_eq_card

#print axioms faceDirection_surjective
#print axioms faceKey_injective
#print axioms tileList_nodup
#print axioms mem_tileList_iff
#print axioms tileIndex_count

end Tile.Section4.U4.R5Platform
