/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTDNPieceGenerated
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Mathlib.Tactic.FinCases
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated

@[expose] public section


/-!
# The TDN stock: shared base definitions

Split off from `PassDriverTDNStock` so that each direction's receiver-bucket
check (`PassDriverTDNStockDirXm`, `..DirXp`, ..) is its own compilation unit:
running all twelve `decide +kernel` checks (six directions, two theorems
each) in a single `lean` process OOMs at 15 GB even alone on an otherwise
idle machine, while a single direction's pair of checks takes ~50s — the same
per-direction isolation DELAY's own stock certificate uses
(`DelayGenerated/Check/{Xm,Xp,Ym,Yp,Zm,Zp}/...`), needed here too even though
the TDN stock (10514 types, 10516 labels) is far smaller than DELAY's (116,564
types), because it is the same *linear per-direction* `rowBucketSortCheckB`
check as `PassDriverCDprimeStock` (fine at CDprime's 57 labels), not
DELAY's chunked `IndexTree`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverTDNPieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! ## Stock rows as physical tiles -/

def blankTileRow : TileRow := ⟨0, 0, 0, 0, 0, 0⟩
def tileRowArray : Array TileRow := tileRows.toArray

/-- The physical tile of stock row `i` (the blank tile past the end). -/
def inventoryTileAt (i : Nat) : PhysicalTile :=
  ((tileRowArray[i]?).getD blankTileRow).toPhysical

/-- The numeric code of a glue port (`0` for blank). -/
def faceCode : GluePort Label → Nat
  | none => 0
  | some label => label.val + 1

theorem tileRows_length : tileRows.length = stockCount := by decide +kernel

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem inventoryTileAt_eq_get (i : Nat) (hi : i < tileRows.length) :
    inventoryTileAt i = (tileRows[i]'hi).toPhysical := by
  unfold inventoryTileAt tileRowArray
  rw [List.getElem?_toArray, List.getElem?_eq_getElem hi]
  rfl

/-- Every in-range row is a tile of the stock. -/
theorem inventoryTileAt_mem (i : Nat) (hi : i < stockCount) : inventoryTileAt i ∈ tileSet := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  rw [tileSet_eq]
  show _ ∈ (tileRows.map TileRow.toPhysical).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hil, rfl⟩)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := by
      rw [← tileSet_eq]
      exact h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

/-! ## The receiver index -/

/-- The face codes of the stock along one direction, row by row. -/
def expectedCodes (direction : Direction 3) : Array Nat :=
  (tileRows.map fun r => faceCode (r.toPhysical direction)).toArray

theorem expectedCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    ((expectedCodes direction)[i]?).getD 0 = faceCode (inventoryTileAt i direction) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold expectedCodes
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

def indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  (Finset.univ : Finset (GluePort Label)).biUnion fun port =>
    (fiber port).image fun tile => ((direction, port), tile)

def expectedDirectionEntries (direction : Direction 3) :
    Finset (PortEntry (d := 3) (Label := Label)) :=
  tileSet.image fun tile => ((direction, tile direction), tile)

theorem directionEntries_of_row_check (direction : Direction 3)
    (buckets : Array (Array Nat))
    (hcheck : rowBucketSortCheckB stockCount buckets (expectedCodes direction) = true) :
    indexedDirectionEntries direction (rowBucketFiber inventoryTileAt faceCode buckets) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_iff_of_sort tileSet inventoryTileAt faceCode
    faceCode_injective direction stockCount buckets (expectedCodes direction)
    tileSet_inventory_iff (fun i hi => expectedCodes_get direction i hi) hcheck
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

end Tile.Section4.Round3.PassDriverTDNPieceGenerated
