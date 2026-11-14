/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPPieceGenerated
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Mathlib.Tactic.FinCases
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated

@[expose] public section


/-!
# The FUP stock: shared base definitions

The stock rows as physical tiles (`inventoryTileAt`, `tileSet_inventory_iff`), the face codes of
the stock along a direction (`directionCodes`, `expectedCodes`), and the bridge from a bucket array
to the port graph of one direction.  `directionEntries_of_spec` takes the bucket law (a row is in
the bucket of a code exactly when its face carries the code), which `PassDriverFUPStock` proves
for buckets computed from the rows (`Tile.Checker.RowBuckets`); `directionEntries_of_row_check`
takes the Bool sort check `rowBucketSortCheckB` instead (the route the literal bucket files
`PassDriverFUPStockDir*` used before the buckets were computed).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFUPPieceGenerated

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
  show _ ∈ (tileRows.map TileRow.toPhysical).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hil, rfl⟩)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

/-! ## The receiver index -/

/-- Face codes are below `labelCount + 1`: the code range of the receiver buckets. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

/-- The face codes of the stock along one direction, row by row, as a list. -/
def directionCodes (direction : Direction 3) : List Nat :=
  tileRows.map fun r => faceCode (r.toPhysical direction)

theorem directionCodes_length (direction : Direction 3) :
    (directionCodes direction).length = stockCount := by
  unfold directionCodes
  rw [List.length_map, tileRows_length]

theorem directionCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    (directionCodes direction)[i]? = some (faceCode (inventoryTileAt i direction)) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold directionCodes
  rw [List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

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

/-- A receiver fibre from the bucket law alone: a row is in the bucket of a code exactly when its
face in the direction carries that code.  No Bool check of the buckets is involved. -/
theorem mem_rowBucketFiber_iff_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code)
    (port : GluePort Label) (tile : PhysicalTile) :
    tile ∈ rowBucketFiber inventoryTileAt faceCode buckets port ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hc, hb⟩ := (hspec _ i).1 hi
    exact ⟨inventoryTileAt_mem i hc, faceCode_injective hb⟩
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (tileSet_inventory_iff _).1 htile
    exact ⟨i, (hspec _ i).2 ⟨hi, by rw [hport]⟩, rfl⟩

/-- The port graph of one direction from the bucket law of a bucket array. -/
theorem directionEntries_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code) :
    indexedDirectionEntries direction (rowBucketFiber inventoryTileAt faceCode buckets) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_iff_of_spec direction buckets hspec
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

end Tile.Section4.Round3.PassDriverFUPPieceGenerated
