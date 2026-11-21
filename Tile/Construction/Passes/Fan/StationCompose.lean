/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreEntryRoute
public import Tile.Construction.Passes.Fan.StoreRoute
public import Tile.Construction.Passes.Fan.Positions

@[expose] public section


/-! Source-order composition of the FAN reader and native store routes. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StationCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.ReaderJoint
open Tile.Construction.Passes.Fan.StoreEntryRoute
open Tile.Construction.Passes.Fan.StoreRoute
open Tile.Construction.Passes.Fan.RouteComposition
open Tile.Construction.Passes.Fan.Positions
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The source reader positions, independent of state labels. -/
private theorem reader_positions (p : Parity) (s : State) (b : Bool) :
    (readerPiece p s b).map Prod.fst = readerPositions b := by
  rfl

private theorem occupiedAfter_positions (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) :
    occupiedAfter A xs = (xs.map Prod.fst).foldl (fun acc q => insert q acc) A := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih => simpa [occupiedAfter] using ih (insert x.1 A)

private def readerOccupied (b : Bool) : Finset (Position 3) :=
  (readerPositions b).foldl (fun acc q => insert q acc) (readerInitial b)

private theorem reader_occupied (p : Parity) (s : State) (b : Bool) :
    occupiedAfter (readerInitial b) (readerPiece p s b) = readerOccupied b := by
  rw [occupiedAfter_positions, reader_positions]
  rfl

/-- The last reader cell is the unique native-store start predecessor. -/
private theorem store_back_reader (p : Parity) (s : State) (b : Bool) :
    pos 1 (sourceStartY b) 0 ∈
      occupiedAfter (readerInitial b) (readerPiece p s b) := by
  rw [reader_occupied]
  cases b <;> decide

/-- Every source store row remains fresh after the actual reader prefix. The
finite check sees only the parity, read bit, write bit, and path coordinates. -/
private theorem store_fresh_reader (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeStorePiece p s b,
      m.1 ∉ occupiedAfter (readerInitial b) (readerPiece p s b) := by
  intro m hm
  have hpos : m.1 ∈ nativeStorePositions p b (output s b).1 := by
    rw [← nativeStore_positions]
    exact List.mem_map_of_mem hm
  have hstatic : ∀ (p : Parity) (b w : Bool),
      (nativeStorePositions p b w).all (fun q => decide (q ∉ readerOccupied b)) = true := by
    intro q r w
    cases q <;> cases r <;> cases w <;> decide
  rw [reader_occupied]
  have h := List.all_eq_true.mp (hstatic p b (output s b).1) m.1 hpos
  simpa only [decide_eq_true_eq] using h

private def storeTail (p : Parity) (s : State) (b : Bool) :
    List (PhysicalMove 3 Label) := (nativeStorePiece p s b).drop 1

private theorem store_cons (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b =
      (pos 0 (sourceStartY b) 0,startTile p s b) :: storeTail p s b := by
  cases p <;> simp [storeTail,nativeStore_decomposition,startMoves]

/-- Actual reader and native-store pieces compose at the source start tile.
The only finite check is their coordinate separation. -/
theorem reader_nativeStore_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b) := by
  let sentinel : PhysicalMove 3 Label :=
    (pos 0 (sourceStartY b) 0,startTile p s b)
  have hpre : RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ [sentinel]) := by
    exact reader_store_route S hstock hpos p s b
  have hstore := nativeStorePiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {pos 1 (sourceStartY b) 0} (readerOccupied b)
    (nativeStorePiece p s b) hstore (by
      intro m hm
      simpa only [reader_occupied] using store_fresh_reader p s b m hm)
  have hsub : {pos 1 (sourceStartY b) 0} ⊆ readerOccupied b := by
    simpa only [Finset.singleton_subset_iff] using
      ((reader_occupied p s b).symm ▸ store_back_reader p s b)
  rw [Finset.union_eq_right.mpr hsub] at hext
  rw [store_cons p s b] at hext
  have hpost : RouteOK S (canonicalIndex S.tileSet)
      (occupiedAfter (readerInitial b) (readerPiece p s b))
      (sentinel :: storeTail p s b) := by
    simpa only [reader_occupied,sentinel] using hext
  have h := route_splice S (canonicalIndex S.tileSet)
    (readerInitial b) (readerPiece p s b) sentinel (storeTail p s b)
    hpre hpost
  rw [store_cons p s b]
  exact h

#print axioms store_back_reader
#print axioms store_fresh_reader
#print axioms reader_nativeStore_route

end Tile.Construction.Passes.Fan.StationCompose
