/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.StoreExcursionCompose

@[expose] public section


/-! The reader and store prefix meets the first excursion row at its actual
shared patched-DST sentinel. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.Station Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.StructuralReader Tile.Construction.Passes.Fan.ReaderJoint
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.ExcursionEntrance
open Tile.Construction.Passes.Fan.RouteComposition
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.StationCompose
open Tile.Construction.Passes.Fan.StoreExcursionCompose

private theorem mem_occupiedAfter_iff (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) (q : Position 3) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    rw [show occupiedAfter A (x :: xs) = occupiedAfter (insert x.1 A) xs by rfl]
    rw [ih]
    simp only [List.map_cons,List.mem_cons,Finset.mem_insert]
    tauto

private theorem back_in_store_prefix (p : Parity) (s : State) (b : Bool) :
    pos 2 (storedY (output s b).1) 1 ∈
      ((nativeStorePiece p s b).dropLast.map Prod.fst) := by
  rw [List.map_dropLast,Tile.Construction.Passes.Fan.Positions.nativeStore_positions]
  have h : ∀ (q : Parity) (c v : Bool),
      pos 2 (storedY v) 1 ∈
        (Tile.Construction.Passes.Fan.Positions.nativeStorePositions q c v).dropLast := by
    intro q c v
    cases q <;> cases c <;> cases v <;> decide
  exact h p b (output s b).1

private theorem entrance_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    (entryMove p s b).1 ∉ occupiedAfter (readerInitial b)
      (readerPiece p s b ++ (nativeStorePiece p s b).dropLast) := by
  rw [mem_occupiedAfter_iff,List.map_append]
  intro h
  rcases h with h | h
  · simp only [readerInitial,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with he | he
    · have hz := congrArg (fun q : Position 3 => q 2) he
      simp [entryMove,pos] at hz
    · have hz := congrArg (fun q : Position 3 => q 2) he
      cases b <;> simp [entryMove,pos] at hz
  · rcases List.mem_append.mp h with h | h
    · have hp : (readerPiece p s b).map Prod.fst =
          Tile.Construction.Passes.Fan.Positions.readerPositions b := rfl
      rw [hp] at h
      have hs : ∀ (c v : Bool),
          pos 2 (storedY v) (-1) ∉ Tile.Construction.Passes.Fan.Positions.readerPositions c := by
        intro c v
        cases c <;> cases v <;> decide
      exact hs b (output s b).1 h
    · rw [List.map_dropLast,Tile.Construction.Passes.Fan.Positions.nativeStore_positions] at h
      have hs : ∀ (q : Parity) (c v : Bool),
          pos 2 (storedY v) (-1) ∉
            (Tile.Construction.Passes.Fan.Positions.nativeStorePositions q c v).dropLast := by
        intro q c v
        cases q <;> cases c <;> cases v <;> decide
      exact hs p b (output s b).1 h

private theorem back_occupied_prefix (p : Parity) (s : State) (b : Bool) :
    pos 2 (storedY (output s b).1) 1 ∈ occupiedAfter (readerInitial b)
      (readerPiece p s b ++ (nativeStorePiece p s b).dropLast) := by
  rw [mem_occupiedAfter_iff,List.map_append]
  right
  apply List.mem_append_right
  exact back_in_store_prefix p s b

/-- Exact occupied-prefix check for the patched DST to excursion entrance. -/
theorem reader_store_excursion_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (occupiedAfter (readerInitial b)
        (readerPiece p s b ++ (nativeStorePiece p s b).dropLast))
      ⟨storeLast p s b,zm,entryMove p s b⟩ := by
  exact entry_localStep S hstock hpos p s b _
    (entrance_fresh_prefix p s b) (back_occupied_prefix p s b)

/-- The actual reader, native store, and first excursion vertex share one
patched-DST sentinel in source order. -/
theorem reader_store_entry_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ [entryMove p s b]) := by
  let pre := readerPiece p s b ++ (nativeStorePiece p s b).dropLast
  have hpre : RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (pre ++ [storeLast p s b]) := by
    have hh := reader_nativeStore_route S hstock hpos p s b
    rw [nativeStore_split] at hh
    simpa only [pre,List.append_assoc] using hh
  have hpost : RouteOK S (canonicalIndex S.tileSet)
      (occupiedAfter (readerInitial b) pre)
      [storeLast p s b,entryMove p s b] := by
    exact ⟨⟨zm,reader_store_excursion_localStep S hstock hpos p s b⟩,trivial⟩
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    pre (storeLast p s b) [entryMove p s b] hpre hpost
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ [entryMove p s b] =
      pre ++ storeLast p s b :: [entryMove p s b] := by
    rw [nativeStore_split]
    simp only [pre,List.append_assoc,List.singleton_append]
  rw [hshape]
  exact h

#print axioms reader_store_excursion_localStep
#print axioms reader_store_entry_route

end Tile.Construction.Passes.Fan.ReaderStoreExcursionCompose
