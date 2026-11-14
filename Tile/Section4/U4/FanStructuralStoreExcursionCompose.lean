/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralStationCompose
public import Tile.Section4.U4.FanStructuralExcursionEntrance
public import Tile.Section4.U4.FanStructuralExcursionRoute

@[expose] public section


/-! Source-order store to excursion seam for the native FAN station. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralStoreExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStation Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStoreRoute
open Tile.Section4.U4.FanStructuralExcursionEntrance
open Tile.Section4.U4.FanStructuralRouteComposition
open Tile.Section4.U4.FanStructuralCanonicalInventory

private theorem terminal_split (p : Parity) (s : State) (b : Bool) :
    terminalMoves p s b = (terminalMoves p s b).dropLast ++ [storeLast p s b] := by
  rw [terminal_decomposition]
  cases p <;> rfl

/-- The source's final patched DST occurs once, at the end of the native store. -/
theorem nativeStore_split (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b =
      (nativeStorePiece p s b).dropLast ++ [storeLast p s b] := by
  let pre := startMoves p s b ++
    (List.finRange (northRunCount b (output s b).1)).map
      (FanStructuralNorthRunReceivers.nativeRunMove p s b) ++
    storeBridge p s b :: (terminalMoves p s b).dropLast
  have hshape : nativeStorePiece p s b = pre ++ [storeLast p s b] := by
    rw [nativeStore_decomposition,terminal_split]
    simp only [pre,List.append_assoc,List.cons_append]
  rw [hshape]
  simp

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

private theorem store_back_occupied (p : Parity) (s : State) (b : Bool) :
    pos 2 (storedY (output s b).1) 1 ∈
      occupiedAfter {pos 1 (sourceStartY b) 0} (nativeStorePiece p s b) := by
  rw [mem_occupiedAfter_iff, FanStructuralPositions.nativeStore_positions]
  right
  have h : ∀ (p : Parity) (b w : Bool),
      pos 2 (storedY w) 1 ∈ FanStructuralPositions.nativeStorePositions p b w := by
    intro q c v
    cases q <;> cases c <;> cases v <;> decide
  exact h p b (output s b).1

private theorem excursion_entry_fresh_store (p : Parity) (s : State) (b : Bool) :
    (entryMove p s b).1 ∉
      occupiedAfter {pos 1 (sourceStartY b) 0} (nativeStorePiece p s b) := by
  rw [mem_occupiedAfter_iff, FanStructuralPositions.nativeStore_positions]
  intro h
  rcases h with h | h
  · simp [entryMove,pos,sourceStartY,storedY] at h
  · have hs : ∀ (p : Parity) (b w : Bool),
        pos 2 (storedY w) (-1) ∉ FanStructuralPositions.nativeStorePositions p b w := by
      intro q c v
      cases q <;> cases c <;> cases v <;> decide
    exact hs p b (output s b).1 h

/-- The actual store prefix satisfies the entrance row's carried-back guard. -/
theorem store_excursion_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (occupiedAfter {pos 1 (sourceStartY b) 0} (nativeStorePiece p s b))
      ⟨storeLast p s b,zm,entryMove p s b⟩ := by
  exact entry_localStep S hstock hpos p s b _
    (excursion_entry_fresh_store p s b) (store_back_occupied p s b)

#print axioms terminal_split
#print axioms nativeStore_split
#print axioms store_excursion_localStep

end Tile.Section4.U4.FanStructuralStoreExcursionCompose
