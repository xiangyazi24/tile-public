/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReaderStoreExcursionCompose
public import Tile.Section4.U4.FanStructuralExcursionRoute

@[expose] public section


/-! The actual reader/store prefix carries into the native excursion route. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralExcursionCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralReader Tile.Section4.U4.FanStructuralReaderJoint
open Tile.Section4.U4.FanStructuralStation Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralExcursionEntrance
open Tile.Section4.U4.FanStructuralExcursionExit
open Tile.Section4.U4.FanStructuralExcursionRoute
open Tile.Section4.U4.FanStructuralRouteComposition
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralReaderStoreExcursionCompose
open Tile.Section4.U4.FanStructuralStoreExcursionCompose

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

private def prefixOccupied (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  occupiedAfter (readerInitial b) (readerPiece p s b ++ nativeStorePiece p s b)

private theorem prefix_mem_iff (p : Parity) (s : State) (b : Bool) (q : Position 3) :
    q ∈ prefixOccupied p s b ↔
      q ∈ readerInitial b ∨ q ∈ FanStructuralPositions.readerPositions b ∨
        q ∈ FanStructuralPositions.nativeStorePositions p b (output s b).1 := by
  simp only [prefixOccupied,mem_occupiedAfter_iff,List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst = FanStructuralPositions.readerPositions b := rfl
  rw [hr,FanStructuralPositions.nativeStore_positions]

private theorem excursion_negative (w : Output) :
    ∀ q ∈ FanStructuralPositions.excursionPositions w, q 2 < 0 := by
  have h : (FanStructuralPositions.excursionPositions w).all
      (fun q => decide (q 2 < 0)) = true := by
    rcases w with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

private theorem initial_nonnegative (b : Bool) (q : Position 3)
    (hq : q ∈ readerInitial b) : 0 ≤ q 2 := by
  cases b <;> simp [readerInitial,pos] at hq
  all_goals rcases hq with h | h <;> subst q <;> decide

private theorem initial_ne_return (b w : Bool) :
    pos 3 (storedY w) 0 ∉ readerInitial b := by
  cases b <;> cases w <;> decide

private theorem firstReturn_mem_positions (p : Parity) (s : State) (b : Bool) :
    pos 3 (storedY (output s b).1) 0 ∈
      FanStructuralPositions.nativeReturnPositions p (output s b).1 := by
  have hm := firstReturn_mem_native p s b
  have hp := List.mem_map_of_mem (f := Prod.fst) hm
  rw [FanStructuralPositions.nativeReturn_positions] at hp
  exact hp

private theorem excursion_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ excursionPiece p s b ++
      [(pos 3 (storedY (output s b).1) 0,
        changedReturnTile p s b (firstReturnIndex p s b))],
      m.1 ∉ prefixOccupied p s b := by
  intro m hm hp
  rw [prefix_mem_iff] at hp
  rcases List.mem_append.mp hm with he | hr
  · have hepos : m.1 ∈ FanStructuralPositions.excursionPositions (output s b) := by
      rw [← FanStructuralPositions.excursion_positions]
      exact List.mem_map_of_mem he
    rcases hp with hi | hp
    · have hn := excursion_negative (output s b) m.1 hepos
      have hnn := initial_nonnegative b m.1 hi
      omega
    · rcases hp with hp | hp
      · exact (List.disjoint_left.mp (FanStructuralPositions.readerExcursionDisjoint p b (output s b))) hp hepos
      · exact (List.disjoint_left.mp (FanStructuralPositions.storeExcursionDisjoint p b (output s b))) hp hepos
  · simp only [List.mem_singleton] at hr
    subst m
    rcases hp with hi | hp
    · exact initial_ne_return b (output s b).1 hi
    · rcases hp with hp | hp
      · exact (List.disjoint_left.mp (FanStructuralPositions.readerReturnDisjoint p b (output s b)))
          hp (firstReturn_mem_positions p s b)
      · exact (List.disjoint_left.mp (FanStructuralPositions.storeReturnDisjoint p b (output s b)))
          hp (firstReturn_mem_positions p s b)

private theorem storeLast_mem_prefix (p : Parity) (s : State) (b : Bool) :
    (storeLast p s b).1 ∈ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  right
  right
  rw [← FanStructuralPositions.nativeStore_positions]
  apply List.mem_map_of_mem
  have h := nativeStore_split p s b
  rw [h]
  simp

private theorem storeLast_position (p : Parity) (s : State) (b : Bool) :
    (storeLast p s b).1 = pos 2 (storedY (output s b).1) 0 := by
  cases p <;> simp [storeLast,FanStructuralTerminalTailReceivers.nextMove,
    FanStructuralTerminalTailReceivers.rawNextMove,FanStructuralTerminalTailReceivers.count,
    changedStoreTile,storeX,pos,northShift]
  all_goals cases (output s b).1 <;> rfl

/-- Source-order reader, native store, excursion, and first return sentinel. -/
theorem reader_store_excursion_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,
          changedReturnTile p s b (firstReturnIndex p s b))]) := by
  let sentinel := entryMove p s b
  let returnSentinel : PhysicalMove 3 Label :=
    (pos 3 (storedY (output s b).1) 0,
      changedReturnTile p s b (firstReturnIndex p s b))
  have hpre := reader_store_entry_route S hstock hpos p s b
  have hbase := excursionPiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {pos 2 (storedY (output s b).1) 0} (prefixOccupied p s b)
    (excursionPiece p s b ++ [returnSentinel]) hbase
    (by simpa only [returnSentinel] using excursion_fresh_prefix p s b)
  have hsub : {pos 2 (storedY (output s b).1) 0} ⊆ prefixOccupied p s b := by
    have hm := storeLast_mem_prefix p s b
    rw [storeLast_position] at hm
    exact Finset.singleton_subset_iff.mpr hm
  rw [Finset.union_eq_right.mpr hsub] at hext
  have hentry : excursionPiece p s b = sentinel :: (excursionPiece p s b).drop 1 := by
    have hn : 0 < (excursionPiece p s b).length := by
      simpa only [excursionPiece,List.length_map,List.length_finRange] using
        length_pos (output s b)
    have hh : (excursionPiece p s b)[0] = sentinel := by
      simp only [excursionPiece,List.getElem_map,List.getElem_finRange]
      change (pos (excursionPoint (output s b) (firstIndex (output s b))).1
        (excursionPoint (output s b) (firstIndex (output s b))).2.1
        (excursionPoint (output s b) (firstIndex (output s b))).2.2,
        excursionTile p s b (firstIndex (output s b))) = sentinel
      rw [first_point]
      rfl
    cases hl : excursionPiece p s b with
    | nil => simp [hl] at hn
    | cons x xs =>
      have hx : x = sentinel := by simpa [hl] using hh
      subst x
      simp
  rw [hentry] at hext
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b) sentinel
    ((excursionPiece p s b).drop 1 ++ [returnSentinel])
    (by simpa only [sentinel] using hpre)
    (by simpa only [prefixOccupied,sentinel,List.cons_append,List.append_assoc] using hext)
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      [(pos 3 (storedY (output s b).1) 0,
        changedReturnTile p s b (firstReturnIndex p s b))] =
      readerPiece p s b ++
        (nativeStorePiece p s b ++ sentinel ::
          ((excursionPiece p s b).drop 1 ++ [returnSentinel])) := by
    conv => lhs; rw [hentry]
    simp only [returnSentinel,List.append_assoc,List.cons_append]
  rw [hshape]
  exact h

#print axioms reader_store_excursion_route

end Tile.Section4.U4.FanStructuralExcursionCompose
