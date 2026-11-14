/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralExcursionCompose
public import Tile.Section4.U4.FanStructuralReturnRoute

@[expose] public section


/-! Native excursion-to-return source handoff. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReturnCompose

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStation Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReader Tile.Section4.U4.FanStructuralReaderJoint
open Tile.Section4.U4.FanStructuralReturn Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralExcursionEntrance
open Tile.Section4.U4.FanStructuralExcursionExit
open Tile.Section4.U4.FanStructuralExcursionRoute
open Tile.Section4.U4.FanStructuralReturnRoute
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralRouteComposition
open Tile.Section4.U4.FanStructuralExcursionCompose

private theorem first_crossesDown_false (p : Parity) (s : State) (b : Bool) :
    crossesDown p (output s b).1 (firstReturnIndex p s b) = false := by
  have h : ∀ (q : Parity) (w : Bool),
      crossesDown q w ⟨0,return_length_pos q w⟩ = false := by
    intro q w
    cases q <;> cases w <;> decide
  exact h p (output s b).1

/-- The native return starts with precisely the sentinel checked by the
excursion route. -/
theorem nativeReturn_head (p : Parity) (s : State) (b : Bool) :
    nativeReturnPiece p s b =
      (pos 3 (storedY (output s b).1) 0,
        changedReturnTile p s b (firstReturnIndex p s b)) ::
        (nativeReturnPiece p s b).drop 1 := by
  let first : PhysicalMove 3 Label :=
    (pos 3 (storedY (output s b).1) 0,
      changedReturnTile p s b (firstReturnIndex p s b))
  let n := (returnPoints p (output s b).1).length
  have hnn : List.finRange n ≠ [] := by
    have hp := return_length_pos p (output s b).1
    simp only [List.ne_nil_iff_length_pos,List.length_finRange]
    exact hp
  have hfin : List.finRange n = firstReturnIndex p s b :: (List.finRange n).drop 1 := by
    have hh : (List.finRange n).head hnn = firstReturnIndex p s b := by
      rw [List.head_eq_getElem]
      apply Fin.ext
      simp [firstReturnIndex]
    have hs := (List.cons_head_tail hnn).symm
    rw [hh] at hs
    simpa only [List.drop_one] using hs
  have hpath : nativeReturnPath p s b = first ::
      ((List.finRange n).drop 1).flatMap (expanded p s b) := by
    rw [nativePath_decomposition]
    change (List.finRange n).flatMap (expanded p s b) = _
    conv => lhs; rw [hfin]
    rw [List.flatMap_cons,expanded,first_crossesDown_false]
    simp only [Bool.false_eq_true,↓reduceIte,List.singleton_append]
    have hp := firstReturn_position p s b
    have hm : FanStructuralReturnInternal.move p s b (firstReturnIndex p s b) = first := by
      apply Prod.ext
      · exact hp
      · rfl
    rw [hm]
  have hh : nativeReturnPiece p s b = first ::
      (((List.finRange n).drop 1).flatMap (expanded p s b) ++
        ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q,t) =>
          (q,changedLoTile p s b q t))) := by
    unfold nativeReturnPiece
    rw [hpath]
    rfl
  rw [hh]
  rfl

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
  occupiedAfter (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b)

private theorem prefix_mem_iff (p : Parity) (s : State) (b : Bool) (q : Position 3) :
    q ∈ prefixOccupied p s b ↔
      q ∈ readerInitial b ∨ q ∈ FanStructuralPositions.readerPositions b ∨
        q ∈ FanStructuralPositions.nativeStorePositions p b (output s b).1 ∨
          q ∈ FanStructuralPositions.excursionPositions (output s b) := by
  simp only [prefixOccupied,mem_occupiedAfter_iff,List.map_append,List.mem_append]
  have hr : (readerPiece p s b).map Prod.fst = FanStructuralPositions.readerPositions b := rfl
  rw [hr,FanStructuralPositions.nativeStore_positions,
    FanStructuralPositions.excursion_positions]
  tauto

private theorem parent_in_excursion (w : Output) :
    FanStructuralReturnRoute.parent w.1 ∈ FanStructuralPositions.excursionPositions w := by
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem parent_in_prefix (p : Parity) (s : State) (b : Bool) :
    FanStructuralReturnRoute.parent (output s b).1 ∈ prefixOccupied p s b := by
  rw [prefix_mem_iff]
  exact Or.inr (Or.inr (Or.inr (parent_in_excursion (output s b))))

private theorem initial_return_disjoint (p : Parity) (b w : Bool) :
    ∀ q ∈ FanStructuralPositions.nativeReturnPositions p w,
      q ∉ readerInitial b := by
  have h : (FanStructuralPositions.nativeReturnPositions p w).all
      (fun q => decide (q ∉ readerInitial b)) = true := by
    cases p <;> cases b <;> cases w <;> decide +kernel
  intro q hq
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h q hq

private theorem return_fresh_prefix (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeReturnPiece p s b, m.1 ∉ prefixOccupied p s b := by
  intro m hm hp
  have hpos : m.1 ∈ FanStructuralPositions.nativeReturnPositions p (output s b).1 := by
    rw [← FanStructuralPositions.nativeReturn_positions]
    exact List.mem_map_of_mem hm
  rw [prefix_mem_iff] at hp
  rcases hp with hi | hp
  · exact initial_return_disjoint p b (output s b).1 m.1 hpos hi
  · rcases hp with hr | hp
    · exact (List.disjoint_left.mp (FanStructuralPositions.readerReturnDisjoint p b (output s b))) hr hpos
    · rcases hp with hs | he
      · exact (List.disjoint_left.mp (FanStructuralPositions.storeReturnDisjoint p b (output s b))) hs hpos
      · exact (List.disjoint_left.mp (FanStructuralPositions.excursionReturnDisjoint p (output s b))) he hpos

/-- The source reader, store, excursion, and native return form one route. -/
theorem reader_store_excursion_return_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (readerInitial b)
      (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        nativeReturnPiece p s b) := by
  let first : PhysicalMove 3 Label :=
    (pos 3 (storedY (output s b).1) 0,
      changedReturnTile p s b (firstReturnIndex p s b))
  have hpre := reader_store_excursion_route S hstock hpos p s b
  have hbase := nativeReturnPiece_route S hstock hpos p s b
  have hext := route_addOccupied S (canonicalIndex S.tileSet)
    {FanStructuralReturnRoute.parent (output s b).1} (prefixOccupied p s b)
    (nativeReturnPiece p s b) hbase (return_fresh_prefix p s b)
  have hsub : {FanStructuralReturnRoute.parent (output s b).1} ⊆ prefixOccupied p s b := by
    exact Finset.singleton_subset_iff.mpr (parent_in_prefix p s b)
  rw [Finset.union_eq_right.mpr hsub] at hext
  rw [nativeReturn_head] at hext
  have h := route_splice S (canonicalIndex S.tileSet) (readerInitial b)
    (readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b)
    first ((nativeReturnPiece p s b).drop 1)
    (by simpa only [first,List.append_assoc] using hpre)
    (by simpa only [prefixOccupied,first,List.append_assoc] using hext)
  have hshape : readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
      nativeReturnPiece p s b =
      readerPiece p s b ++ nativeStorePiece p s b ++ excursionPiece p s b ++
        first :: (nativeReturnPiece p s b).drop 1 := by
    conv => lhs; rw [nativeReturn_head]
  rw [hshape]
  simpa only [List.append_assoc] using h

#print axioms nativeReturn_head
#print axioms reader_store_excursion_return_route

end Tile.Section4.U4.FanStructuralReturnCompose
