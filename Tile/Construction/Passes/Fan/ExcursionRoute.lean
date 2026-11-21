/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ExcursionExit
public import Tile.Construction.Passes.Fan.Driver
public import Tile.Construction.Passes.Fan.Positions

@[expose] public section


/-! Sentinel-aware excursion RouteOK. The route checks its final edge into
the native return entry; the return entry is not placed by this component. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ExcursionRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralGuide (toward)
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.ExcursionExit
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- The sentinel position is the actual shifted first return vertex. -/
theorem firstReturn_position (p : Parity) (s : State) (b : Bool) :
    (let a := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p (output s b).1
        (firstReturnIndex p s b)
     northShift (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY (output s b).1)
       (pos a.1 a.2.1 a.2.2)) = pos 3 (storedY (output s b).1) 0 := by
  have h : ∀ (q : Parity) (w : Bool)
      (h : 0 < (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints q w).length),
      (let a := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint q w ⟨0,h⟩
       northShift (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w)
         (pos a.1 a.2.1 a.2.2)) = pos 3 (storedY w) 0 := by
    decide
  exact h p (output s b).1 _

/-- The checked sentinel is a move of the original native return piece. -/
theorem firstReturn_mem_native (p : Parity) (s : State) (b : Bool) :
    (pos 3 (storedY (output s b).1) 0,changedReturnTile p s b (firstReturnIndex p s b)) ∈
      nativeReturnPiece p s b := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨firstReturnIndex p s b,by simp,?_⟩
  split_ifs <;> simp [firstReturn_position]

/-- Source excursion positions followed by the return-entry sentinel. -/
def atPos (w : Output) (n : Nat) : Position 3 :=
  if h : n < (excursionPoints w).length then
    let a := excursionPoint w ⟨n,h⟩
    pos a.1 a.2.1 a.2.2
  else pos 3 (storedY w.1) 0

def move (p : Parity) (s : State) (b : Bool) (n : Nat) : PhysicalMove 3 Label :=
  (atPos (output s b) n,
    if h : n < (excursionPoints (output s b)).length then
      excursionTile p s b ⟨n,h⟩
    else changedReturnTile p s b (firstReturnIndex p s b))

/-- Only the native store endpoint and prior excursion vertices are occupied. -/
def occupied (w : Output) (n : Nat) : Finset (Position 3) :=
  insert (pos 2 (storedY w.1) 0) ((Finset.range n).image (atPos w))

private theorem next_position (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (successor w i)) = atPos w (i.val + 1) := by
  decide +revert

private theorem atPos_injective (w : Output) (i j : Fin (excursionPoints w).length)
    (he : atPos w i.val = atPos w j.val) : i.val = j.val := by
  have hn := Tile.Construction.Passes.Fan.Positions.excursionPositions_nodup w
  have hi : i.val < (Tile.Construction.Passes.Fan.Positions.excursionPositions w).length := by
    simpa [Tile.Construction.Passes.Fan.Positions.excursionPositions] using i.isLt
  have hj : j.val < (Tile.Construction.Passes.Fan.Positions.excursionPositions w).length := by
    simpa [Tile.Construction.Passes.Fan.Positions.excursionPositions] using j.isLt
  apply (List.Nodup.getElem_inj_iff hn (i := i.val) (hi := hi)
    (j := j.val) (hj := hj)).1
  simpa [Tile.Construction.Passes.Fan.Positions.excursionPositions,atPos,i.isLt,j.isLt] using he

private theorem next_not_parent (w : Output) (i : Fin (excursionPoints w).length) :
    atPos w (i.val + 1) ≠ pos 2 (storedY w.1) 0 := by
  decide +revert

private theorem interior_not_sentinel (w : Output) (i : Fin (excursionPoints w).length) :
    atPos w i.val ≠ pos 3 (storedY w.1) 0 := by
  decide +revert

private theorem next_vacant (w : Output) (i : Fin (excursionPoints w).length) :
    atPos w (i.val + 1) ∉ occupied w i.val := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact next_not_parent w i he
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    have hj' : j < i.val := Finset.mem_range.mp hj
    have hjb : j < (excursionPoints w).length := by omega
    by_cases hn : i.val + 1 < (excursionPoints w).length
    · have hidx := atPos_injective w ⟨j,hjb⟩ ⟨i.val + 1,hn⟩ he
      simp only [Fin.val_mk] at hidx
      omega
    · have hs : atPos w (i.val + 1) = pos 3 (storedY w.1) 0 := by simp [atPos,hn]
      rw [hs] at he
      exact interior_not_sentinel w ⟨j,hjb⟩ he

private theorem previous_position (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (predecessor w i)) =
      if i.val = 0 then pos 2 (storedY w.1) 0 else atPos w (i.val - 1) := by
  by_cases hz : i.val = 0
  · rcases i with ⟨n,hn⟩
    simp only [Fin.val_mk] at hz
    subst n
    rcases w with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +revert
  · simp only [hz,↓reduceIte]
    let j : Fin (excursionPoints w).length := ⟨i.val - 1,by omega⟩
    have hji : j.val + 1 = i.val := by dsimp [j]; omega
    have hbound : j.val + 1 < (excursionPoints w).length := by omega
    have hidx : (⟨j.val + 1,hbound⟩ : Fin (excursionPoints w).length) = i := Fin.ext hji
    have hn := next_position w j
    rw [hji] at hn
    have hd := Tile.Construction.Passes.Fan.ExcursionReceivers.adjacent_opposite w j hbound
    rw [hidx] at hd
    rw [← hd,← hn,nbr_nbr_opposite]

private theorem previous_occupied (w : Output) (i : Fin (excursionPoints w).length) :
    nbr (atPos w i.val) (toward (excursionPoint w i) (predecessor w i)) ∈ occupied w i.val := by
  rw [previous_position]
  by_cases hz : i.val = 0
  · simp [hz,occupied]
  · simp only [hz,↓reduceIte]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i.val - 1,by simp only [Finset.mem_range]; omega,rfl⟩

theorem occupied_succ (w : Output) (n : Nat) :
    occupied w (n + 1) = insert (atPos w n) (occupied w n) := by
  have hr : Finset.range (n + 1) = insert n (Finset.range n) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_insert]
    omega
  simp [occupied,hr,Finset.insert_comm]

/-- The source coordinates discharge the vacancy and predecessor blockers
for every excursion step, including the return-entry sentinel. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied (output s b) i.val)
      ⟨move p s b i.val,toward (excursionPoint (output s b) i) (successor (output s b) i),
        move p s b (i.val + 1)⟩ := by
  have h := localStep_all S hstock hpos p s b i
    (atPos (output s b) i.val) (occupied (output s b) i.val)
    (by rw [next_position]; exact next_vacant _ i)
    (previous_occupied _ i)
  simpa only [move,nextTile,dif_pos i.isLt,next_position] using h

/-- Bounded suffix induction retains the final handoff as a checked sentinel. -/
theorem range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (n k : Nat) (hbound : k + n ≤ (excursionPoints (output s b)).length + 1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied (output s b) k)
      ((List.range' k n).map (move p s b)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) (occupied (output s b) k)
        ⟨move p s b k,out,move p s b (k + 1)⟩) ∧ _
      constructor
      · have hk : k < (excursionPoints (output s b)).length := by omega
        exact ⟨_,source_localStep S hstock hpos p s b ⟨k,hk⟩⟩
      · have hb : k + 1 + (n + 1) ≤ (excursionPoints (output s b)).length + 1 := by omega
        have h := ih (k + 1) hb
        simpa only [occupied_succ,List.range'_succ,List.map_cons,move] using h

/-- Complete excursion route with its native return-entry sentinel checked. -/
theorem excursionPiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 2 (storedY (output s b).1) 0}
      (excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,changedReturnTile p s b (firstReturnIndex p s b))]) := by
  let len := (excursionPoints (output s b)).length
  have h := range_route S hstock hpos p s b (len + 1) 0 (by omega)
  have heq : (List.range' 0 (len + 1)).map (move p s b) =
      excursionPiece p s b ++
        [(pos 3 (storedY (output s b).1) 0,changedReturnTile p s b (firstReturnIndex p s b))] := by
    apply List.ext_getElem
    · simp [excursionPiece,len]
    · intro i h₁ h₂
      by_cases hi : i < len
      · simp [List.getElem_append,excursionPiece,move,atPos,hi,len] at *
      · have he : i = len := by simp at h₁; omega
        subst i
        simp [List.getElem_append,excursionPiece,move,atPos,len]
  simpa only [heq,occupied,Finset.range_zero,Finset.image_empty,Finset.insert_empty] using h

#print axioms firstReturn_mem_native
#print axioms source_localStep
#print axioms excursionPiece_route
end Tile.Construction.Passes.Fan.ExcursionRoute
