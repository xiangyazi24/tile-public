/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReturnLoEntry
public import Tile.Construction.Passes.Fan.RouteComposition

@[expose] public section


/-! Whole native return route by source-index induction. The occupied prefix
contains the actual excursion endpoint and each earlier translated row plus
its optional bridge. Coordinate obligations use only parity/write/index;
all tile and label obligations use the structural receiver contracts. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.ReturnRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralReturn Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

/-- Source coordinate after north17 translation. -/
def atPos (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) : Position 3 :=
  let a := returnPoint p w i
  northShift (sourceStoreY w) (pos a.1 a.2.1 a.2.2)

/-- The optional inserted return-bridge coordinate. -/
def bridgePos (p : Parity) (w : Bool) : Position 3 :=
  pos (if p then 5 else 3) (sourceStoreY w) 3

/-- Actual excursion endpoint immediately below the first native return tile. -/
def parent (w : Bool) : Position 3 := pos 3 (storedY w) (-1)

/-- Coordinates placed by one original source row and its optional insertion. -/
def footprint (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) : Finset (Position 3) :=
  if crossesDown p w i then {atPos p w i,bridgePos p w} else {atPos p w i}

/-- Occupancy before source row k, with every earlier native insertion included. -/
def occupied (p : Parity) (w : Bool) (k : Nat) : Finset (Position 3) :=
  insert (parent w) ((Finset.univ.filter fun i : Fin (returnPoints p w).length => i.val < k).biUnion
    (footprint p w))

/-- A source row consumes exactly its own native footprint. -/
theorem occupied_succ (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    occupied p w (i.val+1) = if crossesDown p w i then
      insert (bridgePos p w) (insert (atPos p w i) (occupied p w i.val))
    else insert (atPos p w i) (occupied p w i.val) := by
  have hfilter : (Finset.univ.filter fun j : Fin (returnPoints p w).length => j.val < i.val+1) =
      insert i (Finset.univ.filter fun j : Fin (returnPoints p w).length => j.val < i.val) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
    omega
  simp only [occupied,hfilter,Finset.biUnion_insert]
  cases hc : crossesDown p w i <;>
    simp [footprint,hc,Finset.insert_union,Finset.insert_comm]

/-- Empty source prefix retains only the excursion endpoint. -/
theorem occupied_zero (p : Parity) (w : Bool) : occupied p w 0 = {parent w} := by
  simp [occupied]

/-- The actual input neighbour is already placed in every source prefix. -/
theorem input_occupied (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    nbr (atPos p w i) (Tile.Construction.Passes.Fan.ReturnInternal.back p w i) ∈
        occupied p w i.val := by
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  cases p <;> cases w <;> decide +revert

/-- The next original return row is fresh before its producer is consumed. -/
theorem next_fresh (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) :
    atPos p w ⟨i.val+1,hi⟩ ∉ occupied p w i.val := by
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  cases p <;> cases w <;> decide +revert

/-- The inserted bridge is fresh at the uniquely marked producer. -/
theorem bridge_fresh (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) : bridgePos p w ∉ occupied p w i.val := by
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  cases p <;> cases w <;> decide +revert

/-- The source successor is fresh after consuming the crossing producer. -/
theorem bridge_next_fresh (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hi : i.val+1 < (returnPoints p w).length) (hc : crossesDown p w i = true) :
    atPos p w ⟨i.val+1,hi⟩ ∉ insert (atPos p w i) (occupied p w i.val) := by
  have hn : atPos p w ⟨i.val+1,hi⟩ ≠ atPos p w i := by
    cases p <;> cases w <;> decide +revert
  simpa only [Finset.mem_insert,not_or] using And.intro hn (next_fresh p w i hi)

/-- The crossing-specific source input blocker is in the earlier native prefix. -/
theorem bridge_input_occupied (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    nbr (atPos p w i) (Tile.Construction.Passes.Fan.ReturnBridge.crossingBack p w) ∈
        occupied p w i.val := by
  have hb : Tile.Construction.Passes.Fan.ReturnBridge.crossingBack p w =
      Tile.Construction.Passes.Fan.ReturnInternal.back p w i := by
    cases p <;> cases w <;> decide +revert
  rw [hb]
  exact input_occupied p w i

/-- Native source rows stay west of the first Lo column. -/
theorem atPos_x_lt (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    atPos p w i 0 < (if p then 7 else 5) := by
  cases p <;> cases w <;> decide +revert

/-- Every Lo target lies strictly beyond the complete source return path. -/
theorem lo_fresh (p : Parity) (w : Bool) (k : Fin (Tile.Construction.Passes.Fan.ReturnLo.count p)) :
    pos ((if p then 7 else 5)+(k.val : Int)) 1 0 ∉ occupied p w (returnPoints p w).length := by
  intro hm
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion] at hm
  rcases hm with he | ⟨i,_,hm⟩
  · have hx := congrFun he 0
    cases p <;> simp [parent,pos] at hx <;> omega
  · have hx := atPos_x_lt p w i
    cases hc : crossesDown p w i <;> simp [footprint,hc] at hm
    · have he := congrFun hm 0
      simp [pos] at he
      omega
    · rcases hm with he | he
      · have he := congrFun he 0
        simp [pos] at he
        omega
      · have he := congrFun he 0
        cases p <;> simp [bridgePos,pos] at he <;> omega

/-- Every earlier source row occurs in its native footprint. -/
theorem atPos_mem_occupied (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) (k : Nat) (hi : i.val < k) :
    atPos p w i ∈ occupied p w k := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨i,by simp [hi],?_⟩
  cases hc : crossesDown p w i <;> simp [footprint,hc]

/-- The last original return row is present before the Lo suffix begins. -/
theorem lo_parent_occupied (p : Parity) (w : Bool) :
    pos (if p then 6 else 4) 1 0 ∈ occupied p w (returnPoints p w).length := by
  have he : atPos p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w) =
      pos (if p then 6 else 4) 1 0 := by
    cases p <;> cases w <;> decide
  rw [← he]
  exact atPos_mem_occupied p w _ _ (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).isLt

/-- Extending the source index only adds occupied native footprints. -/
theorem occupied_mono (p : Parity) (w : Bool) {j k : Nat} (hjk : j ≤ k) :
    occupied p w j ⊆ occupied p w k := by
  intro a ha
  simp only [occupied,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and] at ha ⊢
  rcases ha with h | ⟨i,hi,ha⟩
  · exact Or.inl h
  · exact Or.inr ⟨i,by omega,ha⟩

/-- Lo0 is fresh even before its final return producer is consumed. -/
theorem first_lo_fresh (p : Parity) (w : Bool) :
    pos (if p then 7 else 5) 1 0 ∉
        occupied p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).val := by
  have h := lo_fresh p w ⟨0,by cases p <;> decide⟩
  simp only [Nat.cast_zero,add_zero] at h
  exact fun hm => h (occupied_mono p w
    (Nat.le_of_lt (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).isLt) hm)

/-- The final return row's west input has already been placed. -/
theorem last_input_occupied (p : Parity) (w : Bool) :
    nbr (atPos p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w)) xm ∈
      occupied p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w).val := by
  have hb : Tile.Construction.Passes.Fan.ReturnInternal.back p w
      (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p w) = xm := by
    cases p <;> cases w <;> decide
  simpa only [hb] using input_occupied p w (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p
      w)

/-- Native source expansion retains the translated row before its optional bridge. -/
def expanded (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) : List (PhysicalMove 3 Label) :=
  if crossesDown p (output s b).1 i then
    [Tile.Construction.Passes.Fan.ReturnInternal.move p s b i,returnBridge p s b]
  else [Tile.Construction.Passes.Fan.ReturnInternal.move p s b i]

/-- Exact original flatMap grammar, with no route reconstruction or table adapter. -/
theorem nativePath_decomposition (p : Parity) (s : State) (b : Bool) :
    nativeReturnPath p s b =
      (List.finRange (returnPoints p (output s b).1).length).flatMap (expanded p s b) := rfl

/-- Dropping an indexed prefix exposes exactly the next original source row. -/
theorem drop_cons_at {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    xs.drop k = xs[k] :: xs.drop (k+1) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => simpa using ih k (by simpa using hk)

/-- Each source expansion begins with the original translated row. -/
theorem expanded_head (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    expanded p s b i = Tile.Construction.Passes.Fan.ReturnInternal.move p s b i ::
      (if crossesDown p (output s b).1 i then [returnBridge p s b] else []) := by
  cases hc : crossesDown p (output s b).1 i <;> simp [expanded,hc]

/-- The checked Lo suffix accepts the entire native-path prefix as occupied context. -/
theorem lo_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (occupied p (output s b).1 (returnPoints p (output s b).1).length)
      ((List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
        (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))) := by
  have hr := Tile.Construction.Passes.Fan.RouteComposition.route_addOccupied S
      (canonicalIndex S.tileSet)
    {pos (if p then 6 else 4) 1 0}
    (occupied p (output s b).1 (returnPoints p (output s b).1).length) _
    (Tile.Construction.Passes.Fan.ReturnLoRoute.suffix_route S hstock hpos p s b) (by
      intro m hm
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
      exact lo_fresh p (output s b).1 ⟨k,List.mem_range.mp hk⟩)
  have hu : {pos (if p then 6 else 4) 1 0} ∪
      occupied p (output s b).1 (returnPoints p (output s b).1).length =
      occupied p (output s b).1 (returnPoints p (output s b).1).length := by
    simp [Finset.singleton_union,lo_parent_occupied]
  simpa only [hu] using hr

/-- One original source row expands into one edge or the checked crossing pair,
ending at the shared successor sentinel. -/
theorem expanded_step (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length)
    (hi : i.val+1 < (returnPoints p (output s b).1).length) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p (output s b).1 i.val)
      (expanded p s b i ++ [Tile.Construction.Passes.Fan.ReturnInternal.move p s b
          ⟨i.val+1,hi⟩]) := by
  cases hc : crossesDown p (output s b).1 i with
  | false =>
    simp only [expanded,hc,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
    exact ⟨⟨Tile.Construction.Passes.Fan.ReturnInternal.out p s b i,
      Tile.Construction.Passes.Fan.ReturnInternal.localStep S hstock hpos p s b i hi hc _
        (next_fresh p (output s b).1 i hi) (input_occupied p (output s b).1 i)⟩,trivial⟩
  | true =>
    have he := (Tile.Construction.Passes.Fan.ReturnBridgeReceivers.crossesDown_iff p (output s b).1
        i).mp hc
    subst i
    simpa only [expanded,hc,↓reduceIte,List.cons_append,List.nil_append,
      Tile.Construction.Passes.Fan.ReturnBridge.currentMove,
          Tile.Construction.Passes.Fan.ReturnBridge.nextMove] using
      Tile.Construction.Passes.Fan.ReturnBridge.crossing_route S hstock hpos p s b _
        (bridge_fresh p (output s b).1 _ hc)
        (bridge_next_fresh p (output s b).1 _ hi hc)
        (bridge_input_occupied p (output s b).1 _ hc)

/-- Consuming one native expansion gives precisely the next source-index cut. -/
theorem expanded_occupied (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    Tile.Construction.Passes.Fan.RouteComposition.occupiedAfter (occupied p (output s b).1 i.val)
      (expanded p s b i) = occupied p (output s b).1 (i.val+1) := by
  rw [occupied_succ]
  cases hc : crossesDown p (output s b).1 i <;>
    simp [expanded,hc,Tile.Construction.Passes.Fan.RouteComposition.occupiedAfter,
      Tile.Construction.Passes.Fan.ReturnInternal.move,atPos,bridgePos,returnBridge]

/-- The remaining expanded source path starts at its indexed native row. -/
theorem tail_head (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    ((List.finRange (returnPoints p (output s b).1).length).drop i.val).flatMap
        (expanded p s b) = expanded p s b i ++
      ((List.finRange (returnPoints p (output s b).1).length).drop (i.val+1)).flatMap
        (expanded p s b) := by
  rw [drop_cons_at _ i.val (by simpa using i.isLt)]
  simp

/-- Lo0 is the sentinel shared by the final original row and the Lo suffix. -/
theorem lo_head (p : Parity) (q : State) :
    (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
        (Tile.Construction.Passes.Fan.ReturnLo.loMove p q) =
      Tile.Construction.Passes.Fan.ReturnLo.loMove p q 0 ::
        (List.range' 1 (Tile.Construction.Passes.Fan.ReturnLo.count p - 1)).map
          (Tile.Construction.Passes.Fan.ReturnLo.loMove p q) := by
  cases p <;> rfl

/-- The last source expansion is a singleton and joins the already checked Lo suffix. -/
theorem last_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (occupied p (output s b).1 (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p
          (output s b).1).val)
      (expanded p s b (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1) ++
        (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
          (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))) := by
  have hc : crossesDown p (output s b).1
      (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1) = false := by
    generalize (output s b).1 = w
    cases p <;> cases w <;> decide
  have hlen : (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1).val+1 =
      (returnPoints p (output s b).1).length := by
    have := (Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1).isLt
    simp only [Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex] at *
    omega
  rw [expanded,hc]
  simp only [Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append]
  rw [lo_head]
  refine ⟨⟨xp,Tile.Construction.Passes.Fan.ReturnLoEntry.localStep S hstock hpos p s b _
    (by simpa [Tile.Construction.Passes.Fan.ReturnLo.loMove] using first_lo_fresh p (output s b).1)
    (last_input_occupied p (output s b).1)⟩,?_⟩
  have hr := lo_route S hstock hpos p s b
  rw [← hlen,occupied_succ,hc] at hr
  simpa only [Bool.false_eq_true,↓reduceIte,lo_head,
      Tile.Construction.Passes.Fan.ReturnInternal.move,atPos] using hr

/-- Source-index induction threads the exact native footprint through the return
path, including each inserted crossing bridge and the final Lo suffix. -/
theorem suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (n k : Nat)
    (hkn : k+n = (returnPoints p (output s b).1).length) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p (output s b).1 k)
      (((List.finRange (returnPoints p (output s b).1).length).drop k).flatMap
        (expanded p s b) ++ (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
          (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))) := by
  induction n generalizing k with
  | zero =>
    have hk : k = (returnPoints p (output s b).1).length := by omega
    subst k
    have hd : (List.finRange (returnPoints p (output s b).1).length).drop
        (returnPoints p (output s b).1).length = [] :=
      List.drop_eq_nil_iff.mpr (by simp)
    simpa only [hd,List.flatMap_nil,List.nil_append] using lo_route S hstock hpos p s b
  | succ n ih =>
    let i : Fin (returnPoints p (output s b).1).length := ⟨k,by omega⟩
    cases n with
    | zero =>
      have he : i = Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex p (output s b).1 := by
        apply Fin.ext
        simp only [i,Tile.Construction.Passes.Fan.ReturnLoEntry.lastIndex]
        omega
      have hd : (List.finRange (returnPoints p (output s b).1).length).drop (i.val+1) = [] := by
        apply List.drop_eq_nil_iff.mpr
        simp only [List.length_finRange]
        dsimp [i]
        omega
      change RouteOK S _ (occupied p (output s b).1 i.val) _
      rw [tail_head p s b i,hd]
      simpa only [List.flatMap_nil,List.append_nil,he] using last_route S hstock hpos p s b
    | succ n =>
      have hi : i.val+1 < (returnPoints p (output s b).1).length := by dsimp [i]; omega
      let j : Fin (returnPoints p (output s b).1).length := ⟨i.val+1,hi⟩
      let rest := (if crossesDown p (output s b).1 j then [returnBridge p s b] else []) ++
        ((List.finRange (returnPoints p (output s b).1).length).drop (j.val+1)).flatMap
          (expanded p s b) ++ (List.range (Tile.Construction.Passes.Fan.ReturnLo.count p)).map
            (Tile.Construction.Passes.Fan.ReturnLo.loMove p (nextState s b))
      have hr := ih (k+1) (by omega)
      have hpost : RouteOK S (canonicalIndex S.tileSet) (occupied p (output s b).1 j.val)
          (Tile.Construction.Passes.Fan.ReturnInternal.move p s b j :: rest) := by
        change RouteOK S _ (occupied p (output s b).1 j.val)
          (((List.finRange _).drop j.val).flatMap (expanded p s b) ++ _) at hr
        dsimp only [rest]
        simpa only [tail_head p s b j,expanded_head,List.cons_append,List.nil_append,
          List.append_assoc] using hr
      have hs := Tile.Construction.Passes.Fan.RouteComposition.route_splice S
          (canonicalIndex S.tileSet)
        (occupied p (output s b).1 i.val) (expanded p s b i)
        (Tile.Construction.Passes.Fan.ReturnInternal.move p s b j) rest
        (expanded_step S hstock hpos p s b i hi) (by
          rw [expanded_occupied]
          exact hpost)
      change RouteOK S _ (occupied p (output s b).1 i.val) _
      rw [tail_head p s b i]
      rw [List.append_assoc]
      change RouteOK S _ _ (expanded p s b i ++
        (((List.finRange _).drop j.val).flatMap (expanded p s b) ++ _))
      simpa only [tail_head p s b j,expanded_head,List.cons_append,List.nil_append,
        List.append_assoc,rest] using hs

/-- Complete native return, with its actual excursion endpoint as the initial
blocker. The final patched Lo row remains the sentinel for the guide handoff. -/
theorem nativeReturnPiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {parent (output s b).1}
      (nativeReturnPiece p s b) := by
  have h := suffix_route S hstock hpos p s b (returnPoints p (output s b).1).length 0 (by omega)
  simpa only [occupied_zero,List.drop_zero,nativeReturnPiece,nativePath_decomposition,
    Tile.Construction.Passes.Fan.ReturnLo.nativeLo_decomposition] using h

#print axioms nativeReturnPiece_route
#print axioms occupied_succ
#print axioms input_occupied
#print axioms bridge_next_fresh
#print axioms nativePath_decomposition
#print axioms lo_route
end Tile.Construction.Passes.Fan.ReturnRoute
