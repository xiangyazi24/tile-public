/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralTerminalTailRoute
public import Tile.Section4.U4.FanStructuralStoreOddEntry
public import Tile.Section4.U4.FanStructuralRouteComposition

@[expose] public section


/-! Source decomposition and composition of the native FAN store route.
This is a direct dependency of structural fanDriver.Obligations.route, then
PassDriverFan.fan_obligations.route. No generated table is used. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FanStructuralStoreRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStore Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralNorthRunReceivers
open Tile.Section4.U4.FanStructuralCanonicalInventory

/-- Ground start, optional odd repair, and the vertical start/corner pair. -/
def startMoves (p : Parity) (s : State) (b : Bool) : List (PhysicalMove 3 Label) :=
  [(pos 0 (sourceStartY b) 0,startTile p s b)] ++
    (if p then [(pos (-1) (sourceStartY b) 0,startSecondTile p s b)] else []) ++
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile p s b),
     (pos (storeX p) (sourceStartY b) 2,northCornerTile p s b)]

/-- Native translation and patch applied to one raw source occurrence. -/
def patchMove (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label) :
    PhysicalMove 3 Label :=
  (northShift (sourceStoreY (output s b).1) m.1,changedStoreTile p s b m.1 m.2)

/-- Source insertion rule for the one store bridge. -/
def expandMove (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label) :
    List (PhysicalMove 3 Label) :=
  if m.1 = pos (storeX p) (sourceStoreY (output s b).1) 2 then
    [storeBridge p s b,patchMove p s b m]
  else [patchMove p s b m]

/-- Native terminal rows, including the final excursion entrance patch. -/
def terminalMoves (p : Parity) (s : State) (b : Bool) : List (PhysicalMove 3 Label) :=
  (if p then oddTerminal p s b else evenTerminal p s b).map (patchMove p s b)

/-- Start rows lie below every native patch threshold. -/
theorem expand_start (p : Parity) (s : State) (b : Bool) :
    (startMoves p s b).flatMap (expandMove p s b) = startMoves p s b := by
  cases hw : (output s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,storeX,
      sourceStartY,sourceStoreY,pos,hw]

/-- Each run row is below the bridge insertion, retaining its outgoing patch. -/
theorem expand_run (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    expandMove p s b (rawRunMove p s b i) = [nativeRunMove p s b i] := by
  have hb : (rawRunMove p s b i).1 ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 := by
    intro he
    have h := congrFun he (1 : Fin 3)
    have ht := run_below p s b i
    change (runPos p b i.val) 1 = sourceStoreY (output s b).1 at h
    omega
  change runPos p b i.val ≠ pos (storeX p) (sourceStoreY (output s b).1) 2 at hb
  simp only [expandMove,hb,↓reduceIte,patchMove,rawRunMove,shift_run,nativeRunMove]

/-- Exactly the first terminal occurrence inserts the store bridge. -/
theorem expand_terminal (p : Parity) (s : State) (b : Bool) :
    (if p then oddTerminal p s b else evenTerminal p s b).flatMap (expandMove p s b) =
      storeBridge p s b :: terminalMoves p s b := by
  cases p <;> simp [terminalMoves,evenTerminal,oddTerminal,expandMove,storeX,pos]

/-- Native source grammar split into the previously certified route components. -/
theorem nativeStore_decomposition (p : Parity) (s : State) (b : Bool) :
    nativeStorePiece p s b = startMoves p s b ++
      ((List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b)) ++
      storeBridge p s b :: terminalMoves p s b := by
  change ((startMoves p s b ++
      (List.finRange (northRunCount b (output s b).1)).map (rawRunMove p s b)) ++
      (if p then oddTerminal p s b else evenTerminal p s b)).flatMap (expandMove p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (output s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Store start through the first run sentinel, from the last reader position.
The odd case consumes the additional SA2 tile before the common vertical lift. -/
theorem start_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 1 (sourceStartY b) 0}
      (startMoves p s b ++ [FanStructuralStoreNorthEntryReceivers.firstMove p s b]) := by
  cases p
  · simp only [startMoves,Bool.false_eq_true,↓reduceIte,List.append_nil,List.cons_append,List.nil_append,RouteOK]
    refine ⟨⟨zp,FanStructuralStoreLift.storeLift_localStep S hstock hpos false s b _ ?_ ?_⟩,
      ⟨⟨zp,FanStructuralStoreCorner.storeCorner_localStep S hstock hpos false s b _ ?_ ?_⟩,
      ⟨⟨yp,FanStructuralStoreNorthEntry.northEntry_localStep S hstock hpos false s b _ ?_ ?_⟩,trivial⟩⟩⟩
    all_goals try dsimp only [FanStructuralStoreNorthEntryReceivers.firstMove]
    all_goals cases b <;> decide
  · simp only [startMoves,↓reduceIte,List.append_nil,List.cons_append,List.nil_append,RouteOK]
    refine ⟨⟨xm,FanStructuralStoreOddEntry.oddEntry_localStep S hstock hpos s b _ ?_ ?_⟩,
      ⟨⟨zp,FanStructuralStoreLift.storeLift_localStep S hstock hpos true s b _ ?_ ?_⟩,
      ⟨⟨zp,FanStructuralStoreCorner.storeCorner_localStep S hstock hpos true s b _ ?_ ?_⟩,
      ⟨⟨yp,FanStructuralStoreNorthEntry.northEntry_localStep S hstock hpos true s b _ ?_ ?_⟩,trivial⟩⟩⟩⟩
    all_goals try dsimp only [FanStructuralStoreNorthEntryReceivers.firstMove]
    all_goals cases b <;> decide

/-- Run suffix through the inserted bridge, using the checked last-row handoff.
This extends the run induction by exactly one shared store sentinel. -/
theorem run_bridge_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (n k : Nat)
    (hbound : k + n = northRunCount b (output s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (FanStructuralNorthRunRoute.occupied p b k)
      ((List.range' k n).map (FanStructuralNorthRunRoute.move p s b) ++ [storeBridge p s b]) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero =>
      have hk : k = (FanStructuralStoreBridgeReceivers.lastIndex s b).val := by
        simp only [FanStructuralStoreBridgeReceivers.lastIndex]
        omega
      subst k
      simp only [List.range',List.map_cons,List.map_nil,List.cons_append,List.nil_append,RouteOK]
      exact ⟨⟨yp,FanStructuralStoreBridge.source_localStep S hstock hpos p s b⟩,trivial⟩
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (FanStructuralNorthRunRoute.occupied p b k)
        ⟨FanStructuralNorthRunRoute.move p s b k,out,
          FanStructuralNorthRunRoute.move p s b (k+1)⟩) ∧ _
      constructor
      · exact ⟨yp,FanStructuralNorthRunRoute.source_localStep S hstock hpos p s b
          ⟨k,by omega⟩ (by change k + 1 < _; omega)⟩
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (FanStructuralNorthRunRoute.occupied p b k))
          ((List.range' (k+1) (n+1)).map (FanStructuralNorthRunRoute.move p s b) ++ [storeBridge p s b])
        rw [← FanStructuralNorthRunRoute.occupied_succ]
        exact ih (k+1) (by omega)

/-- The native terminal list is exactly the source rows used by the checked
entry, two interior steps, and bounded suffix route. -/
theorem terminal_decomposition (p : Parity) (s : State) (b : Bool) :
    terminalMoves p s b =
      FanStructuralStoreTerminalEntryReceivers.terminalMove p s b ::
      FanStructuralTerminalFirstReceivers.nextMove p s b ::
      (List.range' 0 (FanStructuralTerminalTailReceivers.count p + 1)).map
        (FanStructuralTerminalTail.currentMove p s b) := by
  cases hw : (output s b).1 <;> cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,patchMove,
      FanStructuralStoreTerminalEntryReceivers.terminalMove,
      FanStructuralStoreTerminalEntryReceivers.terminalTile,
      FanStructuralTerminalFirstReceivers.nextMove,
      FanStructuralTerminalFirstReceivers.rawNextMove,
      FanStructuralTerminalSecondReceivers.nextMove,
      FanStructuralTerminalSecondReceivers.rawNextMove,
      FanStructuralTerminalTailReceivers.count,
      FanStructuralTerminalTail.currentMove,
      FanStructuralTerminalTailReceivers.nextMove,
      FanStructuralTerminalTailReceivers.rawNextMove,
      List.range',northShift,changedStoreTile,storeX,sourceStoreY,hw,pos,transitionOf]
  all_goals funext e; simp [tile2]; split_ifs <;> rfl

/-- Bridge and terminal components compose at their exact shared source rows.
The final suffix target retains its excursion entrance patch. -/
theorem bridge_suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (FanStructuralNorthRunRoute.occupied p b (northRunCount b (output s b).1))
      (storeBridge p s b :: FanStructuralStoreTerminalEntryReceivers.terminalMove p s b ::
       FanStructuralTerminalFirstReceivers.nextMove p s b ::
       (List.range' 0 (FanStructuralTerminalTailReceivers.count p + 1)).map
         (FanStructuralTerminalTail.currentMove p s b)) := by
  cases p
  · exact ⟨⟨yp,FanStructuralStoreTerminalEntry.source_localStep_even S hstock hpos s b⟩,
      ⟨⟨xp,FanStructuralTerminalFirst.source_localStep_even S hstock hpos s b⟩,
      ⟨⟨xp,FanStructuralTerminalSecond.source_localStep_even S hstock hpos s b⟩,
        FanStructuralTerminalTailRoute.suffix_route S hstock hpos false s b⟩⟩⟩
  · exact ⟨⟨yp,FanStructuralStoreTerminalEntry.source_localStep_odd S hstock hpos s b⟩,
      ⟨⟨zm,FanStructuralTerminalFirst.source_localStep_odd S hstock hpos s b⟩,
      ⟨⟨xp,FanStructuralTerminalSecond.source_localStep_odd S hstock hpos s b⟩,
        FanStructuralTerminalTailRoute.suffix_route S hstock hpos true s b⟩⟩⟩

/-- Native run followed by the complete bridge/terminal continuation.
The terminal base case is the composed source suffix, not a new geometry check. -/
theorem run_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (n k : Nat)
    (hbound : k + n = northRunCount b (output s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (FanStructuralNorthRunRoute.occupied p b k)
      ((List.range' k n).map (FanStructuralNorthRunRoute.move p s b) ++
        storeBridge p s b :: terminalMoves p s b) := by
  induction n generalizing k with
  | zero =>
    have hk : k = northRunCount b (output s b).1 := by omega
    subst k
    simpa only [List.range',List.map_nil,List.nil_append,terminal_decomposition]
      using bridge_suffix_route S hstock hpos p s b
  | succ n ih =>
    cases n with
    | zero =>
      have hk : k = (FanStructuralStoreBridgeReceivers.lastIndex s b).val := by
        simp only [FanStructuralStoreBridgeReceivers.lastIndex]
        omega
      rw [List.range'_succ,List.map_cons,List.cons_append]
      refine ⟨⟨yp,?_⟩,?_⟩
      · subst k
        exact FanStructuralStoreBridge.source_localStep S hstock hpos p s b
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (FanStructuralNorthRunRoute.occupied p b k))
          ((List.range' (k+1) 0).map (FanStructuralNorthRunRoute.move p s b) ++
            storeBridge p s b :: terminalMoves p s b)
        rw [← FanStructuralNorthRunRoute.occupied_succ]
        exact ih (k+1) (by omega)
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      refine ⟨⟨yp,?_⟩,?_⟩
      · exact FanStructuralNorthRunRoute.source_localStep S hstock hpos p s b
          ⟨k,by omega⟩ (by change k + 1 < _; omega)
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (FanStructuralNorthRunRoute.occupied p b k))
          ((List.range' (k+1) (n+1)).map (FanStructuralNorthRunRoute.move p s b) ++
            storeBridge p s b :: terminalMoves p s b)
        rw [← FanStructuralNorthRunRoute.occupied_succ]
        exact ih (k+1) (by omega)

/-- Occupied cells after the checked ground/vertical store start. -/
def afterStart (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  FanStructuralRouteComposition.occupiedAfter {pos 1 (sourceStartY b) 0} (startMoves p s b)

/-- The common corner is already placed when the run starts. -/
theorem corner_mem_afterStart (p : Parity) (s : State) (b : Bool) :
    pos (storeX p) (sourceStartY b) 2 ∈ afterStart p s b := by
  cases p <;> simp [afterStart,FanStructuralRouteComposition.occupiedAfter,startMoves]

/-- Projected native continuation coordinates miss the earlier ground and
vertical start cells. Only parity and the two source height choices matter. -/
theorem continuation_fresh (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ (List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b) ++
      storeBridge p s b :: terminalMoves p s b, m.1 ∉ afterStart p s b := by
  have h : ∀ q ∈ ((List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b) ++
      storeBridge p s b :: terminalMoves p s b).map Prod.fst, q ∉ afterStart p s b := by
    simp only [List.map_append,List.map_map,Function.comp_def,nativeRunMove,rawRunMove]
    cases hw : (output s b).1 <;> cases p <;> cases b <;>
      simp [afterStart,FanStructuralRouteComposition.occupiedAfter,startMoves,
        List.map_append,List.map_map,nativeRunMove,rawRunMove,runPos,
        terminalMoves,evenTerminal,oddTerminal,patchMove,storeBridge,northShift,
        northRunCount,sourceStartY,sourceStoreY,storeX,hw,pos]
    all_goals
      intro q hq
      rcases hq with ⟨a,rfl⟩ | hq
      all_goals
        try (repeat' rcases hq with hq | hq)
        try subst q
        repeat' constructor
        all_goals
          intro he
          have hy := congrFun he (1 : Fin 3)
          norm_num at hy <;> omega
  intro m hm
  exact h m.1 (List.mem_map.mpr ⟨m,hm,rfl⟩)

/-- Natural and finite indexing enumerate the same complete native run. -/
theorem run_enumeration (p : Parity) (s : State) (b : Bool) :
    (List.range' 0 (northRunCount b (output s b).1)).map (FanStructuralNorthRunRoute.move p s b) =
      (List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [FanStructuralNorthRunRoute.move,nativeRunMove,rawRunMove,northRunTile,transitionOf]

/-- The first natural run row is the sentinel checked by start_route. -/
theorem run_zero (p : Parity) (s : State) (b : Bool) :
    FanStructuralNorthRunRoute.move p s b 0 = FanStructuralStoreNorthEntryReceivers.firstMove p s b := by
  have h := FanStructuralStoreNorthEntryReceivers.changed_first p p s s b b
    (FanStructuralStoreNorthEntryReceivers.firstMove p s b).2
  apply Prod.ext
  · simp [FanStructuralNorthRunRoute.move,runPos,FanStructuralStoreNorthEntryReceivers.firstMove]
  · simpa [FanStructuralNorthRunRoute.move,runPos,FanStructuralStoreNorthEntryReceivers.firstMove,
      FanStructuralStoreNorthEntryReceivers.firstIndex,northRunTile,transitionOf] using h

/-- Complete native store route from the last reader blocker, including every
native insertion and patched terminal row. The final DST is the route sentinel. -/
theorem nativeStorePiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) {pos 1 (sourceStartY b) 0} (nativeStorePiece p s b) := by
  let n := northRunCount b (output s b).1
  let rest := (List.range' 0 n).map (FanStructuralNorthRunRoute.move p s b) ++
    storeBridge p s b :: terminalMoves p s b
  have hr : RouteOK S (canonicalIndex S.tileSet) {pos (storeX p) (sourceStartY b) 2} rest := by
    simpa only [FanStructuralNorthRunRoute.occupied,Finset.range_zero,Finset.image_empty,
      Finset.insert_empty] using run_terminal_route S hstock hpos p s b n 0 (by omega)
  have hext := FanStructuralRouteComposition.route_addOccupied S (canonicalIndex S.tileSet)
    _ (afterStart p s b) rest hr (by
      simpa only [rest,n,run_enumeration] using continuation_fresh p s b)
  have hset : {pos (storeX p) (sourceStartY b) 2} ∪ afterStart p s b = afterStart p s b := by
    simp [corner_mem_afterStart]
  rw [hset] at hext
  have hn : 0 < n := FanStructuralStoreNorthEntryReceivers.count_pos b (output s b).1
  have hn' : n = (n-1)+1 := by omega
  have hrest : rest = FanStructuralStoreNorthEntryReceivers.firstMove p s b ::
      ((List.range' 1 (n-1)).map (FanStructuralNorthRunRoute.move p s b) ++
        storeBridge p s b :: terminalMoves p s b) := by
    dsimp only [rest]
    rw [hn',List.range'_succ,List.map_cons,List.cons_append,run_zero]
    simp
  rw [hrest] at hext
  have h := FanStructuralRouteComposition.route_splice S (canonicalIndex S.tileSet)
    {pos 1 (sourceStartY b) 0} (startMoves p s b)
    (FanStructuralStoreNorthEntryReceivers.firstMove p s b) _
    (start_route S hstock hpos p s b) hext
  rw [← hrest] at h
  simpa only [nativeStore_decomposition,rest,n,run_enumeration,List.append_assoc] using h

#print axioms nativeStorePiece_route
#print axioms continuation_fresh
#print axioms run_terminal_route
#print axioms terminal_decomposition
#print axioms bridge_suffix_route
#print axioms run_bridge_route
#print axioms nativeStore_decomposition
#print axioms start_route
end Tile.Section4.U4.FanStructuralStoreRoute
