/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStoreRunRoute
public import Tile.Section4.U4.DelayStructuralPassRouteNorth

@[expose] public section


/-! Source-order decomposition connecting the typed DELAY driver's native
store template to the structural north-run RouteOK induction. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralPassRouteRun

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralStoreRun
open Tile.Section4.U4.DelayStructuralStoreBridge0
open Tile.Section4.U4.DelayStructuralStoreRunRoute
open Tile.Section4.U4.DelayStructuralReader
open Tile.Section4.U4.DelayStructuralReturn
open Tile.Section4.U4.DelayStructuralGuide
open Tile.Section4.U4.DelayStructuralStoreNorth
open Tile.Section4.U4.DelayStructuralStoreCorner
open Tile.Section4.U4.DelayStructuralPassRouteNorth
open Tile.Section4.U4.DelayStructuralStoreBridge
open Tile.Section4.U4.DelayStructuralStorePrefix
open Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralInventory

private theorem localStep_enlarge (S : System 3 Label)
    (index : PortIndex 3 Label) (A B : Finset (Position 3))
    (row : SingletonRow 3 Label)
    (h : LocalStepOK S index A row) (hsub : A ⊆ B)
    (hfresh : row.next.1 ∉ B) : LocalStepOK S index B row := by
  refine ⟨h.1,hfresh,h.2.2.1,?_⟩
  intro d hd
  rcases h.2.2.2 d hd with hb | he
  · exact Or.inl (hsub hb)
  · exact Or.inr he

private theorem route_addOccupied (S : System 3 Label)
    (index : PortIndex 3 Label) (A extra : Finset (Position 3))
    (moves : List (PhysicalMove 3 Label))
    (h : RouteOK S index A moves)
    (hdis : ∀ m ∈ moves, m.1 ∉ extra) :
    RouteOK S index (A ∪ extra) moves := by
  induction moves generalizing A with
  | nil => trivial
  | cons a moves ih =>
    cases moves with
    | nil => trivial
    | cons b rest =>
      rcases h with ⟨⟨d,hd⟩,ht⟩
      refine ⟨⟨d,localStep_enlarge S index A (A ∪ extra) _ hd
        Finset.subset_union_left ?_⟩,?_⟩
      · intro hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hd.2.1 hb
        · exact hdis b (by simp) hb
      · have hr := ih (insert a.1 A) ht
          (fun m hm => hdis m (List.mem_cons_of_mem a hm))
        simpa only [Finset.insert_union] using hr

def occupiedAfter (A : Finset (Position 3))
    (moves : List (PhysicalMove 3 Label)) : Finset (Position 3) :=
  moves.foldl (fun acc m => insert m.1 acc) A

private theorem route_splice (S : System 3 Label)
    (index : PortIndex 3 Label) (A : Finset (Position 3))
    (pre : List (PhysicalMove 3 Label))
    (sentinel : PhysicalMove 3 Label)
    (post : List (PhysicalMove 3 Label))
    (hpre : RouteOK S index A (pre ++ [sentinel]))
    (hpost : RouteOK S index (occupiedAfter A pre) (sentinel :: post)) :
    RouteOK S index A (pre ++ sentinel :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons b rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

def startMoves (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  [(pos 0 (sourceStartY b) 0,startTile μ p s b)] ++
    (if p == .odd then
      [(pos (-1) (sourceStartY b) 0,startSecondTile μ p s b)] else []) ++
    [(pos (storeX p) (sourceStartY b) 1,bridgeStartTile μ p s b),
     (pos (storeX p) (sourceStartY b) 2,northCornerTile μ p s b)]

def patchMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) : PhysicalMove 3 Label :=
  (northShift (sourceStoreY (delta s b).1) m.1,
    changedStoreTile μ p s b m.1 m.2)

def expandMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (m : PhysicalMove 3 Label) : List (PhysicalMove 3 Label) :=
  if m.1 = pos (storeX p) (sourceStoreY (delta s b).1) 2 then
    [storeBridge μ p s b,patchMove μ p s b m]
  else [patchMove μ p s b m]

def terminalMoves (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).map
    (patchMove μ p s b)

private theorem expand_start (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (startMoves μ p s b).flatMap (expandMove μ p s b) =
      startMoves μ p s b := by
  cases hw : (delta s b).1 <;> cases p <;> cases b <;>
    simp [startMoves,expandMove,patchMove,northShift,changedStoreTile,
      storeX,sourceStartY,sourceStoreY,pos,hw]

private theorem expand_run (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    expandMove μ p s b
      (pos (storeX p) (sourceStartY b + 1 + (i.val : Int)) 2,
        northRunTile μ p s b i) = [runMove μ p s b i] := by
  have hb := runRaw_ne_terminal p b (delta s b).1 i
  simp [expandMove,patchMove,runMove,hb]

private theorem expand_terminal (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b).flatMap
      (expandMove μ p s b) =
        storeBridge μ p s b :: terminalMoves μ p s b := by
  cases p <;>
    simp [terminalMoves,evenTerminal,oddTerminal,expandMove,
      storeX,pos]

theorem nativeStore_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeStorePiece μ p s b = startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b := by
  change ((startMoves μ p s b ++
      (List.finRange (northRunCount b (delta s b).1)).map
        (fun i => (pos (storeX p)
            (sourceStartY b + 1 + (i.val : Int)) 2,
          northRunTile μ p s b i))) ++
      (if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b)).flatMap
      (expandMove μ p s b) = _
  rw [List.flatMap_append,List.flatMap_append,expand_start,expand_terminal]
  congr 1
  apply congrArg (List.append (startMoves μ p s b))
  simp only [List.flatMap_map]
  simp_rw [expand_run]
  generalize (List.finRange (northRunCount b (delta s b).1)) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

/-- Exact source-order expansion of the typed driver's actual template.
The store run and inserted bridge are the same moves checked by RouteOK. -/
theorem driver_template_decomposition (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (DelayStructuralPassDriver.driver μ p).template s b =
      readerPiece μ p s b ++ startMoves μ p s b ++
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
      storeBridge μ p s b :: terminalMoves μ p s b ++
      nativeReturnPiece μ p s b ++
      guidePiece μ p (delta s b).2 ++
      [(pos 31 1 0,forkTile μ p s b)] := by
  simp only [DelayStructuralPassDriver.driver,DelayStructuralPassDriver.localMoves,
    stationPiece,nativeStationPiece,nativeStore_decomposition]
  simp only [List.append_assoc]

def oddRunTerminalPrefix (μ : Mode) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  oddReaderCornerPrefix μ s b ++
    ((List.finRange (northRunCount b (delta s b).1)).map
      (runMove μ .odd s b)) ++
    [storeBridge μ .odd s b,firstTerminalNative μ .odd s b]

/-- The common reader/store prefix is exactly the source reader and start list. -/
theorem start_eq_cornerPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    readerPiece μ p s b ++ startMoves μ p s b = readerCornerPrefix μ p s b := by
  cases p <;>
    simp [readerCornerPrefix,readerBridgePrefix,readerRisePrefix,startMoves,
      oddReaderStorePrefix,readerStoreRoute,readerPiece,storeX,List.append_assoc]

private theorem odd_start_eq_cornerPrefix (μ : Mode) (s : DState)
    (b : Bool) :
    readerPiece μ .odd s b ++ startMoves μ .odd s b =
      oddReaderCornerPrefix μ s b := by
  exact start_eq_cornerPrefix μ .odd s b

private theorem terminalMoves_head (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∃ tail, terminalMoves μ p s b = firstTerminalNative μ p s b :: tail := by
  refine ⟨(terminalMoves μ p s b).tail,?_⟩
  cases p <;> cases hw : (delta s b).1 <;>
    simp [terminalMoves,evenTerminal,oddTerminal,patchMove,firstTerminalNative,
      firstTerminalRaw,storeX,northShift,hw,pos]

theorem oddRunTerminalPrefix_template (μ : Mode) (s : DState) (b : Bool) :
    oddRunTerminalPrefix μ s b <+:
      (DelayStructuralPassDriver.driver μ .odd).template s b := by
  obtain ⟨tail,hterm⟩ := terminalMoves_head μ .odd s b
  rw [driver_template_decomposition, hterm]
  rw [odd_start_eq_cornerPrefix]
  refine ⟨tail ++ nativeReturnPiece μ .odd s b ++
    guidePiece μ .odd (delta s b).2 ++
    [(pos 31 1 0,forkTile μ .odd s b)],?_⟩
  simp [oddRunTerminalPrefix,List.append_assoc]

theorem oddRunTerminalPrefix_template_take (μ : Mode) (s : DState)
    (b : Bool) :
    ((DelayStructuralPassDriver.driver μ .odd).template s b).take
        (14 + northRunCount b (delta s b).1) =
      oddRunTerminalPrefix μ s b := by
  obtain ⟨tail,h⟩ := oddRunTerminalPrefix_template μ s b
  have hlen : (oddRunTerminalPrefix μ s b).length =
      14 + northRunCount b (delta s b).1 := by
    simp [oddRunTerminalPrefix, oddReaderCornerPrefix,
      oddReaderBridgePrefix, oddReaderStorePrefix, readerStoreRoute]
    omega
  rw [←h]
  rw [← hlen, List.take_append_of_le_length (le_refl _), List.take_length]

private theorem runList_head (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    let n := northRunCount b (delta s b).1
    ((List.finRange n).map (runMove μ p s b)).head? =
      some (runMove μ p s b ⟨0, by
        have h := northRunCount_gt_one b (delta s b).1
        omega⟩) := by
  have hn : 0 < northRunCount b (delta s b).1 := by
    have h := northRunCount_gt_one b (delta s b).1
    omega
  dsimp only
  rw [List.head?_eq_getElem?]
  simp [List.finRange, List.getElem?_ofFn, hn]

private theorem runList_cons (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    let n := northRunCount b (delta s b).1
    let run := (List.finRange n).map (runMove μ p s b)
    run = runMove μ p s b ⟨0, by
      have h := northRunCount_gt_one b (delta s b).1
      omega⟩ :: run.tail := by
  have hh := runList_head μ p s b
  dsimp only at hh ⊢
  cases hrun : (List.finRange (northRunCount b (delta s b).1)).map
      (runMove μ p s b) with
  | nil => simp [hrun] at hh
  | cons a tail =>
    simp [hrun] at hh
    subst a
    simp [hrun]

private theorem runMove_zero (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    runMove μ p s b ⟨0, by
      have h := northRunCount_gt_one b (delta s b).1
      omega⟩ =
      (pos (storeX p) (sourceStartY b + 1) 2,
        firstNorthRunTile μ p s b) := by
  have hlarge : 16 ≤ sourceStoreY (delta s b).1 := by
    cases hw : (delta s b).1 <;> simp [sourceStoreY, hw]
  have hsmall : sourceStartY b ≤ 3 := by cases b <;> decide
  have hlt : sourceStartY b + 1 < sourceStoreY (delta s b).1 - 1 := by omega
  have hq1 : pos (storeX p) (sourceStartY b + 1) 2 ≠
      pos (storeX p) (sourceStoreY (delta s b).1 - 1) 2 := by
    intro he
    have hy := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (delta s b).1 - 1 at hy
    omega
  have hq2 : pos (storeX p) (sourceStartY b + 1) 2 ≠
      pos (storeX p) (sourceStoreY (delta s b).1) 2 := by
    intro he
    have hy := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 = sourceStoreY (delta s b).1 at hy
    omega
  simp [runMove,firstNorthRunTile,changedStoreTile,northShift,
    hq1,hq2,storeX,pos, hlt]
  constructor
  · omega
  · funext e
    have hy1 : sourceStartY b + 1 ≠ sourceStoreY (delta s b).1 - 1 := by
      omega
    have hy2 : sourceStartY b + 1 ≠ sourceStoreY (delta s b).1 := by
      omega
    simp [hy1, hy2]

/-- Actual source prefix through the first terminal cell, for both parities. -/
def runTerminalPrefix (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (PhysicalMove 3 Label) :=
  readerCornerPrefix μ p s b ++
    ((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)) ++
    [storeBridge μ p s b,firstTerminalNative μ p s b]

/-- Reuse the complete north-run route after the common reader/store prefix.
All remaining run destinations are checked against accumulated prefix cells. -/
theorem runTerminalPrefix_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) (A : Finset (Position 3))
    (hpre : RouteOK S (canonicalIndex S.tileSet) A (readerCornerPrefix μ p s b))
    (hdis : ∀ m ∈ ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++ [storeBridge μ p s b,firstTerminalNative μ p s b],
      m.1 ∉ DelayStructuralIndexedRoute.occupiedAfter A (readerCornerPrefix μ p s b)) :
    RouteOK S (canonicalIndex S.tileSet) A (runTerminalPrefix μ p s b) := by
  let zero : Fin (northRunCount b (delta s b).1) :=
    ⟨0,by have h := northRunCount_gt_one b (delta s b).1; omega⟩
  have hfirstmem : runMove μ p s b zero ∈
      ((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b] := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨zero,by simp,rfl⟩
  have hfirstVac : pos (storeX p) (sourceStartY b+1) 2 ∉ A := by
    intro ha
    apply hdis _ hfirstmem
    have hz := runMove_zero μ p s b
    change runMove μ p s b zero = _ at hz
    rw [hz,DelayStructuralIndexedRoute.mem_occupiedAfter]
    exact Or.inl ha
  have hcorner : pos (storeX p) (sourceStartY b) 2 ∈ occupiedAfter A
      (readerCornerPrefix μ p s b) := by
    change pos (storeX p) (sourceStartY b) 2 ∈
      DelayStructuralIndexedRoute.occupiedAfter A (readerCornerPrefix μ p s b)
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    right
    simp [readerCornerPrefix]
  have hfirst := readerFirstRunPrefix_route S hstock hpositive μ p s b A hpre hfirstVac
  have hrun := full_run_bridge_terminal_route S hstock hpositive μ p s b
  have hpost := route_addOccupied S (canonicalIndex S.tileSet)
    {pos (storeX p) (sourceStartY b) 2} (occupiedAfter A (readerCornerPrefix μ p s b))
    _ hrun hdis
  have hpost' : RouteOK S (canonicalIndex S.tileSet)
      (occupiedAfter A (readerCornerPrefix μ p s b))
      (((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b]) := by
    simpa [Finset.singleton_union,Finset.insert_eq_of_mem hcorner] using hpost
  have hsplit := runList_cons μ p s b
  dsimp only at hsplit
  rw [runTerminalPrefix,hsplit]
  have hroute := route_splice S (canonicalIndex S.tileSet) A (readerCornerPrefix μ p s b)
    (runMove μ p s b zero)
    (((List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b)).tail ++
      [storeBridge μ p s b,firstTerminalNative μ p s b])
    (by simpa only [readerFirstRunPrefix,zero,runMove_zero] using hfirst)
    (by rw [hsplit] at hpost'; exact hpost')
  simpa only [List.append_assoc,List.cons_append] using hroute

/-- Both parity prefixes are prefixes of the actual structural driver template. -/
theorem runTerminalPrefix_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    runTerminalPrefix μ p s b <+: (DelayStructuralPassDriver.driver μ p).template s b := by
  obtain ⟨tail,hterm⟩ := terminalMoves_head μ p s b
  rw [driver_template_decomposition,hterm,start_eq_cornerPrefix]
  refine ⟨tail ++ nativeReturnPiece μ p s b ++ guidePiece μ p (delta s b).2 ++
    [(pos 31 1 0,forkTile μ p s b)],?_⟩
  simp [runTerminalPrefix,List.append_assoc]

theorem driver_odd_run_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (s : DState) (b : Bool)
    (A : Finset (Position 3))
    (hparent : pos (-1) 1 0 ∈ A)
    (hguard : pos 2 (if b then 0 else 2) 0 ∈ A)
    (hreaderVac : ∀ r : Role, readerPos b r ∉ A)
    (hstartVac : pos 0 (sourceStartY b) 0 ∉ A)
    (hsecondVac : pos (-1) (sourceStartY b) 0 ∉ A)
    (hbridgeVac : pos (-1) (sourceStartY b) 1 ∉ A)
    (hcornerVac : pos (-1) (sourceStartY b) 2 ∉ A)
    (hfirstVac : pos (-1) (sourceStartY b + 1) 2 ∉ A)
    (hcorner : pos (-1) (sourceStartY b) 2 ∈
      occupiedAfter A (oddReaderCornerPrefix μ s b))
    (hdis : ∀ m ∈ ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ .odd s b)) ++
        [storeBridge μ .odd s b, firstTerminalNative μ .odd s b],
      m.1 ∉ occupiedAfter A (oddReaderCornerPrefix μ s b)) :
    RouteOK S (canonicalIndex S.tileSet) A
      (((DelayStructuralPassDriver.driver μ .odd).template s b).take
        (14 + northRunCount b (delta s b).1)) := by
  rw [oddRunTerminalPrefix_template_take]
  exact runTerminalPrefix_route S hstock hpositive μ .odd s b A
    (oddReaderCornerPrefix_route S hstock hpositive μ s b A
      hparent hguard hreaderVac hstartVac hsecondVac hbridgeVac hcornerVac) hdis

#check driver_template_decomposition
#print axioms driver_template_decomposition
#check oddRunTerminalPrefix_template_take
#print axioms oddRunTerminalPrefix_template_take
#check driver_odd_run_terminal_route
#print axioms driver_odd_run_terminal_route

end Tile.Section4.U4.DelayStructuralPassRouteRun

#print axioms Tile.Section4.U4.DelayStructuralPassRouteRun.runTerminalPrefix_route

#print axioms Tile.Section4.U4.DelayStructuralPassRouteRun.runTerminalPrefix_template
