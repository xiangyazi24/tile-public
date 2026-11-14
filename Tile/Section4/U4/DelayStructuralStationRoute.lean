/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralGuideFork
public import Tile.Section4.U4.DelayStructuralPositions
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Core

@[expose] public section


/-! Composition of the actual structural DELAY station route. Phase cuts are
produced from source position injectivity and the driver's actual initial guards;
no generated physical-row inventory enters this proof. -/

set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralStationRoute
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralReader Tile.Section4.U4.DelayStructuralReaderRoute
open Tile.Section4.U4.DelayStructuralStore Tile.Section4.U4.DelayStructuralStorePrefix
open Tile.Section4.U4.DelayStructuralStoreBridge Tile.Section4.U4.DelayStructuralStoreCorner
open Tile.Section4.U4.DelayStructuralStoreRun Tile.Section4.U4.DelayStructuralStoreBridge0
open Tile.Section4.U4.DelayStructuralPassRouteRun
open Tile.Section4.U4.DelayStructuralReturn Tile.Section4.U4.DelayStructuralReturnIndexed
open Tile.Section4.U4.DelayStructuralReturnReceivers Tile.Section4.U4.DelayStructuralReturnRoute
open Tile.Section4.U4.DelayStructuralLoRoute Tile.Section4.U4.DelayStructuralGuideEntrance
open Tile.Section4.U4.DelayStructuralGuideFork Tile.Section4.U4.DelayStructuralGuide
open Tile.Section4.U4.DelayStructuralStation Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralPassDriver (driver readGuard exitGuard)

/-- Source prefix just before the terminal cells, ending at the inserted bridge. -/
def beforeTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  readerCornerPrefix μ p s b ++
    (List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b) ++
    [storeBridge μ p s b]

def throughTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  beforeTerminal μ p s b ++ terminalMoves μ p s b

def throughReturn (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughTerminal μ p s b ++ nativeReturnPath μ p s b

def throughLo (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughReturn μ p s b ++ loPiece μ p (delta s b).2

def throughGuide (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughLo μ p s b ++ guidePiece μ p (delta s b).2

def wholeStation (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughGuide μ p s b ++ [forkMove μ p s b]

/-- The composed source phases are exactly the actual driver template. -/
theorem wholeStation_template (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    wholeStation μ p s b = (driver μ p).template s b := by
  rw [driver_template_decomposition,start_eq_cornerPrefix]
  simp only [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
    beforeTerminal,nativeReturnPiece]
  rw [loTail_normalized]
  simp [loPiece,forkMove,List.append_assoc]

/-- Actual carried and parent blockers used by Driver.Obligations.route. -/
def stationInitial (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    Finset (Position 3) := (driver μ p).carried s b final ∪ (driver μ p).parent s b final

private theorem positions_avoid_initial (p : Parity) (b w final : Bool) :
    (DelayStructuralPositions.stationPositions p b w).all
      (fun q => decide (q ∉ ({readGuard b,exitGuard final,pos (-1) 1 0} : Finset (Position 3)))) = true := by
  cases p <;> cases b <;> cases w <;> cases final <;> decide

/-- Every actual station destination avoids the fixed initial blockers. -/
theorem station_initial_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ wholeStation μ p s b) :
    m.1 ∉ stationInitial μ p s b final := by
  have hp : m.1 ∈ DelayStructuralPositions.stationPositions p b (delta s b).1 := by
    rw [←DelayStructuralPositions.localMoves_positions μ p s b]
    apply List.mem_map.mpr
    refine ⟨m,?_,rfl⟩
    simpa only [wholeStation_template,driver] using hm
  have h := List.all_eq_true.mp (positions_avoid_initial p b (delta s b).1 final) m.1 hp
  simpa [stationInitial,driver,Finset.mem_insert,Finset.mem_union,or_assoc] using h

/-- The actual positioned station is injective before any environment is added. -/
theorem wholeStation_nodup (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ((wholeStation μ p s b).map Prod.fst).Nodup := by
  rw [wholeStation_template]
  exact DelayStructuralPositions.localMoves_positions_nodup μ p s b

/-- Any suffix cell stays vacant after its actual prefix: the source path is
injective and the initial blocker cut excludes that cell. -/
theorem suffix_vacant (A : Finset (Position 3))
    (pre tail : List (PhysicalMove 3 Label)) (m : PhysicalMove 3 Label)
    (hnd : ((pre ++ tail).map Prod.fst).Nodup) (hm : m ∈ tail) (hA : m.1 ∉ A) :
    m.1 ∉ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre := by
  induction pre generalizing A with
  | nil => exact hA
  | cons a pre ih =>
    have hn : a.1 ∉ (pre ++ tail).map Prod.fst ∧ ((pre ++ tail).map Prod.fst).Nodup := by
      simpa only [List.cons_append,List.map_cons,List.nodup_cons] using hnd
    apply ih (insert a.1 A) hn.2
    intro hmem
    rcases Finset.mem_insert.mp hmem with he | ha
    · apply hn.1
      rw [←he]
      exact List.mem_map.mpr ⟨m,List.mem_append_right pre hm,rfl⟩
    · exact hA ha

/-- Produce a whole suffix cut from the actual station's position facts. -/
theorem actual_suffix_vacant (μ : Mode) (p : Parity) (s : DState) (b final : Bool)
    (pre tail : List (PhysicalMove 3 Label))
    (hsplit : wholeStation μ p s b = pre ++ tail)
    (m : PhysicalMove 3 Label) (hm : m ∈ tail) :
    m.1 ∉ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter (stationInitial μ p s b final) pre := by
  apply suffix_vacant _ pre tail m
  · rw [←hsplit]
    exact wholeStation_nodup μ p s b
  · exact hm
  · apply station_initial_vacant μ p s b final m
    rw [hsplit]
    exact List.mem_append_right pre hm

/-- The actual initial cut provides every reader and store-entry premise. -/
theorem readerCorner_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (readerCornerPrefix μ p s b) := by
  have hreader := readerRisePrefix_route S hstock hpositive μ p s b
    (stationInitial μ p s b final)
    (by simp [stationInitial,driver])
    (by cases b <;> simp [stationInitial,driver,readGuard])
    (by intro r; cases r <;> cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,readerPos,branchY,pos])
    (by cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,pos])
    (by intro _; cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,pos])
  have hbridge := readerBridgePrefix_route S hstock hpositive μ p s b
    (stationInitial μ p s b final) hreader
    (by cases p <;> cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,storeX,pos])
  exact readerCornerPrefix_route S hstock hpositive μ p s b
    (stationInitial μ p s b final) hbridge
    (by cases p <;> cases b <;> cases final <;>
      simp [stationInitial,driver,readGuard,exitGuard,sourceStartY,storeX,pos])

private theorem firstTerminal_mem (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    firstTerminalNative μ p s b ∈ terminalMoves μ p s b := by
  cases p <;> cases hw : (delta s b).1 <;>
    simp [terminalMoves,evenTerminal,oddTerminal,firstTerminalNative,
      firstTerminalRaw,patchMove,storeX,northShift,hw,pos]

/-- The actual initial cut reaches the first terminal cell without vacancy inputs. -/
theorem runTerminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (runTerminalPrefix μ p s b) := by
  apply runTerminalPrefix_route S hstock hpositive μ p s b _
    (readerCorner_route S hstock hpositive μ p s b final)
  intro m hm
  let tail := (List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b) ++
    [storeBridge μ p s b] ++ terminalMoves μ p s b ++ nativeReturnPath μ p s b ++
    loPiece μ p (delta s b).2 ++ guidePiece μ p (delta s b).2 ++ [forkMove μ p s b]
  have hs : wholeStation μ p s b = readerCornerPrefix μ p s b ++ tail := by
    simp [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
      beforeTerminal,tail,List.append_assoc]
  apply actual_suffix_vacant μ p s b final _ tail hs m
  rcases List.mem_append.mp hm with hr | ht
  · simp only [tail,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr)))))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · simp [tail]
    · have h := firstTerminal_mem μ p s b
      simp only [tail,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

private theorem terminalMoves_first (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    terminalMoves μ p s b = firstTerminalNative μ p s b :: (terminalMoves μ p s b).tail := by
  cases p <;> cases hw : (delta s b).1 <;>
    simp [terminalMoves,evenTerminal,oddTerminal,firstTerminalNative,
      firstTerminalRaw,patchMove,storeX,northShift,hw,pos]

/-- All terminal cells are reached at the driver's actual blocker cut. -/
theorem throughTerminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughTerminal μ p s b) := by
  let A := stationInitial μ p s b final
  let pre := beforeTerminal μ p s b
  let B := Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre
  have hcut : DelayStructuralTerminalIndexed.TerminalCut μ p s b B := by
    constructor
    · change (storeBridge μ p s b).1 ∈ DelayStructuralIndexedRoute.occupiedAfter A pre
      rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
      right
      simp [pre,beforeTerminal]
    · intro i
      let tail := terminalMoves μ p s b ++ nativeReturnPath μ p s b ++
        loPiece μ p (delta s b).2 ++ guidePiece μ p (delta s b).2 ++ [forkMove μ p s b]
      have hs : wholeStation μ p s b = pre ++ tail := by
        simp [wholeStation,throughGuide,throughLo,throughReturn,throughTerminal,
          pre,tail,List.append_assoc]
      apply actual_suffix_vacant μ p s b final pre tail hs
      have hm : DelayStructuralTerminalIndexed.terminalMove μ p s b i ∈ terminalMoves μ p s b := by
        apply List.getElem_mem
      simp only [tail,List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl hm)))
  have ht := DelayStructuralTerminalIndexed.terminalMoves_route S hstock hpositive μ p s b B hcut
  have hp := runTerminal_route S hstock hpositive μ p s b final
  have hp' : RouteOK S (canonicalIndex S.tileSet) A
      (pre ++ [firstTerminalNative μ p s b]) := by
    simpa [runTerminalPrefix,pre,beforeTerminal,List.append_assoc] using hp
  have hh := terminalMoves_first μ p s b
  rw [hh] at ht
  have h := DelayStructuralIndexedRoute.route_splice S (canonicalIndex S.tileSet) A pre
    (firstTerminalNative μ p s b) (terminalMoves μ p s b).tail hp' ht
  change RouteOK S (canonicalIndex S.tileSet) A (pre ++ terminalMoves μ p s b)
  rw [hh]
  exact h

private theorem terminal_last_split (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    throughTerminal μ p s b = (throughTerminal μ p s b).dropLast ++
      [lastTerminal μ p s b] := by
  cases p <;> simp [throughTerminal,terminalMoves,evenTerminal,oddTerminal,
    lastTerminal,DelayStructuralTerminalIndexed.terminalMove,
    DelayStructuralTerminalIndexed.terminalCount,List.dropLast_append]

/-- The complete native return path follows the terminal cells at the actual
station cut. Its predecessor and all vacancies are derived from source order. -/
theorem throughReturn_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughReturn μ p s b) := by
  let A := stationInitial μ p s b final
  let pre := throughTerminal μ p s b
  have hs := terminal_last_split μ p s b
  have hocc : insert (lastTerminal μ p s b).1 (Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre.dropLast) =
      Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre := by
    conv_rhs => change Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A (throughTerminal μ p s b); rw [hs]
    simp [Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter,List.foldl_append,pre]
  apply fullReturnPrefix_route S hstock hpositive μ p s b pre hs A
    (throughTerminal_route S hstock hpositive μ p s b final)
  · change (penultimateTerminal μ p s b).1 ∈
      DelayStructuralIndexedRoute.occupiedAfter A pre.dropLast
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    right
    cases p <;> simp [pre,throughTerminal,terminalMoves,evenTerminal,oddTerminal,
      penultimateTerminal,DelayStructuralTerminalIndexed.terminalMove,
      DelayStructuralTerminalIndexed.terminalCount,List.dropLast_append]
  · change ReturnPathCut μ p s b
      (insert (lastTerminal μ p s b).1 (Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre.dropLast))
    rw [hocc]
    constructor
    · have he : nbr (returnMove μ p s b ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩).1
          (Tile.Section4.U4.FanStructuralGuide.toward
            (returnPoint p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)
            (predecessor p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)) =
          (lastTerminal μ p s b).1 := by
        cases p <;> by_cases hw : (delta s b).1 = true <;>
          simp [returnMove,returnPoints,evenReturnPoints,oddReturnPoints,sourceStoreY,returnPoint,predecessor,
            Tile.Section4.U4.FanStructuralGuide.toward,lastTerminal,
            DelayStructuralTerminalIndexed.terminalMove,
            DelayStructuralTerminalIndexed.terminalCount,terminalMoves,
            evenTerminal,oddTerminal,patchMove,northShift,storeX,hw,pos,nbr] <;>
          decide
      have he' : nbr (returnMove μ p s b
          ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩).1
          (Tile.Section4.U4.FanStructuralGuide.toward
            (returnPoint p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)
            (predecessor p (delta s b).1 ⟨0,by cases p <;> cases (delta s b).1 <;> decide⟩)) ∈ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre := by
        rw [he,←hocc]
        exact Finset.mem_insert_self _ _
      exact he'
    · intro m hm
      let tail := nativeReturnPath μ p s b ++ loPiece μ p (delta s b).2 ++
        guidePiece μ p (delta s b).2 ++ [forkMove μ p s b]
      have hshape : wholeStation μ p s b = pre ++ tail := by
        simp [wholeStation,throughGuide,throughLo,throughReturn,pre,tail,List.append_assoc]
      exact actual_suffix_vacant μ p s b final pre tail hshape m
        (by simp only [tail,List.mem_append]; exact Or.inl (Or.inl (Or.inl hm)))

/-- The source return ends in two ordinary placements, for either parity. -/
private theorem return_last_two (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∃ pre, ∃ prev : PhysicalMove 3 Label,
      prev.1 = pos (6 - (loCount p : Int)) 1 0 ∧
      nativeReturnPath μ p s b = pre ++ [prev,
        returnMove μ p s b (lastReturnIndex p (delta s b).1)] := by
  let n := (returnPoints p (delta s b).1).length
  have hn : 2 ≤ n := by
    dsimp [n]
    cases p <;> cases (delta s b).1 <;> decide
  let i : Fin n := ⟨n-2,by omega⟩
  let j := lastReturnIndex p (delta s b).1
  have hi : n-2 < (List.finRange n).length := by simp; omega
  have hj : n-1 < (List.finRange n).length := by simp; omega
  have hd : (List.finRange n).drop (n-2) = [i,j] := by
    rw [List.drop_eq_getElem_cons hi]
    have he : n-2+1=n-1 := by omega
    rw [he,List.drop_eq_getElem_cons hj]
    have he' : n-1+1=n := by omega
    simp [he',i,j,lastReturnIndex,n]
  have hc (k : Fin n) (hk : k = i ∨ k = j) :
      returnChunk μ p s b k = [returnMove μ p s b k] := by
    have hx : crossesDown p (delta s b).1 k = false := by
      rcases hk with rfl | rfl <;> dsimp [i,j,n] <;>
        cases p <;> by_cases hw : (delta s b).1 = true <;>
        simp [crossesDown,lastReturnIndex,returnPoint,successor,
          returnPoints,evenReturnPoints,oddReturnPoints,sourceStoreY,hw]
    simp [returnChunk,hx]
  refine ⟨((List.finRange n).take (n-2)).flatMap (returnChunk μ p s b),
    returnMove μ p s b i,?_,?_⟩
  · dsimp [returnMove,i,n]
    cases p <;> by_cases hw : (delta s b).1 = true <;>
      simp [returnPoint,returnPoints,evenReturnPoints,oddReturnPoints,
        sourceStoreY,hw,northShift,loCount,pos]
  · rw [nativeReturnPath_eq_chunks]
    have he := List.take_append_drop (n-2) (List.finRange n)
    rw [hd] at he
    change (List.finRange n).flatMap _ = _
    rw [←he]
    simp [List.flatMap_append,hc i (Or.inl rfl),hc j (Or.inr rfl),j]

/-- The parity-selected LO tail follows at the actual station cut, with no
external predecessor or vacancy assumption. -/
theorem throughLo_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughLo μ p s b) := by
  obtain ⟨retPre,prev,hprev,hret⟩ := return_last_two μ p s b
  let pre := throughReturn μ p s b
  let last := returnMove μ p s b (lastReturnIndex p (delta s b).1)
  have hs : pre = pre.dropLast ++ [last] := by
    simp [pre,throughReturn,hret,last,List.append_assoc]
  apply fullLoPrefix_route S hstock hpositive μ p s b pre hs
    (stationInitial μ p s b final) (throughReturn_route S hstock hpositive μ p s b final)
  · change pos (6 - (loCount p : Int)) 1 0 ∈
      DelayStructuralIndexedRoute.occupiedAfter (stationInitial μ p s b final) pre.dropLast
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    right
    rw [←hprev]
    simp [pre,throughReturn,hret,List.append_assoc]
  · intro i
    let tail := last :: (loPiece μ p (delta s b).2 ++
      guidePiece μ p (delta s b).2 ++ [forkMove μ p s b])
    have hshape : wholeStation μ p s b = pre.dropLast ++ tail := by
      change (pre ++ loPiece μ p (delta s b).2) ++
        guidePiece μ p (delta s b).2 ++ [forkMove μ p s b] = _
      conv_lhs => rw [hs]
      simp [tail,List.append_assoc]
    apply actual_suffix_vacant μ p s b final pre.dropLast tail hshape
    simp [tail,loPiece]

private theorem occupied_dropLast_subset (A : Finset (Position 3))
    (xs : List (PhysicalMove 3 Label)) :
    Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A xs.dropLast ⊆ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A xs := by
  induction xs generalizing A with
  | nil => exact Finset.Subset.refl _
  | cons x xs ih =>
    cases xs with
    | nil => exact Finset.subset_insert x.1 A
    | cons y ys => exact ih (insert x.1 A)

private theorem lo_last_split (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    throughLo μ p s b = (throughLo μ p s b).dropLast ++
      [lastLoMove μ p (delta s b).2] := by
  cases p with
  | even =>
    change throughReturn μ .even s b ++
        [loMove μ .even (delta s b).2 ⟨0, by decide⟩,
         loMove μ .even (delta s b).2 ⟨1, by decide⟩,
         loMove μ .even (delta s b).2 ⟨2, by decide⟩] =
      (throughReturn μ .even s b ++
        [loMove μ .even (delta s b).2 ⟨0, by decide⟩,
         loMove μ .even (delta s b).2 ⟨1, by decide⟩,
         loMove μ .even (delta s b).2 ⟨2, by decide⟩]).dropLast ++
        [loMove μ .even (delta s b).2 ⟨2, by decide⟩]
    simp
  | odd =>
    change throughReturn μ .odd s b ++
        [loMove μ .odd (delta s b).2 ⟨0, by decide⟩] =
      (throughReturn μ .odd s b ++
        [loMove μ .odd (delta s b).2 ⟨0, by decide⟩]).dropLast ++
        [loMove μ .odd (delta s b).2 ⟨0, by decide⟩]
    simp

/-- The complete 63-cell guide is reached from the actual station cut. -/
theorem throughGuide_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (throughGuide μ p s b) := by
  let A := stationInitial μ p s b final
  let pre := throughLo μ p s b
  have hs := lo_last_split μ p s b
  have hvac : ∀ m ∈ guidePiece μ p (delta s b).2,
      m.1 ∉ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre.dropLast := by
    intro m hm hmem
    apply actual_suffix_vacant μ p s b final pre
      (guidePiece μ p (delta s b).2 ++ [forkMove μ p s b])
      (by simp [wholeStation,throughGuide,pre,List.append_assoc]) m (List.mem_append_left _ hm)
    exact occupied_dropLast_subset A pre hmem
  have hprev : pos 6 1 0 ∈ Tile.Section4.U4.DelayStructuralLoRoute.occupiedAfter A pre.dropLast := by
    change pos 6 1 0 ∈ DelayStructuralIndexedRoute.occupiedAfter A pre.dropLast
    rw [DelayStructuralIndexedRoute.mem_occupiedAfter]
    right
    apply List.mem_map.mpr
    cases p with
    | even =>
      let a := loMove μ .even (delta s b).2 ⟨0, by decide⟩
      let c := loMove μ .even (delta s b).2 ⟨2, by decide⟩
      let m := loMove μ .even (delta s b).2 ⟨1, by decide⟩
      have hm : m.1 = pos 6 1 0 := by simp [m,loMove,loCount,pos]
      have hpiece : loPiece μ .even (delta s b).2 = [a,m,c] := by rfl
      refine ⟨m, ?_, hm⟩
      change m ∈ (throughReturn μ .even s b ++ loPiece μ .even (delta s b).2).dropLast
      rw [hpiece]
      simp
    | odd =>
      obtain ⟨retPre,prev,hprev,hret⟩ := return_last_two μ .odd s b
      have hp : (returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1)).1 = pos 6 1 0 := by
        by_cases hw : (delta s b).1 = true <;>
          simp [returnMove,lastReturnIndex,returnPoint,returnPoints,oddReturnPoints,
            sourceStoreY,hw,northShift,pos]
      let m := loMove μ .odd (delta s b).2 ⟨0, by decide⟩
      have hpiece : loPiece μ .odd (delta s b).2 = [m] := by rfl
      have hmem : ∃ x, (pos 6 1 0,x) ∈ throughReturn μ .odd s b := by
        refine ⟨(returnMove μ .odd s b (lastReturnIndex .odd (delta s b).1)).2, ?_⟩
        rw [← hp]
        simp [throughReturn,hret]
      rcases hmem with ⟨x, hx⟩
      refine ⟨(pos 6 1 0, x), ?_, rfl⟩
      change (pos 6 1 0, x) ∈
        (throughReturn μ .odd s b ++ loPiece μ .odd (delta s b).2).dropLast
      rw [hpiece]
      simpa using hx
  have hent := fullGuideEntrancePrefix_route S hstock hpositive μ p s b pre hs A
    (throughLo_route S hstock hpositive μ p s b final) hprev
    (hvac (firstGuideMove μ p (delta s b).2) (by
      apply List.mem_map.mpr
      exact ⟨0,by simp,rfl⟩))
  apply fullGuidePrefix_route S hstock hpositive μ p s b A pre hs hent
  intro m hm
  exact hvac m (List.mem_of_mem_drop hm)

/-- The entire source station, including its fork, satisfies the exact
consumer route at the driver's initial carried and parent blockers. -/
theorem wholeStation_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (stationInitial μ p s b final)
      (wholeStation μ p s b) := by
  apply fullForkPrefix_route S hstock hpositive μ p s b (throughLo μ p s b)
    (stationInitial μ p s b final)
    (throughGuide_route S hstock hpositive μ p s b final)
  intro hmem
  have hf := actual_suffix_vacant μ p s b final (throughGuide μ p s b)
    [forkMove μ p s b] rfl (forkMove μ p s b) (by simp)
  apply hf
  exact occupied_dropLast_subset _ (throughGuide μ p s b) hmem

/-- Source station route in the actual Driver.template interface. -/
theorem driver_template_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      ((driver μ p).carried s b final ∪ (driver μ p).parent s b final)
      ((driver μ p).template s b) := by
  rw [←wholeStation_template]
  exact wholeStation_route S hstock hpositive μ p s b final

#print axioms wholeStation_route
#print axioms driver_template_route

#print axioms throughGuide_route

#print axioms throughLo_route

#print axioms throughReturn_route

#print axioms throughTerminal_route

#print axioms readerCorner_route
#print axioms runTerminal_route

#print axioms wholeStation_template
#print axioms station_initial_vacant
#print axioms wholeStation_nodup
#print axioms suffix_vacant
end Tile.Section4.U4.DelayStructuralStationRoute
