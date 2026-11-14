/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStoreRun

@[expose] public section


/-! Structural RouteOK induction over the actual DELAY native north-run.
The last patched row is included, and the store bridge handoff follows it. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStoreRunRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralStation
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralStoreRun
open Tile.Section4.U4.DelayStructuralStoreBridge0

def runPos (p : Parity) (b : Bool) (i : Nat) : Position 3 :=
  pos (storeX p) (sourceStartY b + 1 + (i : Int)) 2

def move (μ : Mode) (p : Parity) (s : DState) (b : Bool) (i : Nat) :
    PhysicalMove 3 Label :=
  (runPos p b i,
    changedStoreTile μ p s b (runPos p b i)
      (tile2 ym (.north μ (.northPath (transitionOf p s b) i))
        yp (.north μ (.northPath (transitionOf p s b) (i+1)))))

theorem move_eq_runMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    move μ p s b i.val = runMove μ p s b i := by
  apply Prod.ext
  · simpa [move,runPos] using (runMove_position μ p s b i).symm
  · rfl

def occupied (p : Parity) (b : Bool) (k : Nat) : Finset (Position 3) :=
  insert (pos (storeX p) (sourceStartY b) 2)
    ((Finset.range k).image (runPos p b))

private theorem run_next (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) yp = runPos p b (i+1) := by
  ext k
  fin_cases k <;> norm_num [runPos,nbr,Position.translate,
    Direction.step,AxisSign.coefficient,yp,pos] <;> omega

theorem next_vacant (p : Parity) (b : Bool) (i : Nat) :
    runPos p b (i+1) ∉ occupied p b i := by
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + ((i+1 : Nat) : Int) = sourceStartY b at h
    omega
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
    have hj' := Finset.mem_range.mp hj
    have h := congrFun he (1 : Fin 3)
    change sourceStartY b + 1 + (j : Int) =
      sourceStartY b + 1 + ((i+1 : Nat) : Int) at h
    omega

theorem previous_occupied (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) ym ∈ occupied p b i := by
  by_cases hz : i = 0
  · subst i
    have he : nbr (runPos p b 0) ym =
        pos (storeX p) (sourceStartY b) 2 := by
      cases p <;> cases b <;> decide
    simp [he,occupied]
  · have hnext := run_next p b (i-1)
    have he : i-1+1 = i := by omega
    rw [he] at hnext
    have hprev : nbr (runPos p b i) ym = runPos p b (i-1) := by
      rw [←hnext]
      exact nbr_nbr_opposite _ yp
    rw [hprev]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i-1,by simp only [Finset.mem_range]; omega,rfl⟩

theorem occupied_succ (p : Parity) (b : Bool) (i : Nat) :
    occupied p b (i+1) = insert (runPos p b i) (occupied p b i) := by
  have hr : Finset.range (i+1) = insert i (Finset.range i) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_insert]
    omega
  simp [occupied,hr,Finset.insert_comm]

theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1))
    (hi : i.val + 1 < northRunCount b (delta s b).1) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied p b i.val)
      ⟨move μ p s b i.val, yp, move μ p s b (i.val+1)⟩ := by
  have hstep := runMove_next_localStep S hstock hpos μ p s b i hi
    (occupied p b i.val) ?_ ?_
  · simpa only [move_eq_runMove μ p s b i,
      move_eq_runMove μ p s b ⟨i.val+1,hi⟩] using hstep
  · have hgeom : nbr (runPos p b i.val) ym =
        pos (storeX p) (sourceStartY b + (i.val : Int)) 2 := by
      ext k
      fin_cases k <;> norm_num [runPos,nbr,Position.translate,
        Direction.step,AxisSign.coefficient,ym,pos] <;> omega
    have h := previous_occupied p b i.val
    rw [hgeom] at h
    exact h
  · rw [←move_eq_runMove μ p s b ⟨i.val+1,hi⟩]
    exact next_vacant p b i.val

theorem range_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (n k : Nat) (hbound : k+n ≤ northRunCount b (delta s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p b k)
      ((List.range' k n).map (move μ p s b)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) (occupied p b k)
        ⟨move μ p s b k,out,move μ p s b (k+1)⟩) ∧ _
      constructor
      · have hk : k < northRunCount b (delta s b).1 := by omega
        have hnext : k+1 < northRunCount b (delta s b).1 := by omega
        exact ⟨yp,source_localStep S hstock hpos μ p s b ⟨k,hk⟩ hnext⟩
      · have hb : k+1+(n+1) ≤ northRunCount b (delta s b).1 := by omega
        have h := ih (k+1) hb
        simpa only [occupied_succ,List.range'_succ,List.map_cons,move] using h

theorem full_run_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      {pos (storeX p) (sourceStartY b) 2}
      ((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) := by
  have h := range_route S hstock hpos μ p s b
    (northRunCount b (delta s b).1) 0 (by omega)
  have heq : (List.range' 0 (northRunCount b (delta s b).1)).map
        (move μ p s b) =
      (List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < northRunCount b (delta s b).1 := by simpa using h₂
      simpa [List.getElem_finRange] using
        move_eq_runMove μ p s b ⟨i,hi⟩
  simpa only [heq,occupied,Finset.range_zero,Finset.image_empty,
    Finset.insert_empty] using h

private theorem run_end_y (b w : Bool) :
    sourceStartY b + 1 + (northRunCount b w : Int) = sourceStoreY w := by
  cases b <;> cases w <;> decide

private theorem source_bridge_localStep (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    LocalStepOK S (canonicalIndex S.tileSet)
      (occupied p b (northRunCount b (delta s b).1 - 1))
      ⟨move μ p s b (northRunCount b (delta s b).1 - 1),
        yp, storeBridge μ p s b⟩ := by
  let w := (delta s b).1
  let n := northRunCount b w
  have hn : 1 < n := northRunCount_gt_one b w
  have hlast : sourceStartY b + 1 + ((n-1 : Nat) : Int) =
      sourceStoreY w - 1 := by
    have he := run_end_y b w
    omega
  have hprev : pos (storeX p) (sourceStoreY w - 2) 2 ∈
      occupied p b (n-1) := by
    have h := previous_occupied p b (n-1)
    have he : nbr (runPos p b (n-1)) ym =
        pos (storeX p) (sourceStoreY w - 2) 2 := by
      ext k
      fin_cases k <;> norm_num [runPos,nbr,Position.translate,
        Direction.step,AxisSign.coefficient,ym,pos] <;> omega
    rw [he] at h
    exact h
  have hvacant : pos (storeX p) (sourceStoreY w) 2 ∉
      occupied p b (n-1) := by
    have h := next_vacant p b (n-1)
    have he : runPos p b ((n-1)+1) =
        pos (storeX p) (sourceStoreY w) 2 := by
      ext k
      fin_cases k <;> norm_num [runPos,pos] <;> omega
    rw [he] at h
    exact h
  have h := lastNorthRun_storeBridge_localStep S hstock hpos μ p s b
    (occupied p b (n-1)) hprev hvacant
  have he : move μ p s b (n-1) =
      (pos (storeX p) (sourceStoreY w - 1) 2,
        patchedLastNorthRunTile μ p s b) := by
    apply Prod.ext
    · simp [move,runPos,hlast]
    · apply funext
      intro e
      simp [move,runPos,patchedLastNorthRunTile,lastNorthRunIndex,
        northRunTile,hlast,n,w]
  change LocalStepOK S (canonicalIndex S.tileSet)
    (occupied p b (n-1))
    ⟨move μ p s b (n-1),yp,storeBridge μ p s b⟩
  rw [he]
  exact h

/-- The actual run induction includes its patched final row and the inserted
store bridge as one source-order RouteOK component. -/
theorem run_bridge_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (n k : Nat) (hbound : k+n = northRunCount b (delta s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p b k)
      ((List.range' k n).map (move μ p s b) ++ [storeBridge μ p s b]) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero =>
      have hk : k = northRunCount b (delta s b).1 - 1 := by omega
      subst k
      simp only [List.range',List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,RouteOK]
      exact ⟨⟨yp,source_bridge_localStep S hstock hpos μ p s b⟩,trivial⟩
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (occupied p b k)
        ⟨move μ p s b k,out,move μ p s b (k+1)⟩) ∧ _
      constructor
      · exact ⟨yp,source_localStep S hstock hpos μ p s b
          ⟨k,by omega⟩ (by change k+1 < _; omega)⟩
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (occupied p b k))
          ((List.range' (k+1) (n+1)).map (move μ p s b) ++
            [storeBridge μ p s b])
        rw [←occupied_succ]
        exact ih (k+1) (by omega)

private theorem bridge_prev_occupied (p : Parity) (b w : Bool) :
    pos (storeX p) (sourceStoreY w - 1) 2 ∈
      occupied p b (northRunCount b w) := by
  let n := northRunCount b w
  have hn := northRunCount_gt_one b w
  have hy : runPos p b (n-1) =
      pos (storeX p) (sourceStoreY w - 1) 2 := by
    have he := run_end_y b w
    ext k
    fin_cases k <;> norm_num [runPos,pos] <;> omega
  rw [←hy]
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨n-1,by simp only [Finset.mem_range]; omega,rfl⟩

private theorem firstTerminal_vacant (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    (firstTerminalNative μ p s b).1 ∉
      occupied p b (northRunCount b (delta s b).1) := by
  intro hm
  have htarget : (firstTerminalNative μ p s b).1 =
      pos (storeX p) (sourceStoreY (delta s b).1 + 1) 2 := rfl
  rw [htarget] at hm
  rcases Finset.mem_insert.mp hm with he | hm
  · have hy := congrFun he (1 : Fin 3)
    have hsmall : sourceStartY b ≤ 3 := by cases b <;> decide
    have hlarge : 16 ≤ sourceStoreY (delta s b).1 := by
      cases hw : (delta s b).1 <;> simp [sourceStoreY,hw]
    change sourceStoreY (delta s b).1 + 1 = sourceStartY b at hy
    omega
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
    have hlt := Finset.mem_range.mp hi
    have hy := congrFun he (1 : Fin 3)
    have hend := run_end_y b (delta s b).1
    change sourceStartY b + 1 + (i : Int) =
      sourceStoreY (delta s b).1 + 1 at hy
    omega

private theorem bridge_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      (occupied p b (northRunCount b (delta s b).1))
      [storeBridge μ p s b,firstTerminalNative μ p s b] := by
  simp only [RouteOK]
  exact ⟨⟨yp,storeBridge_firstTerminal_localStep S hstock hpos μ p s b _
    (bridge_prev_occupied p b (delta s b).1)
    (firstTerminal_vacant μ p s b)⟩,trivial⟩

/-- Actual source run, inserted bridge, and first translated terminal in one
structural RouteOK component. -/
theorem run_bridge_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (n k : Nat) (hbound : k+n = northRunCount b (delta s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p b k)
      ((List.range' k n).map (move μ p s b) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b]) := by
  induction n generalizing k with
  | zero =>
    have hk : k = northRunCount b (delta s b).1 := by omega
    subst k
    simpa only [List.range',List.map_nil,List.nil_append] using
      bridge_terminal_route S hstock hpos μ p s b
  | succ n ih =>
    cases n with
    | zero =>
      have hk : k = northRunCount b (delta s b).1 - 1 := by omega
      subst k
      simp only [List.range',List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,RouteOK]
      refine ⟨⟨yp,source_bridge_localStep S hstock hpos μ p s b⟩,?_⟩
      change RouteOK S (canonicalIndex S.tileSet)
        (insert (runPos p b (northRunCount b (delta s b).1 - 1))
          (occupied p b (northRunCount b (delta s b).1 - 1)))
        [storeBridge μ p s b,firstTerminalNative μ p s b]
      rw [←occupied_succ]
      simpa [show northRunCount b (delta s b).1 - 1 + 1 =
        northRunCount b (delta s b).1 by have h := northRunCount_gt_one b (delta s b).1; omega]
        using bridge_terminal_route S hstock hpos μ p s b
    | succ n =>
      rw [List.range'_succ,List.map_cons,List.cons_append]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (occupied p b k)
        ⟨move μ p s b k,out,move μ p s b (k+1)⟩) ∧ _
      constructor
      · exact ⟨yp,source_localStep S hstock hpos μ p s b
          ⟨k,by omega⟩ (by change k+1 < _; omega)⟩
      · change RouteOK S (canonicalIndex S.tileSet)
          (insert (runPos p b k) (occupied p b k))
          ((List.range' (k+1) (n+1)).map (move μ p s b) ++
            [storeBridge μ p s b,firstTerminalNative μ p s b])
        rw [←occupied_succ]
        exact ih (k+1) (by omega)

theorem full_run_bridge_terminal_route (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet)
      {pos (storeX p) (sourceStartY b) 2}
      (((List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b)) ++
        [storeBridge μ p s b,firstTerminalNative μ p s b]) := by
  have h := run_bridge_terminal_route S hstock hpos μ p s b
    (northRunCount b (delta s b).1) 0 (by omega)
  have heq : (List.range' 0 (northRunCount b (delta s b).1)).map
        (move μ p s b) =
      (List.finRange (northRunCount b (delta s b).1)).map
        (runMove μ p s b) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i < northRunCount b (delta s b).1 := by simpa using h₂
      simpa [List.getElem_finRange] using
        move_eq_runMove μ p s b ⟨i,hi⟩
  simpa only [heq,occupied,Finset.range_zero,Finset.image_empty,
    Finset.insert_empty] using h

#check range_route
#print axioms range_route
#check full_run_route
#print axioms full_run_route
#check run_bridge_route
#print axioms run_bridge_route
#check run_bridge_terminal_route
#print axioms run_bridge_terminal_route
#check full_run_bridge_terminal_route
#print axioms full_run_bridge_terminal_route

end Tile.Section4.U4.DelayStructuralStoreRunRoute
