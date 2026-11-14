/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralNorthRun

@[expose] public section


/-! Structural induction over native north-run prefixes. The route stops at
the final patched row; its outgoing storeBridge handoff is not included. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FanStructuralNorthRunRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStore Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralNorthRunReceivers Tile.Section4.U4.FanStructuralNorthRun

/-- Natural-index form of the source row grammar, used only below the run
length in route statements. It agrees with nativeRunMove on valid indices. -/
def move (p : Parity) (s : State) (b : Bool) (i : Nat) : Position 3 × PhysicalTile 3 Label :=
  (runPos p b i, changedStoreTile p s b (runPos p b i)
    (tile2 ym (.north (.northPath (transition p s b) i))
      yp (.north (.northPath (transition p s b) (i+1)))))

/-- The induction grammar is the actual native source move at every valid index. -/
theorem move_eq_native (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    move p s b i.val = nativeRunMove p s b i := rfl

/-- Occupied predecessor corner and earlier source run rows. -/
def occupied (p : Parity) (b : Bool) (k : Nat) : Finset (Position 3) :=
  insert (pos (storeX p) (sourceStartY b) 2) ((Finset.range k).image (runPos p b))

/-- Strictly increasing source y coordinates give successor vacancy. -/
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
    change sourceStartY b + 1 + (j : Int) = sourceStartY b + 1 + ((i+1 : Nat) : Int) at h
    omega

/-- The previous row, or the north corner at index zero, blocks the ym face. -/
theorem previous_occupied (p : Parity) (b : Bool) (i : Nat) :
    nbr (runPos p b i) ym ∈ occupied p b i := by
  by_cases hz : i = 0
  · subst i
    have he : nbr (runPos p b 0) ym = pos (storeX p) (sourceStartY b) 2 := by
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

/-- Advancing one row inserts exactly its source position. -/
theorem occupied_succ (p : Parity) (b : Bool) (i : Nat) :
    occupied p b (i+1) = insert (runPos p b i) (occupied p b i) := by
  have hr : Finset.range (i+1) = insert i (Finset.range i) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_insert]
    omega
  simp [occupied,hr,Finset.insert_comm]

/-- Source y ordering supplies both geometric premises of each interior step. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1))
    (hi : i.val + 1 < northRunCount b (output s b).1) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied p b i.val)
      ⟨move p s b i.val,yp,move p s b (i.val+1)⟩ := by
  exact interior_localStep S hstock hpos p s b i hi (occupied p b i.val)
    (next_vacant p b i.val) (previous_occupied p b i.val)

/-- Bounded suffix induction checks every edge between actual native rows.
The upper bound excludes any outgoing edge of the final row. -/
theorem range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool)
    (n k : Nat) (hbound : k+n ≤ northRunCount b (output s b).1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p b k)
      ((List.range' k n).map (move p s b)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet) (occupied p b k)
        ⟨move p s b k,out,move p s b (k+1)⟩) ∧ _
      constructor
      · have hk : k < northRunCount b (output s b).1 := by omega
        have hnext : k+1 < northRunCount b (output s b).1 := by omega
        exact ⟨yp,source_localStep S hstock hpos p s b ⟨k,hk⟩ hnext⟩
      · have hb : k+1+(n+1) ≤ northRunCount b (output s b).1 := by omega
        have h := ih (k+1) hb
        simpa only [occupied_succ,List.range'_succ,List.map_cons,move] using h

/-- Every take-prefix of the actual native run is a route from the occupied
north corner. At full length this stops at the patched final run row. -/
theorem take_prefix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (m : Nat)
    (hm : m ≤ northRunCount b (output s b).1) :
    RouteOK S (canonicalIndex S.tileSet) {pos (storeX p) (sourceStartY b) 2}
      (((List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b)).take m) := by
  have h := range_route S hstock hpos p s b m 0 (by omega)
  have heq : (List.range' 0 m).map (move p s b) =
      (((List.finRange (northRunCount b (output s b).1)).map (nativeRunMove p s b)).take m) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hm]
    · intro i h₁ h₂
      simp [List.getElem_take,move,nativeRunMove,rawRunMove,northRunTile,transitionOf]
  simpa only [heq,occupied,Finset.range_zero,Finset.image_empty,Finset.insert_empty] using h

#print axioms source_localStep
#print axioms range_route
#print axioms take_prefix_route
end Tile.Section4.U4.FanStructuralNorthRunRoute
