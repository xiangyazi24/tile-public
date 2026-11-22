/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.TerminalTail

@[expose] public section


/-! The bounded terminal suffix route consumed by nativeStorePiece_route.
The final patched DST is the sentinel of this component; its outgoing excursion
edge is checked by the following component. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.TerminalTailRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.TerminalTailReceivers
open Tile.Construction.Passes.Fan.TerminalTail

/-- Source prefix before the third terminal tile. -/
def initial (p : Parity) (s : State) (b : Bool) : Finset (Position 3) :=
  insert (Tile.Construction.Passes.Fan.TerminalSecond.currentMove p s b).1
    (Tile.Construction.Passes.Fan.TerminalSecond.occupied p s b)

/-- Earlier suffix rows are added to the source store prefix. -/
def occupied (p : Parity) (s : State) (b : Bool) (k : Nat) : Finset (Position 3) :=
  initial p s b ∪ (Finset.range k).image (fun j => (currentMove p s b j).1)

/-- Suffix targets leave the earlier store prefix's x column. -/
theorem initial_vacant (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : (nextMove p s b k).1 ∉ initial p s b := by
  have hn (y z : Int) : (nextMove p s b k).1 ≠ pos (storeX p) y z := by
    intro he
    have hx := congrFun he (0 : Fin 3)
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals norm_num [nextMove,rawNextMove,northShift,pos,storeX] at hx
  have hsecond : (nextMove p s b k).1 ≠ (Tile.Construction.Passes.Fan.TerminalSecond.currentMove p s
      b).1 := by
    intro he
    have hx := congrFun he (0 : Fin 3)
    cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
    all_goals interval_cases k
    all_goals norm_num [nextMove,rawNextMove,northShift,pos,
      Tile.Construction.Passes.Fan.TerminalSecond.currentMove,
          Tile.Construction.Passes.Fan.TerminalFirstReceivers.nextMove] at hx
  intro hm
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hsecond he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  rcases Finset.mem_insert.mp hm with he | hm
  · exact hn _ _ he
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
  exact hn _ _ he.symm

/-- Each next suffix row differs from every already consumed suffix row. -/
theorem next_vacant (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : (nextMove p s b k).1 ∉ occupied p s b k := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact initial_vacant p s b k hk hm
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
  have hjk := Finset.mem_range.mp hj
  have hx := congrFun he (0 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
  all_goals interval_cases k
  all_goals interval_cases j
  all_goals first
    | solve | norm_num [currentMove,nextMove,rawNextMove,northShift,pos,
        Tile.Construction.Passes.Fan.TerminalSecondReceivers.nextMove] at hx
    | (change (2 : Int) = 0 at hz; omega)

private theorem range_succ (k : Nat) : Finset.range (k+1) = insert k (Finset.range k) := by
  ext j
  simp only [Finset.mem_range,Finset.mem_insert]
  omega

/-- The reverse face always points to a previously occupied terminal row. -/
theorem back_mem (p : Parity) (s : State) (b : Bool)
    (k : Nat) (hk : k < count p) : (backMove p s b k).1 ∈ occupied p s b k := by
  cases p <;> simp only [count,Bool.false_eq_true,↓reduceIte] at hk
  all_goals interval_cases k
  all_goals simp [occupied,initial,backMove,currentMove,range_succ,
    Tile.Construction.Passes.Fan.TerminalSecond.currentMove]

/-- Advancing the route adds exactly its current source tile. -/
theorem occupied_succ (p : Parity) (s : State) (b : Bool) (k : Nat) :
    occupied p s b (k+1) = insert (currentMove p s b k).1 (occupied p s b k) := by
  ext x
  simp [occupied,range_succ,or_assoc,or_left_comm,or_comm]

/-- The source-prefix certificate for each bounded suffix edge. -/
theorem source_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (k : Nat) (hk : k < count p) :
    LocalStepOK S (canonicalIndex S.tileSet) (occupied p s b k)
      ⟨currentMove p s b k,out p k,currentMove p s b (k+1)⟩ := by
  simpa only [currentMove,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,
    Nat.add_sub_cancel] using
    localStep S hstock hpos p s b k hk _ (next_vacant p s b k hk) (back_mem p s b k hk)

/-- Bounded route induction, ending at the patched final terminal row. -/
theorem range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) (n k : Nat) (hbound : k+n ≤ count p + 1) :
    RouteOK S (canonicalIndex S.tileSet) (occupied p s b k)
      ((List.range' k n).map (currentMove p s b)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ d, LocalStepOK S (canonicalIndex S.tileSet) (occupied p s b k)
        ⟨currentMove p s b k,d,currentMove p s b (k+1)⟩) ∧ _
      constructor
      · exact ⟨out p k,source_localStep S hstock hpos p s b k (by omega)⟩
      · have h := ih (k+1) (by omega)
        simpa only [occupied_succ,List.range'_succ,List.map_cons] using h

/-- The remaining terminal suffix, with its true native final tile. -/
theorem suffix_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (s : State) (b : Bool) :
    RouteOK S (canonicalIndex S.tileSet) (initial p s b)
      ((List.range' 0 (count p + 1)).map (currentMove p s b)) := by
  simpa [occupied] using range_route S hstock hpos p s b (count p+1) 0 (by omega)

#print axioms source_localStep
#print axioms suffix_route
end Tile.Construction.Passes.Fan.TerminalTailRoute
