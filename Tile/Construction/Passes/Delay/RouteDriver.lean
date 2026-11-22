/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SegmentConsumer
public import Tile.Construction.Passes.Driver

@[expose] public section


/-! The source reset-segment driver, with all seven obligations discharged
from family-local fibres and source-coordinate bounds. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.RouteDriver
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute
open Tile.Construction.Passes.Delay.SegmentStarts Tile.Construction.Passes.Delay.SegmentIndexed
open Tile.Construction.Passes.Delay.SegmentConsumer Tile.Construction.Passes.Delay.Inventory

def routeDriver (μ : Mode) (p : Parity) (s : DState) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := pos 32 0 0
  template := fun first _ => segmentPiece μ p (keyOf s) first 31 0
  first := fun first _ => lowerMove μ p (keyOf s) first (lowerZero first)
  exit := fun _ _ final => segmentExitMove μ p s final
  carried := fun _ _ final => {if final then pos (-1) 8 4 else pos (-1) 8 6}
  parent := fun _ _ _ => {pos 31 8 5}
  live := fun _ _ => true

private theorem lower_boundary_bounds (first : Bool) :
    ∀ i : Fin (lowerPoints 31 0 first).length,
      -1 ≤ lowerPosition first i 0 ∧ lowerPosition first i 0 ≤ 32 ∧
      (lowerPosition first i 0 ≤ 0 → lowerPosition first i 2 = 5) ∧
      (31 ≤ lowerPosition first i 0 → lowerPosition first i 2 ≠ 5) := by
  cases first <;> decide

/-- Only z=5 occurs on the low x boundary; z=5 is absent on the high
boundary. Along with x bounds, this separates translated adjacent segments. -/
theorem segment_boundary_bounds (first : Bool) (q : Position 3)
    (hq : q ∈ segmentPositions first) :
    -1 ≤ q 0 ∧ q 0 ≤ 32 ∧ (q 0 ≤ 0 → q 2 = 5) ∧ (31 ≤ q 0 → q 2 ≠ 5) := by
  simp only [segmentPositions,List.mem_append,or_assoc] at hq
  rcases hq with hlow | hwest | hfork
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hlow
    exact lower_boundary_bounds first i
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hwest
    have hib : (i.val : Int) ≤ 29 := by exact_mod_cast (show i.val ≤ 29 by omega)
    have hia : (0 : Int) ≤ i.val := by exact_mod_cast Nat.zero_le i.val
    dsimp [pos]
    omega
  · simp only [List.mem_singleton] at hfork
    subst q
    decide

private theorem template_bounds (μ : Mode) (p : Parity) (s : DState)
    (first b : Bool) (q : PhysicalMove 3 Label)
    (hq : q ∈ (routeDriver μ p s).template first b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 32 ∧ (q.1 0 ≤ 0 → q.1 2 = 5) ∧
      (31 ≤ q.1 0 → q.1 2 ≠ 5) := by
  have hp := List.mem_map_of_mem (f := Prod.fst) hq
  change q.1 ∈ (segmentPiece μ p (keyOf s) first 31 0).map Prod.fst at hp
  rw [segmentPiece_positions] at hp
  exact segment_boundary_bounds first q.1 hp

set_option backward.isDefEq.respectTransparency false in
/-- The exact structural counterpart of the reset-route consumer's seven
Driver obligations. Its key is witnessed by the actual source DState. -/
theorem route_obligations (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    (routeDriver μ p s).Obligations S (canonicalIndex S.tileSet) where
  head_first := by
    intro first b
    have hn : 0 < (lowerPoints 31 0 first).length := by rw [lower_length]; decide
    have hh : (lowerPiece μ p (keyOf s) first 31 0).head? =
        some (lowerMove μ p (keyOf s) first (lowerZero first)) := by
      simp [lowerPiece,List.head?_map,List.head?_eq_getElem?,List.finRange,
        List.getElem?_ofFn,hn,lowerMove,lowerPosition,lowerZero]
    simpa [routeDriver,segmentPiece,List.head?_append,hh] using hh
  nodup := by
    intro first b final hlive
    exact sourceMoves_nodup μ p s first final
  route := by
    intro first b final hlive
    have h := segment_route_ok S hstock hpositive μ p s hs first final
    have hc : (routeDriver μ p s).carried first b final ∪
        (routeDriver μ p s).parent first b final = segmentInitial final := by
      ext q
      simp [routeDriver,segmentInitial,or_comm]
    rw [hc]
    exact h
  exit_nonfinal := by
    intro first b b'
    change lowerMove μ p (keyOf s) false (lowerZero false) =
      translateMove (pos 32 0 0) (segmentExitMove μ p s false)
    simp only [lowerMove,segmentExitMove,Bool.false_eq_true,ite_false,translateMove]
    congr 1
    ext i
    fin_cases i <;> decide
  parent_produced := by
    intro first b b' final q hq
    change q ∈ ({pos 31 8 5} : Finset (Position 3)) at hq
    simp only [Finset.mem_singleton] at hq
    subst q
    refine ⟨(pos (-1) 8 5,middleForkTile μ p (keyOf s)),?_,?_⟩
    · change _ ∈ segmentPiece μ p (keyOf s) first 31 0
      simp [segmentPiece]
    · change pos 31 8 5 = Position.translate (pos 32 0 0) (pos (-1) 8 5)
      ext i
      fin_cases i <;> decide
  separated := by
    intro j hj first b first' b' q hq q' hq' heq
    obtain ⟨hlo,hhi,hleft,hright⟩ := template_bounds μ p s first b q hq
    obtain ⟨hlo',hhi',hleft',hright'⟩ := template_bounds μ p s first' b' q' hq'
    have hx := congrFun heq 0
    have hz := congrFun heq 2
    simp [Position.translate_apply,Driver.origin_apply,routeDriver,pos] at hx hz
    have hj' : (1 : Int) ≤ j := by exact_mod_cast hj
    have hlow : q.1 0 ≤ 0 := by omega
    have hhigh : 31 ≤ q'.1 0 := by omega
    exact hright' hhigh (by have h := hleft hlow; omega)
  exit_separated := by
    intro j hj first b first' b' hlive q hq heq
    obtain ⟨hlo,hhi,hleft,hright⟩ := template_bounds μ p s first b q hq
    have hx := congrFun heq 0
    simp [Position.translate_apply,Driver.origin_apply,routeDriver,segmentExitMove,pos] at hx
    have hj' : (1 : Int) ≤ j := by exact_mod_cast hj
    omega

#print axioms segment_boundary_bounds
#print axioms route_obligations
end Tile.Construction.Passes.Delay.RouteDriver
