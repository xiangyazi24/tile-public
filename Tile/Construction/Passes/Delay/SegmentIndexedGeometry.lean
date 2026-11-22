/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SegmentIndexed

@[expose] public section


/-! Coordinate certificates for the indexed source segment. The lower and
west/fork ranges keep source-coordinate reduction bounded; their results
feed the same physical route induction. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.SegmentIndexedGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentIndexed

/-- Direct coordinate lookup, equivalent to the source position list. -/
def indexedPosition (first final : Bool) (n : Nat) : Position 3 :=
  if h : n < (lowerPoints 31 0 first).length then lowerPosition first ⟨n,h⟩
  else if n < 77 then pos (29-((n-47 : Nat) : Int)) 8 5
  else if n = 77 then pos (-1) 8 5
  else if final then pos (-1) 8 6 else pos (-1) 8 4

theorem segmentPosition_eq (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n = indexedPosition first final n := by
  -- Projection is independent of control; instantiate the universal source
  -- lookup theorem once, then discard its tile component.
  rw [← sourceMove_position .D .even Tile.Construction.Passes.Delay.Control.initial first final n]
  by_cases hl : n < (lowerPoints 31 0 first).length
  · rw [sourceMove_lower .D .even Tile.Construction.Passes.Delay.Control.initial first final ⟨n,hl⟩]
    simp only [Tile.Construction.Passes.Delay.SegmentRoute.lowerMove,indexedPosition,hl,dite_true]
  · have hn47 : ¬n < 47 := by simpa only [lower_length] using hl
    by_cases hw : n < 77
    · have hi : n-47 < 30 := by omega
      have he : 47+(n-47) = n := by omega
      have hlookup := sourceMove_west .D .even Tile.Construction.Passes.Delay.Control.initial first
          final ⟨n-47,hi⟩
      simp only [he] at hlookup
      rw [hlookup]
      simp only [indexedPosition,hl,dite_false,hw,ite_true]
    · have hc : n = 77 ∨ n = 78 := by omega
      rcases hc with rfl | rfl
      · rw [sourceMove_fork]
        simp [indexedPosition,lower_length]
      · rw [sourceMove_exit]
        cases final <;> simp [indexedPosition,lower_length,segmentExitMove]

private theorem lower_edge_geometry (first final : Bool) :
    ∀ n : Fin 47,
      nbr (indexedPosition first final n.val) (segmentOutput first final n.val) =
        indexedPosition first final (n.val+1) ∧
      nbr (indexedPosition first final n.val) (segmentInput first n.val) =
        (if n.val = 0 then pos 31 8 5 else indexedPosition first final (n.val-1)) := by
  cases first <;> cases final <;> decide

private theorem west_fork_edge_geometry (first final : Bool) :
    ∀ n : Fin 31,
      nbr (indexedPosition first final (47+n.val)) (segmentOutput first final (47+n.val)) =
        indexedPosition first final (47+n.val+1) ∧
      nbr (indexedPosition first final (47+n.val)) (segmentInput first (47+n.val)) =
        indexedPosition first final (47+n.val-1) := by
  cases first <;> cases final <;> decide

/-- Every edge of the exact indexed source list has its intended unit
neighbor and occupied predecessor, including the selected exit. -/
theorem segment_edge_geometry (first final : Bool) (n : Nat) (hn : n < 78) :
    nbr (segmentPosition first final n) (segmentOutput first final n) =
      segmentPosition first final (n+1) ∧
    nbr (segmentPosition first final n) (segmentInput first n) =
      (if n = 0 then pos 31 8 5 else segmentPosition first final (n-1)) := by
  rw [segmentPosition_eq first final n (by omega),
    segmentPosition_eq first final (n+1) (by omega),
    segmentPosition_eq first final (n-1) (by omega)]
  by_cases hl : n < 47
  · exact lower_edge_geometry first final ⟨n,hl⟩
  · have hw : n-47 < 31 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he,show n ≠ 0 by omega,↓reduceIte] using
      west_fork_edge_geometry first final ⟨n-47,hw⟩

private theorem lower_initial_vacant (first final : Bool) :
    ∀ n : Fin 47, indexedPosition first final n.val ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

private theorem west_fork_exit_initial_vacant (first final : Bool) :
    ∀ n : Fin 32, indexedPosition first final (47+n.val) ∉ segmentInitial final := by
  cases first <;> cases final <;> decide

theorem segment_initial_vacant (first final : Bool) (n : Nat) (hn : n < 79) :
    segmentPosition first final n ∉ segmentInitial final := by
  rw [segmentPosition_eq first final n hn]
  by_cases hl : n < 47
  · exact lower_initial_vacant first final ⟨n,hl⟩
  · have hw : n-47 < 32 := by omega
    have he : 47+(n-47) = n := by omega
    simpa only [he] using west_fork_exit_initial_vacant first final ⟨n-47,hw⟩

#print axioms segment_edge_geometry
#print axioms segment_initial_vacant
end Tile.Construction.Passes.Delay.SegmentIndexedGeometry
