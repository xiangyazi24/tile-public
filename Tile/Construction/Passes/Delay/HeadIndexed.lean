/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.HeadReceivers
public import Tile.Construction.Passes.Delay.ExitReceivers
public import Tile.Construction.Passes.Delay.IndexedRoute

@[expose] public section


/-! The exact head source list, followed by its next-generation reader.
The indexed presentation serves the shared range-route induction. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.HeadIndexed
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.HeadGeometry
open Tile.Construction.Passes.Delay.StageGeometry

def headExit (μ : Mode) (p : Parity) (s : DState) : PhysicalMove 3 Label :=
  (pos (-1) 18 1, Tile.Construction.Passes.Delay.Driver.luTile μ p.flip (nextState (keyOf s)))

def sourceMoves (μ : Mode) (p : Parity) (s : DState) : List (PhysicalMove 3 Label) :=
  headPiece μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 ++ [headExit μ p s]

def sourceMove (μ : Mode) (p : Parity) (s : DState) (n : Nat) : PhysicalMove 3 Label :=
  ((sourceMoves μ p s)[n]?).getD (headExit μ p s)

theorem sourceMoves_length (μ : Mode) (p : Parity) (s : DState) :
    (sourceMoves μ p s).length = 52 := by simp [sourceMoves,headPiece,head_length]

theorem sourceMoves_eq_range (μ : Mode) (p : Parity) (s : DState) :
    sourceMoves μ p s = (List.range 52).map (sourceMove μ p s) := by
  apply List.ext_getElem
  · simp [sourceMoves_length]
  · intro n hn hm
    simp only [List.getElem_map,List.getElem_range]
    simp [sourceMove,List.getElem?_eq_getElem,hn]

private theorem map_getD {α β : Type*} (f : α → β) (xs : List α) (n : Nat) (d : α) :
    f ((xs[n]?).getD d) = (((xs.map f)[n]?).getD (f d)) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n


def routePosition (n : Nat) : Position 3 :=
  (((headGeom ++ [pos (-1) 18 1])[n]?).getD (pos (-1) 18 1))

theorem sourceMove_position (μ : Mode) (p : Parity) (s : DState) (n : Nat) :
    (sourceMove μ p s n).1 = routePosition n := by
  unfold sourceMove
  rw [map_getD Prod.fst]
  simp only [sourceMoves,List.map_append,headPiece_positions,List.map_singleton]
  rfl

theorem sourceMove_head (μ : Mode) (p : Parity) (s : DState)
    (i : Fin (headPoints (-1) 0).length) :
    sourceMove μ p s i.val =
      (headPosition i,headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 i) := by
  simp [sourceMove,sourceMoves,headPiece,List.getElem?_append,
    List.finRange,List.getElem?_ofFn,i.isLt,headPosition,pointPosition]

theorem sourceMove_exit (μ : Mode) (p : Parity) (s : DState) :
    sourceMove μ p s 51 = headExit μ p s := by
  simp [sourceMove,sourceMoves,headPiece,List.getElem?_append,head_length]

theorem sourceMoves_nodup (μ : Mode) (p : Parity) (s : DState) :
    ((sourceMoves μ p s).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,headPiece_positions,List.map_singleton]
  exact head_exit_nodup

/-- Distinct valid indices cannot collide in the actual source route. -/
theorem sourceMove_position_injective (μ : Mode) (p : Parity) (s : DState)
    (i j : Nat) (hi : i < 52) (hj : j < 52)
    (heq : (sourceMove μ p s i).1 = (sourceMove μ p s j).1) :
    i = j := by
  have hi' : i < (sourceMoves μ p s).length := by simpa [sourceMoves_length] using hi
  have hj' : j < (sourceMoves μ p s).length := by simpa [sourceMoves_length] using hj
  simp only [sourceMove,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
      at heq
  have hnodup := sourceMoves_nodup μ p s
  apply (hnodup.getElem_inj_iff (hi := by simpa only [List.length_map] using hi')
    (hj := by simpa only [List.length_map] using hj')).mp
  rw [List.getElem_map,List.getElem_map]
  exact heq

/-- The route never revisits its initially occupied fork parent. -/
theorem route_initial_vacant : ∀ n : Fin 52, routePosition n.val ≠ pos (-1) 8 5 := by
  decide

#print axioms sourceMoves_eq_range
#print axioms sourceMove_head
#print axioms sourceMoves_nodup
#print axioms sourceMove_position_injective
end Tile.Construction.Passes.Delay.HeadIndexed
