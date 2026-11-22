/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.SegmentRoute
public import Tile.Construction.Passes.Delay.SegmentStarts

@[expose] public section


/-! A single indexed view of the exact source reset segment and selected
exit. The list is the source lower piece, west piece, middle fork and exit;
indices are only for route induction and never enter glue identities. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.SegmentIndexed
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SegmentGeometry Tile.Construction.Passes.Delay.SegmentRoute
open Tile.Construction.Passes.Delay.SegmentStarts

/-- Nonfinal enters the next middle lower path; final enters the head.
Translation invariance permits canonical lower tile labels at x = 31. -/
def segmentExitMove (μ : Mode) (p : Parity) (s : DState) (final : Bool) : PhysicalMove 3 Label :=
  if final then
    (pos (-1) 8 6,headTile μ p (keyOf s) (nextLaunch μ p (keyOf s)) (-1) 0 headZero)
  else
    (pos (-1) 8 4,lowerTile μ p (keyOf s) false 31 0 (lowerZero false))

def segmentInitial (final : Bool) : Finset (Position 3) :=
  {pos 31 8 5,if final then pos (-1) 8 4 else pos (-1) 8 6}

def sourceMoves (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    List (PhysicalMove 3 Label) :=
  segmentPiece μ p (keyOf s) first 31 0 ++ [segmentExitMove μ p s final]

def sourceMove (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (n : Nat) : PhysicalMove 3 Label :=
  ((sourceMoves μ p s first final)[n]?).getD (segmentExitMove μ p s final)

theorem sourceMoves_length (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    (sourceMoves μ p s first final).length = 79 := by
  simp [sourceMoves,segmentPiece,lowerPiece,westPiece,lower_length]

/-- The induction enumerates precisely the source list, including its exit. -/
theorem sourceMoves_eq_range (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMoves μ p s first final = (List.range 79).map (sourceMove μ p s first final) := by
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

def segmentPosition (first final : Bool) (n : Nat) : Position 3 :=
  ((segmentPositions first ++ [if final then pos (-1) 8 6 else pos (-1) 8 4])[n]?).getD
    (if final then pos (-1) 8 6 else pos (-1) 8 4)

theorem sourceMove_position (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (n : Nat) :
    (sourceMove μ p s first final n).1 = segmentPosition first final n := by
  unfold sourceMove
  rw [map_getD Prod.fst]
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  cases final <;> rfl

/-- Source-index lookup for all lower cells at once. -/
theorem sourceMove_lower (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin (lowerPoints 31 0 first).length) :
    sourceMove μ p s first final i.val = lowerMove μ p (keyOf s) first i := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,List.finRange,List.getElem?_ofFn,i.isLt,lowerMove,lowerPosition]

theorem sourceMove_west (μ : Mode) (p : Parity) (s : DState) (first final : Bool)
    (i : Fin 30) :
    sourceMove μ p s first final (47+i.val) =
      (pos (29-(i.val : Int)) 8 5,westTile μ p (keyOf s) i) := by
  have h47 : ¬47+i.val < 47 := by omega
  have h77 : 47+i.val < 77 := by omega
  have h78 : 47+i.val < 78 := by omega
  have hlow : (lowerPiece μ p (keyOf s) first 31 0).length = 47 := by
    simp [lowerPiece,lower_length]
  have hwest : (westPiece μ p (keyOf s) 31 0).length = 30 := by simp [westPiece]
  simp only [sourceMove,sourceMoves,segmentPiece,List.getElem?_append,
    List.length_append,List.length_cons,List.length_nil,hlow,hwest]
  simp only [show 47+30+1 = 78 by decide,show 47+30 = 77 by decide,
    h78,h77,h47,↓reduceIte,Nat.add_sub_cancel_left]
  simp only [westPiece,List.getElem?_map,List.finRange,List.getElem?_ofFn,
    i.isLt,↓reduceDIte,Option.map_some,Option.getD_some]
  rfl

theorem sourceMove_fork (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 77 = (pos (-1) 8 5,middleForkTile μ p (keyOf s)) := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

theorem sourceMove_exit (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    sourceMove μ p s first final 78 = segmentExitMove μ p s final := by
  simp [sourceMove,sourceMoves,segmentPiece,lowerPiece,westPiece,
    List.getElem?_append,lower_length]

/-- The exact source list and selected exit inherit the coordinate Nodup
certificate; no separate abstract position list is supplied by the caller. -/
theorem sourceMoves_nodup (μ : Mode) (p : Parity) (s : DState) (first final : Bool) :
    ((sourceMoves μ p s first final).map Prod.fst).Nodup := by
  simp only [sourceMoves,List.map_append,segmentPiece_positions,List.map_singleton]
  have he : (segmentExitMove μ p s final).1 =
      (if final then pos (-1) 8 6 else pos (-1) 8 4) := by cases final <;> rfl
  rw [he]
  exact segment_exit_nodup first final

/-- Distinct valid indices cannot collide in the actual source route. -/
theorem sourceMove_position_injective (μ : Mode) (p : Parity) (s : DState)
    (first final : Bool) (i j : Nat) (hi : i < 79) (hj : j < 79)
    (heq : (sourceMove μ p s first final i).1 = (sourceMove μ p s first final j).1) :
    i = j := by
  have hi' : i < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hi
  have hj' : j < (sourceMoves μ p s first final).length := by simpa [sourceMoves_length] using hj
  simp only [sourceMove,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
      at heq
  have hnodup := sourceMoves_nodup μ p s first final
  apply (hnodup.getElem_inj_iff (hi := by simpa only [List.length_map] using hi')
    (hj := by simpa only [List.length_map] using hj')).mp
  rw [List.getElem_map,List.getElem_map]
  exact heq

def segmentOutput (first final : Bool) (n : Nat) : Direction 3 :=
  if h : n < (lowerPoints 31 0 first).length then lowerOutgoing first ⟨n,h⟩
  else if n < 77 then xm else if final then zp else zm

def segmentInput (first : Bool) (n : Nat) : Direction 3 :=
  if h : n < (lowerPoints 31 0 first).length then lowerIncoming first ⟨n,h⟩ else xp

#print axioms sourceMoves_eq_range
#print axioms sourceMove_lower
#print axioms sourceMove_west
#print axioms sourceMoves_nodup
#print axioms sourceMove_position_injective
end Tile.Construction.Passes.Delay.SegmentIndexed
