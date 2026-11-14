/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralReader
public import Tile.Section4.U4.FanStructuralStation

@[expose] public section


/-!
The DELAY station guide reuses the source R1 fixed 65-point geometry. Its
63 interior tiles name the target driver state and the mode; the read bit
does not enter an internal guide wire. Consecutive tile ports are equal on
opposite physical faces by the same point-adjacency law as the source guide.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (μ : Mode) (p : Parity) (next : DState) (i : Fin 63) :
    PhysicalTile 3 DelayStructuralCore.Label := fun e =>
  if e = Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.prevPoint i) then
    some (.guide μ p next (incoming i))
  else if e = Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.nextPoint i) then
    some (.guide μ p next (outgoing i))
  else none

def guideFamily (μ : Mode) (p : Parity) (next : DState) :
    Family DelayStructuralCore.Label where
  Index := Fin 63
  gen := guideTile μ p next

def guidePiece (μ : Mode) (p : Parity) (next : DState) :
    List (Position 3 × PhysicalTile 3 DelayStructuralCore.Label) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Section4.U4.FanStructuralGuide.thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile μ p next i)

theorem guide_port_match (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    (DelayStructuralCore.Label.guide μ p next (outgoing i)) =
      .guide μ p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

theorem guide_outgoing_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) :
    guideTile μ p next i (Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.nextPoint i)) =
      some (.guide μ p next (outgoing i)) := by
  simp [guideTile, (Tile.Section4.U4.FanStructuralGuide.guide_no_reverse i).symm]

theorem guide_incoming_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) :
    guideTile μ p next i (Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.prevPoint i)) =
      some (.guide μ p next (incoming i)) := by
  simp [guideTile]

theorem guide_successor_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    guideTile μ p next ⟨i.val + 1, hi⟩
        ((Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.nextPoint i)).opposite) =
      guideTile μ p next i (Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.nextPoint i)) := by
  obtain ⟨hnext, hprev⟩ := Tile.Section4.U4.FanStructuralGuide.guide_next_is_successor i hi
  calc
    guideTile μ p next ⟨i.val + 1, hi⟩
        ((Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.nextPoint i)).opposite)
        = guideTile μ p next ⟨i.val + 1, hi⟩
            (Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint ⟨i.val + 1, hi⟩)
              (Tile.Section4.U4.FanStructuralGuide.prevPoint ⟨i.val + 1, hi⟩)) := by
                rw [Tile.Section4.U4.FanStructuralGuide.guide_adjacent_opposite i hi, hnext, hprev]
    _ = some (.guide μ p next (incoming ⟨i.val + 1, hi⟩)) :=
      guide_incoming_face μ p next ⟨i.val + 1, hi⟩
    _ = some (.guide μ p next (outgoing i)) := by
      exact congrArg some (guide_port_match μ p next i hi).symm
    _ = guideTile μ p next i (Tile.Section4.U4.FanStructuralGuide.toward (Tile.Section4.U4.FanStructuralGuide.thisPoint i) (Tile.Section4.U4.FanStructuralGuide.nextPoint i)) :=
      (guide_outgoing_face μ p next i).symm

end Tile.Section4.U4.DelayStructuralGuide
