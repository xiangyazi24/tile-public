/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Reader
public import Tile.Construction.Passes.Fan.Station

@[expose] public section


/-!
The DELAY station guide reuses the source R1 fixed 65-point geometry. Its
63 interior tiles name the target driver state and the mode; the read bit
does not enter an internal guide wire. Consecutive tile ports are equal on
opposite physical faces by the same point-adjacency law as the source guide.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Guide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (μ : Mode) (p : Parity) (next : DState) (i : Fin 63) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i) then
    some (.guide μ p next (incoming i))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i) then
    some (.guide μ p next (outgoing i))
  else none

def guidePiece (μ : Mode) (p : Parity) (next : DState) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile μ p next i)

theorem guide_port_match (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    (Tile.Construction.Passes.Delay.Core.Label.guide μ p next (outgoing i)) =
      .guide μ p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

theorem guide_outgoing_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) :
    guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                        (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) =
      some (.guide μ p next (outgoing i)) := by
  simp [guideTile, (Tile.Construction.Passes.Fan.StructuralGuide.guide_no_reverse i).symm]

theorem guide_incoming_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) :
    guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                        (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i)) =
      some (.guide μ p next (incoming i)) := by
  simp [guideTile]

theorem guide_successor_face (μ : Mode) (p : Parity) (next : DState)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    guideTile μ p next ⟨i.val + 1, hi⟩
        ((Tile.Construction.Passes.Fan.StructuralGuide.toward
            (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
            (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite) =
      guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                          (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                          (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) := by
  obtain ⟨hnext, hprev⟩ := Tile.Construction.Passes.Fan.StructuralGuide.guide_next_is_successor i hi
  calc
    guideTile μ p next ⟨i.val + 1, hi⟩
        ((Tile.Construction.Passes.Fan.StructuralGuide.toward
            (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
            (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)).opposite)
        = guideTile μ p next ⟨i.val + 1, hi⟩
            (Tile.Construction.Passes.Fan.StructuralGuide.toward
                (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint ⟨i.val + 1, hi⟩)
              (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint ⟨i.val + 1, hi⟩)) := by
                rw [Tile.Construction.Passes.Fan.StructuralGuide.guide_adjacent_opposite i hi,
                    hnext, hprev]
    _ = some (.guide μ p next (incoming ⟨i.val + 1, hi⟩)) :=
      guide_incoming_face μ p next ⟨i.val + 1, hi⟩
    _ = some (.guide μ p next (outgoing i)) := by
      exact congrArg some (guide_port_match μ p next i hi).symm
    _ = guideTile μ p next i (Tile.Construction.Passes.Fan.StructuralGuide.toward
                            (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
                            (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i)) :=
      (guide_outgoing_face μ p next i).symm

end Tile.Construction.Passes.Delay.Guide
