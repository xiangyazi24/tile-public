/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTrvR5Reader
public import Tile.Section4.U4.FanStructuralStation

@[expose] public section


/-! The fixed 63-tile guide of a patched R5 TRAVEL station. -/

set_option autoImplicit false

namespace Tile.Section4.U4.TravelTrvR5Guide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.TravelTrvR5Control
open Tile.Section4.U4.TravelTrvR5Spelling

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (p : Parity) (next : State) (i : Fin 63) :
    PhysicalTile 3 String := fun e =>
  if e = Tile.Section4.U4.FanStructuralGuide.toward
      (Tile.Section4.U4.FanStructuralGuide.thisPoint i)
      (Tile.Section4.U4.FanStructuralGuide.prevPoint i) then
    some (guidePortSpell p next (incoming i))
  else if e = Tile.Section4.U4.FanStructuralGuide.toward
      (Tile.Section4.U4.FanStructuralGuide.thisPoint i)
      (Tile.Section4.U4.FanStructuralGuide.nextPoint i) then
    some (guidePortSpell p next (outgoing i))
  else none

def guideFamily (p : Parity) (next : State) : Family String where
  Index := Fin 63
  gen := guideTile p next

def guidePiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Section4.U4.FanStructuralGuide.thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile p next i)

theorem guide_port_match (p : Parity) (next : State)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    guidePortSpell p next (outgoing i) =
      guidePortSpell p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

theorem guide_outgoing_face (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i
      (Tile.Section4.U4.FanStructuralGuide.toward
        (Tile.Section4.U4.FanStructuralGuide.thisPoint i)
        (Tile.Section4.U4.FanStructuralGuide.nextPoint i)) =
      some (guidePortSpell p next (outgoing i)) := by
  simp [guideTile, (Tile.Section4.U4.FanStructuralGuide.guide_no_reverse i).symm]

theorem guide_incoming_face (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i
      (Tile.Section4.U4.FanStructuralGuide.toward
        (Tile.Section4.U4.FanStructuralGuide.thisPoint i)
        (Tile.Section4.U4.FanStructuralGuide.prevPoint i)) =
      some (guidePortSpell p next (incoming i)) := by
  simp [guideTile]

#print axioms guide_port_match
#print axioms guide_outgoing_face

end Tile.Section4.U4.TravelTrvR5Guide
