/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lft1Reader
public import Tile.Construction.Passes.Fan.Station

@[expose] public section


/-! The fixed 63-tile guide of a unmutated R5 LIFT_1 station. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (p : Parity) (next : State) (i : Fin 63) :
    PhysicalTile 3 String := fun e =>
  if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.prevPoint i) then
    some (guidePortSpell p next (incoming i))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i)
      (Tile.Construction.Passes.Fan.StructuralGuide.nextPoint i) then
    some (guidePortSpell p next (outgoing i))
  else none

def guidePiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile p next i)

end Tile.Construction.Passes.Lift.Lft1Guide
