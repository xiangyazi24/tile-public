/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lft1Store
public import Tile.Construction.Passes.Delay.Return

@[expose] public section


/-! The return path and successor LO tail of a unmutated R5 LIFT_1 transition. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Return

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Store

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  Tile.Construction.Passes.Delay.Return.returnPoints p w

def returnPoint (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  (returnPoints p w)[i.val]'i.isLt

def predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if i.val = 0 then (2, sourceStoreY w, 0)
  else returnPoint p w ⟨i.val - 1, by omega⟩

def successor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if h : i.val + 1 < (returnPoints p w).length then
    returnPoint p w ⟨i.val + 1, h⟩
  else if p = .odd then (7,1,0) else (5,1,0)

def returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : PhysicalTile 3 String :=
  let w := written s b
  let tr := transitionOf p s b
  let q := step s b
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (predecessor p w i) then
      some (northPortSpell (.returnPath tr i.val))
    else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        northPortSpell (.returnPath tr (i.val + 1))
      else northPortSpell (.lo p q 0))
    else none

def evenLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let q := step s b
  [(pos 5 1 0, tile2 xm (northPortSpell (.lo p q 0))
      xp (northPortSpell (.lo p q 1))),
   (pos 6 1 0, tile2 xm (northPortSpell (.lo p q 1))
      xp (northPortSpell (.lo p q 2))),
   (pos 7 1 0, tile2 xm (northPortSpell (.lo p q 2))
      zp (northPortSpell (.lo p q 3)))]

def oddLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let q := step s b
  [(pos 7 1 0, tile2 xm (northPortSpell (.lo p q 0))
      zp (northPortSpell (.lo p q 3)))]

end Tile.Construction.Passes.Lift.Lft1Return
