/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTrvR5Store
public import Tile.Section4.U4.DelayStructuralReturn

@[expose] public section


/-! The return path and successor LO tail of a patched R5 TRAVEL transition. -/

set_option autoImplicit false

namespace Tile.Section4.U4.TravelTrvR5Return

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.TravelTrvR5Control
open Tile.Section4.U4.TravelTrvR5Spelling
open Tile.Section4.U4.TravelTrvR5Store

abbrev Pt := Tile.Section4.U4.FanStructuralGuide.Pt

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  Tile.Section4.U4.DelayStructuralReturn.returnPoints p w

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
    if e = Tile.Section4.U4.FanStructuralGuide.toward
        (returnPoint p w i) (predecessor p w i) then
      some (northPortSpell (.returnPath tr i.val))
    else if e = Tile.Section4.U4.FanStructuralGuide.toward
        (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        northPortSpell (.returnPath tr (i.val + 1))
      else northPortSpell (.lo p q 0))
    else none

def returnFamily (p : Parity) (s : State) (b : Bool) : Family String where
  Index := Fin (returnPoints p (written s b)).length
  gen := returnTile p s b

def returnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange (returnPoints p (written s b)).length).map fun i =>
    let q := returnPoint p (written s b) i
    (pos q.1 q.2.1 q.2.2, returnTile p s b i)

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

def rawReturnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  returnPiece p s b ++ if p = .odd then oddLoTail p s b else evenLoTail p s b

end Tile.Section4.U4.TravelTrvR5Return
