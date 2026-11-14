/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStore
public import Tile.Section4.U4.FanStructuralStation

@[expose] public section


/-!
Source `c3_row_repair.return_path` of a DELAY station. Its serial edges
carry the actual driver transition `(s,b) ↦ (written,next)`; the end
connects to the successor state's shared LO tail. North17 translation and
its second bridge are applied by the full station producer, not here.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore

abbrev Pt := Tile.Section4.U4.FanStructuralGuide.Pt

def evenReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  let rise := if w then [(3,y,0), (3,17,0), (3,18,0)] else [(3,y,0)]
  rise ++ [(3,18,1), (3,18,2), (3,18,3)] ++
    (List.range 17).map (fun k => (3, 17 - (k : Int), 3)) ++
    [(3,1,2), (3,1,1), (3,1,0), (4,1,0)]

def oddReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  [(3,y,0), (4,y,0), (4,y,1), (4,y,2), (4,y,3)] ++
    (List.range (19 - y).toNat).map (fun k => (4, y + 1 + (k : Int), 3)) ++
    [(5,19,3)] ++
    (List.range 18).map (fun k => (5, 18 - (k : Int), 3)) ++
    [(5,1,2), (5,1,1), (5,1,0), (6,1,0)]

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  if p == .odd then oddReturnPoints w else evenReturnPoints w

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
  else if p == .odd then (7,1,0) else (5,1,0)

def returnTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PhysicalTile 3 DelayStructuralCore.Label :=
  let w := (delta s b).1
  let tr := transitionOf p s b
  let q := (delta s b).2
  fun e =>
    if e = Tile.Section4.U4.FanStructuralGuide.toward
        (returnPoint p w i) (predecessor p w i) then
      some (.north μ (.returnPath tr i.val))
    else if e = Tile.Section4.U4.FanStructuralGuide.toward
        (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        .north μ (.returnPath tr (i.val + 1))
      else .north μ (.lo p q 0))
    else none

def returnFamily (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    Family DelayStructuralCore.Label where
  Index := Fin (returnPoints p (delta s b).1).length
  gen := returnTile μ p s b

def returnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 DelayStructuralCore.Label) :=
  (List.finRange (returnPoints p (delta s b).1).length).map fun i =>
    let q := returnPoint p (delta s b).1 i
    (pos q.1 q.2.1 q.2.2, returnTile μ p s b i)

def evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 DelayStructuralCore.Label) :=
  let q := (delta s b).2
  [(pos 5 1 0, tile2 xm (.north μ (.lo p q 0)) xp (.north μ (.lo p q 1))),
   (pos 6 1 0, tile2 xm (.north μ (.lo p q 1)) xp (.north μ (.lo p q 2))),
   (pos 7 1 0, tile2 xm (.north μ (.lo p q 2)) zp (.north μ (.lo p q 3)))]

def oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 DelayStructuralCore.Label) :=
  let q := (delta s b).2
  [(pos 7 1 0, tile2 xm (.north μ (.lo p q 0)) zp (.north μ (.lo p q 3)))]

def rawReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 DelayStructuralCore.Label) :=
  returnPiece μ p s b ++
    if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b

end Tile.Section4.U4.DelayStructuralReturn
