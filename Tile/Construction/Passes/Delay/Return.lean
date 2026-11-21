/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Store
public import Tile.Construction.Passes.Fan.Station

@[expose] public section


/-!
Source `c3_row_repair.return_path` of a DELAY station. Its serial edges
carry the actual driver transition `(s,b) ↦ (written,next)`; the end
connects to the successor state's shared LO tail. North17 translation and
its second bridge are applied by the full station producer, not here.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Return

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Store

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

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
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let w := (delta s b).1
  let tr := transitionOf p s b
  let q := (delta s b).2
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (predecessor p w i) then
      some (.north μ (.returnPath tr i.val))
    else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
        (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        .north μ (.returnPath tr (i.val + 1))
      else .north μ (.lo p q 0))
    else none

def evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let q := (delta s b).2
  [(pos 5 1 0, tile2 xm (.north μ (.lo p q 0)) xp (.north μ (.lo p q 1))),
   (pos 6 1 0, tile2 xm (.north μ (.lo p q 1)) xp (.north μ (.lo p q 2))),
   (pos 7 1 0, tile2 xm (.north μ (.lo p q 2)) zp (.north μ (.lo p q 3)))]

def oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let q := (delta s b).2
  [(pos 7 1 0, tile2 xm (.north μ (.lo p q 0)) zp (.north μ (.lo p q 3)))]

end Tile.Construction.Passes.Delay.Return
