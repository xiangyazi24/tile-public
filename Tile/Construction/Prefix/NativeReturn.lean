/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.Store

@[expose] public section


/-!
# Source Q6SER native return path

`c3_row_repair.return_path` runs from the store destination through the
source parity-specific return geometry and the successor state's LO labels.
The north17 shift, bridge, and Q6 private excursion are applied later.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.NativeReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Store

abbrev Pt := Int × Int × Int

def toward (a b : Pt) : Direction 3 :=
  if b.1 = a.1 + 1 then xp else
  if b.1 = a.1 - 1 then xm else
  if b.2.1 = a.2.1 + 1 then yp else
  if b.2.1 = a.2.1 - 1 then ym else
  if b.2.2 = a.2.2 + 1 then zp else zm

def evenReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  let rise := if w then [(3,y,0), (3,17,0), (3,18,0)] else [(3,y,0)]
  rise ++
    [(3,18,1), (3,18,2), (3,18,3)] ++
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
  if p then oddReturnPoints w else evenReturnPoints w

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
  else if p then (7,1,0) else (5,1,0)

def returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : PhysicalTile 3 Label :=
  let w := (step s b).1
  let tr := transition p s b
  let q := (step s b).2
  fun e =>
    if e = toward (returnPoint p w i) (predecessor p w i) then
      some (.north (.returnPath tr i.val))
    else if e = toward (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        .north (.returnPath tr (i.val + 1)) else .north (.lo p q 0))
    else none

def evenLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := (step s b).2
  [(pos 5 1 0, tile2 xm (.north (.lo p q 0)) xp (.north (.lo p q 1))),
   (pos 6 1 0, tile2 xm (.north (.lo p q 1)) xp (.north (.lo p q 2))),
   (pos 7 1 0, tile2 xm (.north (.lo p q 2)) zp (.north (.lo p q 3)))]

def oddLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := (step s b).2
  [(pos 7 1 0, tile2 xm (.north (.lo p q 0)) zp (.north (.lo p q 3)))]

end Tile.Construction.Prefix.NativeReturn
