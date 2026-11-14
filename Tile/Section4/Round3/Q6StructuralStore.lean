/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralReader

@[expose] public section


/-!
# Source Q6SER native store route

This is the `c3_row_repair.store` path of `north.pitch17_path`, with the
Q6SER semantic transition used as its glue key. North17 shifting and the
tail's private double-store patch are applied by the station composer.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralTransition
open Tile.Section4.Round3.Q6StructuralReader

def sourceStartY (b : Bool) : Int := if b then 3 else -1
def sourceStoreY (w : Bool) : Int := if w then 16 else 18
def storeX (p : Parity) : Int := if p then -1 else 0

def northRunCount (b w : Bool) : Nat :=
  if b then (if w then 12 else 14) else (if w then 16 else 18)

def tile2 (d₁ : Direction 3) (g₁ : Label)
    (d₂ : Direction 3) (g₂ : Label) : PhysicalTile 3 Label := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def startTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  if p then
    tile2 xp (.north (.sa p s b)) xm (.north (.store tr .saSa2))
  else
    tile2 xp (.north (.sa p s b)) zp (.north (.store tr .saSb))

def startSecondTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 xp (.north (.store tr .saSa2)) zp (.north (.store tr .saSb))

def bridgeStartTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 zm (.north (.store tr .saSb)) zp (.north (.store tr .sbSc))

def northCornerTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 zm (.north (.store tr .sbSc)) yp (.north (.northPath tr 0))

def northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) : PhysicalTile 3 Label :=
  let tr := transition p s b
  tile2 ym (.north (.northPath tr i.val)) yp (.north (.northPath tr (i.val + 1)))

def evenTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let k := northRunCount b (step s b).1
  [(pos 0 y 2, tile2 ym (.north (.northPath tr k)) xp (.north (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (.north (.evenJog tr 0)) xp (.north (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (.north (.evenJog tr 1)) zm (.north (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))]

def oddTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let k := northRunCount b (step s b).1
  [(pos (-1) y 2, tile2 ym (.north (.northPath tr k)) zm (.north (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (.north (.oddRepair tr 0)) xp (.north (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (.north (.oddRepair tr 1)) xp (.north (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (.north (.oddRepair tr 3)) zm (.north (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))]

def rawStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile p s b)] ++
    (if p then [(pos (-1) ys 0, startSecondTile p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile p s b),
     (pos x ys 2, northCornerTile p s b)]
  let run := (List.finRange (northRunCount b (step s b).1)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile p s b i)
  start ++ run ++ if p then oddTerminal p s b else evenTerminal p s b

theorem start_to_store (p : Parity) (s : State) (b : Bool) :
    startTile p s b xp = some (.north (.sa p s b)) := by
  cases p <;> simp [startTile, tile2, xp, xm, zp]

end Tile.Section4.Round3.Q6StructuralStore

#check Tile.Section4.Round3.Q6StructuralStore.start_to_store
#print axioms Tile.Section4.Round3.Q6StructuralStore.start_to_store
