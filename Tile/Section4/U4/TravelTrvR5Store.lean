/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTrvR5Reader
public import Tile.Section4.U4.DelayStructuralStore

@[expose] public section


/-! The source store and terminal path of one patched R5 TRAVEL transition. -/

set_option autoImplicit false

namespace Tile.Section4.U4.TravelTrvR5Store

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.TravelTrvR5Control
open Tile.Section4.U4.TravelTrvR5Spelling

abbrev sourceStartY := Tile.Section4.U4.DelayStructuralStore.sourceStartY
abbrev sourceStoreY := Tile.Section4.U4.DelayStructuralStore.sourceStoreY
abbrev northRunCount := Tile.Section4.U4.DelayStructuralStore.northRunCount

def storeX (p : Parity) : Int := if p = .odd then -1 else 0

def tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) : PhysicalTile 3 String := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def startTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  if p = .odd then
    tile2 xp (northPortSpell (.sa p s b)) xm (northPortSpell (.store tr .saSa2))
  else
    tile2 xp (northPortSpell (.sa p s b)) zp (northPortSpell (.store tr .saSb))

def startSecondTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 xp (northPortSpell (.store tr .saSa2)) zp (northPortSpell (.store tr .saSb))

def bridgeStartTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 zm (northPortSpell (.store tr .saSb)) zp (northPortSpell (.store tr .sbSc))

def northCornerTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 zm (northPortSpell (.store tr .sbSc)) yp (northPortSpell (.northPath tr 0))

def northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (written s b))) : PhysicalTile 3 String :=
  let tr := transitionOf p s b
  tile2 ym (northPortSpell (.northPath tr i.val))
    yp (northPortSpell (.northPath tr (i.val + 1)))

def evenTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let k := northRunCount b (written s b)
  [(pos 0 y 2, tile2 ym (northPortSpell (.northPath tr k))
      xp (northPortSpell (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (northPortSpell (.evenJog tr 0))
      xp (northPortSpell (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (northPortSpell (.evenJog tr 1))
      zm (northPortSpell (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (northPortSpell (.evenDrop tr 0))
      zm (northPortSpell (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (northPortSpell (.evenDrop tr 1))
      xp (northPortSpell (.returnPath tr 0)))]

def oddTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (written s b)
  let k := northRunCount b (written s b)
  [(pos (-1) y 2, tile2 ym (northPortSpell (.northPath tr k))
      zm (northPortSpell (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (northPortSpell (.oddRepair tr 0))
      xp (northPortSpell (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (northPortSpell (.oddRepair tr 1))
      xp (northPortSpell (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (northPortSpell (.oddRepair tr 2))
      xp (northPortSpell (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (northPortSpell (.oddRepair tr 3))
      zm (northPortSpell (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (northPortSpell (.oddRepair tr 4))
      xp (northPortSpell (.returnPath tr 0)))]

def rawStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile p s b)] ++
    (if p = .odd then [(pos (-1) ys 0, startSecondTile p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile p s b),
     (pos x ys 2, northCornerTile p s b)]
  let run := (List.finRange (northRunCount b (written s b))).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile p s b i)
  start ++ run ++ if p = .odd then oddTerminal p s b else evenTerminal p s b

theorem start_exit (p : Parity) (s : State) (b : Bool) :
    startTile p s b xp = some (northPortSpell (.sa p s b)) := by
  cases p <;> simp [startTile, tile2, xp, xm, zp]

theorem north_run_edge (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (written s b))) :
    northRunTile p s b i yp =
      some (northPortSpell (.northPath (transitionOf p s b) (i.val + 1))) := by
  simp [northRunTile, tile2, yp, ym]

#print axioms start_exit
#print axioms north_run_edge

end Tile.Section4.U4.TravelTrvR5Store
