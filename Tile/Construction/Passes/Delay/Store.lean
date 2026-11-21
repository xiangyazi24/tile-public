/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Reader

@[expose] public section


/-!
Source `c3_row_repair.store` path for a DELAY driver edge before north17
translation.  The mode only relabels ports; geometry depends on parity,
read bit and the bit written by the actual `DelayGenerated.delta`.
Bridge insertion, return tail and the guide are separate source pieces.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Store

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core

def sourceStartY (b : Bool) : Int := if b then 3 else -1
def sourceStoreY (w : Bool) : Int := if w then 16 else 18
def storeX (p : Parity) : Int := if p == .odd then -1 else 0

def northRunCount (b w : Bool) : Nat :=
  if b then (if w then 12 else 14) else (if w then 16 else 18)

def tile2 (d₁ : Direction 3) (g₁ : Tile.Construction.Passes.Delay.Core.Label)
    (d₂ : Direction 3) (g₂ : Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def transitionOf (p : Parity) (s : DState) (b : Bool) : Transition :=
  ⟨p, s, b, (delta s b).1, (delta s b).2⟩

def startTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  if p == .odd then
    tile2 xp (.north μ (.sa p s b)) xm (.north μ (.store tr .saSa2))
  else
    tile2 xp (.north μ (.sa p s b)) zp (.north μ (.store tr .saSb))

def startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 xp (.north μ (.store tr .saSa2)) zp (.north μ (.store tr .saSb))

def bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 zm (.north μ (.store tr .saSb)) zp (.north μ (.store tr .sbSc))

def northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 zm (.north μ (.store tr .sbSc)) yp (.north μ (.northPath tr 0))

def northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  let tr := transitionOf p s b
  tile2 ym (.north μ (.northPath tr i.val))
    yp (.north μ (.northPath tr (i.val + 1)))

def evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  let k := northRunCount b (delta s b).1
  [(pos 0 y 2, tile2 ym (.north μ (.northPath tr k)) xp (.north μ (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (.north μ (.evenJog tr 0)) xp (.north μ (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (.north μ (.evenJog tr 1)) zm (.north μ (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (.north μ (.evenDrop tr 0)) zm (.north μ (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (.north μ (.evenDrop tr 1)) xp (.north μ (.returnPath tr 0)))]

def oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (delta s b).1
  let k := northRunCount b (delta s b).1
  [(pos (-1) y 2, tile2 ym (.north μ (.northPath tr k)) zm (.north μ (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (.north μ (.oddRepair tr 0)) xp (.north μ (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (.north μ (.oddRepair tr 1)) xp (.north μ (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (.north μ (.oddRepair tr 2)) xp (.north μ (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (.north μ (.oddRepair tr 3)) zm (.north μ (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (.north μ (.oddRepair tr 4)) xp (.north μ (.returnPath tr 0)))]

def rawStorePiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile μ p s b)] ++
    (if p == .odd then [(pos (-1) ys 0, startSecondTile μ p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile μ p s b),
     (pos x ys 2, northCornerTile μ p s b)]
  let run := (List.finRange (northRunCount b (delta s b).1)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile μ p s b i)
  start ++ run ++
    if p == .odd then oddTerminal μ p s b else evenTerminal μ p s b

end Tile.Construction.Passes.Delay.Store
