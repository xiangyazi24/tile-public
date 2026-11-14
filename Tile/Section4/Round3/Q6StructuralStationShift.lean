/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralGuide

@[expose] public section


/-!
# North17 lift of a Q6SER native bit station

The unchanged source `north.pitch17_path` shifts all cells at or above
the store destination by one north step and inserts two bridge tiles.
This module composes that geometric transformation from the reader, store,
and return source roles. Q6's private tail, marker, detour, and guide/fork
patches follow in separate station producers.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralStationShift

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralTransition
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralStore
open Tile.Section4.Round3.Q6StructuralNativeReturn

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

def storeBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  (pos (storeX p) y 2,
   tile2 ym (.north (.bridge tr 0 false)) yp (.north (.bridge tr 0 true)))

def shiftedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  fun e =>
    if q = pos (storeX p) (y - 1) 2 ∧ e = yp then
      some (.north (.bridge tr 0 false))
    else if q = pos (storeX p) y 2 ∧ e = ym then
      some (.north (.bridge tr 0 true))
    else t e

def shiftedStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1
  (rawStorePiece p s b).flatMap fun (q, t) =>
    let translated := (northShift y q, shiftedStoreTile p s b q t)
    if q = pos (storeX p) y 2 then [storeBridge p s b, translated]
    else [translated]

def returnBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let x : Int := if p then 5 else 3
  (pos x y 3,
   tile2 yp (.north (.bridge tr 1 false)) ym (.north (.bridge tr 1 true)))

def crossesDown (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let next := successor p w i
  decide (here.2.1 = sourceStoreY w ∧ next.2.1 = sourceStoreY w - 1)

def crossesIn (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let prev := predecessor p w i
  decide (here.2.1 = sourceStoreY w - 1 ∧ prev.2.1 = sourceStoreY w)

def shiftedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : PhysicalTile 3 Label :=
  let w := (step s b).1
  let tr := transition p s b
  let original := returnTile p s b i
  fun e =>
    if crossesDown p w i ∧ e = ym then
      some (.north (.bridge tr 1 false))
    else if crossesIn p w i ∧ e = yp then
      some (.north (.bridge tr 1 true))
    else original e

def shiftedReturnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let w := (step s b).1
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := (northShift y (pos q.1 q.2.1 q.2.2), shiftedReturnTile p s b i)
    if crossesDown p w i then [translated, returnBridge p s b]
    else [translated]

def shiftedLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1
  (if p then oddLoTail p s b else evenLoTail p s b).map fun (q, t) =>
    (northShift y q, t)

def pitchedNativePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  readerPiece p s b ++ shiftedStorePiece p s b ++
    shiftedReturnPiece p s b ++ shiftedLoTail p s b

theorem store_bridge_bond (p : Parity) (s : State) (b : Bool) :
    (storeBridge p s b).2 yp = some (.north (.bridge (transition p s b) 0 true)) := by
  simp [storeBridge, tile2, yp, ym]

end Tile.Section4.Round3.Q6StructuralStationShift

#check Tile.Section4.Round3.Q6StructuralStationShift.store_bridge_bond
#print axioms Tile.Section4.Round3.Q6StructuralStationShift.store_bridge_bond
