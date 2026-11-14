/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralStationShift

@[expose] public section


/-!
# Q6SER private tail routes

For a tail station, the pinned `install_repair` source interrupts the
destination-to-return edge and inserts 30 double-store cells. `marker_native` then
interrupts LO3-to-guide and inserts the fixed Q6SEAL marker path. These
source role indices are route positions, not generated stock row numbers.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralTail

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralTransition
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralStore
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)
open Tile.Section4.Round3.Q6StructuralGuide (polyline)

def doublePoints (y : Int) : List Pt :=
  ((List.range 14).map fun k => (2,y,-((k + 1 : Nat) : Int))) ++
  [(3,y,-14), (4,y,-14)] ++
  ((List.range 4).map fun k => (4,y,-((13 - k : Nat) : Int))) ++
  [(3,y,-10)] ++
  ((List.range 9).map fun k => (3,y,-((9 - k : Nat) : Int)))

theorem double_length (y : Int) : (doublePoints y).length = 30 := by
  simp [doublePoints]

def doublePoint (y : Int) (i : Fin 30) : Pt :=
  (doublePoints y)[i.val]'(by simpa [double_length] using i.isLt)

def doublePrev (y : Int) (i : Fin 30) : Pt :=
  if i.val = 0 then (2,y,0)
  else doublePoint y ⟨i.val - 1, by omega⟩

def doubleNext (y : Int) (i : Fin 30) : Pt :=
  if h : i.val + 1 < 30 then doublePoint y ⟨i.val + 1,h⟩ else (3,y,0)

def doubleIncoming (p : Parity) (s : State) (b : Bool) (i : Fin 30) : Label :=
  if i.val = 0 then .doubleIn p s b
  else .doubleEdge p s b ⟨i.val - 1, by omega⟩

def doubleOutgoing (p : Parity) (s : State) (b : Bool) (i : Fin 30) : Label :=
  if h : i.val + 1 < 30 then .doubleEdge p s b ⟨i.val, by omega⟩
  else .doubleOut p s b

def doubleTile (p : Parity) (s : State) (b : Bool) (i : Fin 30) :
    PhysicalTile 3 Label :=
  let y := sourceStoreY (step s b).1 + 1
  fun e =>
    if e = toward (doublePoint y i) (doublePrev y i) then
      some (doubleIncoming p s b i)
    else if e = toward (doublePoint y i) (doubleNext y i) then
      some (doubleOutgoing p s b i)
    else none

def doublePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1 + 1
  (List.finRange 30).map fun i =>
    let q := doublePoint y i
    (pos q.1 q.2.1 q.2.2, doubleTile p s b i)

def markerPoints : List Pt := polyline
  [(7,1,-1), (7,1,-16), (-3,1,-16), (-3,18,-16),
   (-4,18,-16), (-4,0,-16), (8,0,-16), (8,0,-1), (8,1,-1)]

theorem marker_length : markerPoints.length = 90 := by decide

def markerPoint (i : Fin 90) : Pt :=
  markerPoints[i.val]'(by simpa [marker_length] using i.isLt)

def markerPrev (i : Fin 90) : Pt :=
  if i.val = 0 then (7,1,0)
  else markerPoint ⟨i.val - 1, by omega⟩

def markerNext (i : Fin 90) : Pt :=
  if h : i.val + 1 < 90 then markerPoint ⟨i.val + 1,h⟩ else (8,1,0)

def markerIncoming (p : Parity) (next : State) (i : Fin 90) : Label :=
  if i.val = 0 then .markIn p next
  else .markEdge p next (i.val - 1)

def markerOutgoing (p : Parity) (next : State) (i : Fin 90) : Label :=
  if i.val + 1 < 90 then .markEdge p next i.val else .guide p next .entrance

def markerTile (p : Parity) (next : State) (i : Fin 90) : PhysicalTile 3 Label :=
  fun e =>
    if e = toward (markerPoint i) (markerPrev i) then
      some (markerIncoming p next i)
    else if e = toward (markerPoint i) (markerNext i) then
      some (markerOutgoing p next i)
    else none

def markerPiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 90).map fun i =>
    let q := markerPoint i
    (pos q.1 q.2.1 q.2.2, markerTile p next i)

theorem double_first_input (p : Parity) (s : State) (b : Bool) :
    doubleTile p s b 0 zp = some (.doubleIn p s b) := by
  simp [doubleTile, doublePoint, doublePoints, doublePrev, doubleIncoming,
    sourceStoreY, toward, zp, zm]

end Tile.Section4.Round3.Q6StructuralTail

#check Tile.Section4.Round3.Q6StructuralTail.double_first_input
#print axioms Tile.Section4.Round3.Q6StructuralTail.double_first_input
