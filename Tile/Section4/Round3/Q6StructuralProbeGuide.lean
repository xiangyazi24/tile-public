/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralProbeNativeReturn

@[expose] public section


/-!
# Source PROBE6 guide path

`c43_r1_restart_concrete.guide_points` interpolates thirteen fixed corners
from native LO3 to the decision fork. Its 63 interior positions use the
successor semantic state as their source port key.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralProbeGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralProbeState
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.Q6StructuralProbeNativeReturn (Pt toward)

def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

def polyline : List Pt → List Pt
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: axisSegment a b ++ (polyline (b :: rest)).drop 1

def guidePoints : List Pt := polyline
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

theorem guide_length : guidePoints.length = 65 := by decide
theorem guide_start : guidePoints.head? = some (7,1,0) := by decide
theorem guide_end : guidePoints.getLast? = some (31,1,0) := by decide

def sourcePoint (i : Fin 65) : Pt :=
  guidePoints[i.val]'(by simpa [guide_length] using i.isLt)

def prevPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val, by omega⟩
def thisPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 1, by omega⟩
def nextPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 2, by omega⟩

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (p : Parity) (next : State) (i : Fin 63) : PhysicalTile 3 Label := fun e =>
  if e = toward (thisPoint i) (prevPoint i) then some (.guide p next (incoming i))
  else if e = toward (thisPoint i) (nextPoint i) then some (.guide p next (outgoing i))
  else none

def guideFamily (p : Parity) (next : State) : Family Label where
  Index := Fin 63
  gen := guideTile p next

def guidePiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile p next i)

theorem guide_port_match (p : Parity) (next : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (.guide p next (outgoing i) : Label) =
      .guide p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

end Tile.Section4.Round3.Q6StructuralProbeGuide

#check Tile.Section4.Round3.Q6StructuralProbeGuide.guide_port_match
#print axioms Tile.Section4.Round3.Q6StructuralProbeGuide.guide_port_match
