/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralTail

@[expose] public section


/-!
# Pinned odd Q6SER trigger BACKWRITE route

The source `q6ser_probe_corridor_path.json` (SHA-256
`ea8698ceffb40cb9e0bc34fb71988f0992920159b90e65f11e7ce3e59ed12fe1`)
is a 534-cell adjacent path. Its 78 straight runs are represented here by
their 79 waypoints; `polyline` expands the geometry. Source edge labels
depend on the step within this odd route, never on a stock tile number.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralBackwrite

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralNativeReturn (Pt toward)
open Tile.Section4.Round3.Q6StructuralGuide (polyline)

def waypoints : List Pt :=
  [(7,1,0), (7,1,-15), (-98,1,-15), (-98,18,-15), (-96,18,-15), (-96,17,-15),
   (-94,17,-15), (-94,17,-14), (-64,17,-14), (-64,19,-14), (-53,19,-14), (-53,19,-13),
   (-51,19,-13), (-51,18,-13), (-51,18,-14), (-39,18,-14), (-39,17,-14), (-32,17,-14),
   (-32,19,-14), (-21,19,-14), (-21,19,-13), (-19,19,-13), (-19,18,-13), (-19,18,-14),
   (-7,18,-14), (-7,17,-14), (0,17,-14), (0,18,-14), (0,18,-15), (2,18,-15),
   (2,19,-15), (2,19,-14), (0,19,-14), (0,20,-14), (-5,20,-14), (-5,20,-13),
   (-7,20,-13), (-7,20,-14), (-19,20,-14), (-19,20,-13), (-21,20,-13), (-21,20,-14),
   (-37,20,-14), (-37,20,-13), (-39,20,-13), (-39,20,-14), (-51,20,-14), (-51,20,-13),
   (-53,20,-13), (-53,20,-14), (-69,20,-14), (-69,20,-13), (-71,20,-13), (-71,20,-14),
   (-83,20,-14), (-83,20,-13), (-85,20,-13), (-85,20,-14), (-94,20,-14), (-94,20,-15),
   (-97,20,-15), (-97,20,-14), (-97,25,-14), (-97,25,-10), (-97,24,-10), (-97,24,-13),
   (-97,19,-13), (-97,19,-16), (-97,18,-16), (-67,18,-16), (-67,17,-16), (-35,17,-16),
   (-35,18,-16), (-35,18,-18), (-3,18,-18), (-3,18,-16), (-3,1,-16), (8,1,-16),
   (8,1,-1)]

-- Split at shared waypoints so each finite check remains small. Every part
-- omits its first waypoint, preserving exactly one copy of each path cell.
def part (lo hi : Nat) : List Pt :=
  (polyline ((waypoints.drop lo).take (hi - lo + 1))).drop 1

def part0 : List Pt := part 0 1
def part1 : List Pt := part 1 2
def part2 : List Pt := part 2 14
def part3 : List Pt := part 14 37
def part4 : List Pt := part 37 53
def part5 : List Pt := part 53 68
def part6 : List Pt := part 68 73
def part7 : List Pt := part 73 78

theorem part0_length : part0.length = 15 := by decide
theorem part1_length : part1.length = 105 := by decide
theorem part2_length : part2.length = 71 := by decide
theorem part3_length : part3.length = 76 := by decide
theorem part4_length : part4.length = 72 := by decide
theorem part5_length : part5.length = 52 := by decide
theorem part6_length : part6.length = 66 := by decide
theorem part7_length : part7.length = 77 := by decide

def backwritePoints : List Pt :=
  part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7

theorem backwrite_length : backwritePoints.length = 534 := by
  simp [backwritePoints, part0_length, part1_length, part2_length,
    part3_length, part4_length, part5_length, part6_length, part7_length]

def backwritePoint (i : Fin 534) : Pt :=
  backwritePoints[i.val]'(by simpa [backwrite_length] using i.isLt)

def predecessor (i : Fin 534) : Pt :=
  if i.val = 0 then (7,1,0)
  else backwritePoint ⟨i.val - 1, by omega⟩

def successor (i : Fin 534) : Pt :=
  if h : i.val + 1 < 534 then backwritePoint ⟨i.val + 1,h⟩
  else (8,1,0)

def incoming (i : Fin 534) : Label :=
  if i.val = 0 then .backwriteIn
  else .backwriteEdge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 534) : Label :=
  if h : i.val + 1 < 534 then .backwriteEdge ⟨i.val, by omega⟩
  else .backwriteResume

def backwriteTile (i : Fin 534) : PhysicalTile 3 Label := fun e =>
  if e = toward (backwritePoint i) (predecessor i) then some (incoming i)
  else if e = toward (backwritePoint i) (successor i) then some (outgoing i)
  else none

def backwritePiece : List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 534).map fun i =>
    let q := backwritePoint i
    (pos q.1 q.2.1 q.2.2, backwriteTile i)

theorem backwrite_source_size : backwritePiece.length = 534 := by
  simp [backwritePiece]

end Tile.Section4.Round3.Q6StructuralBackwrite

#check Tile.Section4.Round3.Q6StructuralBackwrite.backwrite_source_size
#print axioms Tile.Section4.Round3.Q6StructuralBackwrite.backwrite_source_size
