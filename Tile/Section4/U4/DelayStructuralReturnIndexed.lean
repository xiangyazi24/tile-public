/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralTerminalIndexed

@[expose] public section


/-! The actual native DELAY return path, including its inserted north17 bridge.
These indices are source path roles, not generated stock row identifiers. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralReturnIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralStore
open Tile.Section4.U4.DelayStructuralReturn
open Tile.Section4.U4.DelayStructuralStation

def returnMove (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    PhysicalMove 3 Label :=
  let w := (delta s b).1
  let q := returnPoint p w i
  (northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2),
    changedReturnTile μ p s b i)

def returnChunk (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (returnPoints p (delta s b).1).length) :
    List (PhysicalMove 3 Label) :=
  if crossesDown p (delta s b).1 i then
    [returnMove μ p s b i, returnBridge μ p s b]
  else [returnMove μ p s b i]

theorem nativeReturnPath_eq_chunks (μ : Mode) (p : Parity)
    (s : DState) (b : Bool) :
    nativeReturnPath μ p s b =
      (List.finRange (returnPoints p (delta s b).1).length).flatMap
        (returnChunk μ p s b) := by
  rfl

/-- Consecutive source return points meet on opposite physical faces. This
checks only the fixed return polylines for the two parities and written bits;
it does not enumerate stock tiles or driver states. -/
theorem return_adjacent_opposite (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length) :
    (Tile.Section4.U4.FanStructuralGuide.toward
      (returnPoint p w i)
      (returnPoint p w ⟨i.val + 1, hi⟩)).opposite =
      Tile.Section4.U4.FanStructuralGuide.toward
        (returnPoint p w ⟨i.val + 1, hi⟩)
        (returnPoint p w i) := by
  cases p <;> cases w <;> decide +revert

theorem return_next_predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hi : i.val + 1 < (returnPoints p w).length) :
    predecessor p w ⟨i.val + 1, hi⟩ = returnPoint p w i := by
  simp [predecessor, returnPoint]

/-- At the source's downward bridge crossing, the incoming return edge is
not itself the downward face being rewritten. This bounded check concerns
only the two fixed return polylines, not a tile inventory. -/
theorem return_crossing_input_ne_ym (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length)
    (hc : crossesDown p w i = true) :
    Tile.Section4.U4.FanStructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) ≠ ym := by
  cases p <;> cases w <;> decide +revert

/-- The fixed return polyline enters the north17 bridge only once. This is a
geometry fact about its two source parameter bits, not a stock certificate. -/
theorem return_crossesIn_unique (p : Parity) (w : Bool)
    (i j : Fin (returnPoints p w).length)
    (hi : crossesIn p w i = true)
    (hj : crossesIn p w j = true) : i = j := by
  cases p <;> cases w <;> decide +revert

theorem return_crossesDown_unique (p : Parity) (w : Bool)
    (i j : Fin (returnPoints p w).length)
    (hi : crossesDown p w i = true)
    (hj : crossesDown p w j = true) : i = j := by
  cases p <;> cases w <;> decide +revert

theorem odd_returnMove_zero (μ : Mode) (s : DState) (b : Bool) :
    (returnMove μ .odd s b ⟨0, by
      cases hw : (delta s b).1 <;> simp [returnPoints,oddReturnPoints,hw]⟩).1 =
      pos 3 (sourceStoreY (delta s b).1 + 1) 0 := by
  simp [returnMove,returnPoint,returnPoints,oddReturnPoints,
    northShift,pos]

/-- First source return cell for either station parity. -/
def firstReturn (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    PhysicalMove 3 Label :=
  returnMove μ p s b ⟨0, by
    cases p <;> cases hw : (delta s b).1 <;>
      simp [returnPoints,oddReturnPoints,evenReturnPoints,hw]⟩

theorem firstReturn_position (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (firstReturn μ p s b).1 = pos 3 (sourceStoreY (delta s b).1 + 1) 0 := by
  cases p <;> cases hw : (delta s b).1 <;>
    simp [firstReturn,returnMove,returnPoint,returnPoints,oddReturnPoints,
      evenReturnPoints,northShift,pos,hw]

def oddFirstReturn (μ : Mode) (s : DState) (b : Bool) :
    PhysicalMove 3 Label :=
  firstReturn μ .odd s b

theorem oddFirstReturn_position (μ : Mode) (s : DState) (b : Bool) :
    (oddFirstReturn μ s b).1 =
      pos 3 (sourceStoreY (delta s b).1 + 1) 0 := by
  exact odd_returnMove_zero μ s b

end Tile.Section4.U4.DelayStructuralReturnIndexed

#check Tile.Section4.U4.DelayStructuralReturnIndexed.return_adjacent_opposite
#print axioms Tile.Section4.U4.DelayStructuralReturnIndexed.return_adjacent_opposite
#check Tile.Section4.U4.DelayStructuralReturnIndexed.return_crossing_input_ne_ym
#print axioms Tile.Section4.U4.DelayStructuralReturnIndexed.return_crossing_input_ne_ym
#check Tile.Section4.U4.DelayStructuralReturnIndexed.return_crossesIn_unique
#print axioms Tile.Section4.U4.DelayStructuralReturnIndexed.return_crossesIn_unique
#check Tile.Section4.U4.DelayStructuralReturnIndexed.return_crossesDown_unique
#print axioms Tile.Section4.U4.DelayStructuralReturnIndexed.return_crossesDown_unique
