/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.TerminalIndexed

@[expose] public section


/-! The actual native DELAY return path, including its inserted north17 bridge.
These indices are source path roles, not generated stock row identifiers. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Return
open Tile.Construction.Passes.Delay.Station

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
    (Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i)
      (returnPoint p w ⟨i.val + 1, hi⟩)).opposite =
      Tile.Construction.Passes.Fan.StructuralGuide.toward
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
    Tile.Construction.Passes.Fan.StructuralGuide.toward
      (returnPoint p w i) (predecessor p w i) ≠ ym := by
  cases p <;> cases w <;> decide +revert

/-- The fixed return polyline enters the north17 bridge only once. This is a
geometry fact about its two source parameter bits, not a stock certificate. -/
theorem return_crossesIn_unique (p : Parity) (w : Bool)
    (i j : Fin (returnPoints p w).length)
    (hi : crossesIn p w i = true)
    (hj : crossesIn p w j = true) : i = j := by
  cases p <;> cases w <;> decide +revert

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

end Tile.Construction.Passes.Delay.ReturnIndexed

#check Tile.Construction.Passes.Delay.ReturnIndexed.return_adjacent_opposite
#print axioms Tile.Construction.Passes.Delay.ReturnIndexed.return_adjacent_opposite
#check Tile.Construction.Passes.Delay.ReturnIndexed.return_crossing_input_ne_ym
#print axioms Tile.Construction.Passes.Delay.ReturnIndexed.return_crossing_input_ne_ym
#check Tile.Construction.Passes.Delay.ReturnIndexed.return_crossesIn_unique
#print axioms Tile.Construction.Passes.Delay.ReturnIndexed.return_crossesIn_unique
