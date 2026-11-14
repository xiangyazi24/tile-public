/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralExitReceivers
public import Tile.Section4.U4.DelayStructuralStationRoute
public import Tile.Section4.U4.DelayStructuralWord

@[expose] public section


/-! The DELAY pass consumer on the typed source inventory. Control, physical
station routes and receiver fibres come from source constructors; the generic
pass theorem consumes their obligations through the canonical port index. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.PassDriverDelay
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralInventory
open Tile.Section4.U4.DelayStructuralWord (run)

abbrev localMoves := Tile.Section4.U4.DelayStructuralPassDriver.localMoves
abbrev luTile := Tile.Section4.U4.DelayStructuralPassDriver.luTile
abbrev headTile := Tile.Section4.U4.DelayStructuralPassDriver.headTile
abbrev exitGuard := Tile.Section4.U4.DelayStructuralPassDriver.exitGuard
abbrev readGuard := Tile.Section4.U4.DelayStructuralPassDriver.readGuard
abbrev delayDriver := Tile.Section4.U4.DelayStructuralPassDriver.driver
abbrev delayExtent := Tile.Section4.U4.DelayStructuralPassDriver.delayExtent
abbrev template := Tile.Section4.U4.DelayStructuralStation.stationPiece
abbrev geom := Tile.Section4.U4.DelayStructuralPositions.stationPositions

/-- Source station positions depend only on parity, input bit and output bit. -/
theorem localMoves_fst (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst = geom p b (delta s b).1 :=
  Tile.Section4.U4.DelayStructuralPositions.localMoves_positions μ p s b

theorem localMoves_geometry (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Label) (hq : q ∈ localMoves μ p s b) :
    -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
    (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
    (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) :=
  Tile.Section4.U4.DelayStructuralPassDriver.localMoves_geometry μ p s b q hq

set_option backward.isDefEq.respectTransparency false in
/-- The physical driver and semantic word program have the same final state. -/
theorem lastStation_step (μ : Mode) (p : Parity) :
    ∀ (w : List Bool) (s : DState) (b : Bool),
      (delta ((delayDriver μ p).lastStation s b w).1
        ((delayDriver μ p).lastStation s b w).2).2 = (run s (b :: w)).2 := by
  intro w
  induction w with
  | nil => intro s b; rfl
  | cons b' w ih =>
      intro s b
      rw [Driver.lastStation_cons]
      exact ih _ _

theorem template_fst (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (template μ p s b).map Prod.fst = geom p b (delta s b).1 :=
  localMoves_fst μ p s b

def nextReadGuard (c : Bool) : Position 3 :=
  Position.translate (pos 0 17 0) (readGuard c)

/-- A source station contains exactly the next-row guard for its written
bit. The coordinate checks range only over parity and the two data bits. -/
private theorem source_positions_write (p : Parity) (b w : Bool) :
    nextReadGuard w ∈ geom p b w ∧ nextReadGuard (!w) ∉ geom p b w := by
  have hstore : nextReadGuard w ∈ Tile.Section4.U4.DelayStructuralPositions.nativeStorePositions p b w ∧
      nextReadGuard (!w) ∉ Tile.Section4.U4.DelayStructuralPositions.nativeStorePositions p b w := by
    cases p <;> cases b <;> cases w <;> decide
  have hreader : nextReadGuard (!w) ∉ Tile.Section4.U4.DelayStructuralPositions.readerPositions b := by
    cases b <;> cases w <;> decide
  have hreturn : nextReadGuard (!w) ∉ Tile.Section4.U4.DelayStructuralPositions.nativeReturnPositions p w := by
    cases p <;> cases w <;> decide
  have hguide : nextReadGuard (!w) ∉ Tile.Section4.U4.DelayStructuralPositions.guidePositions := by
    cases w <;> decide
  have hfork : nextReadGuard (!w) ≠ pos 31 1 0 := by cases w <;> decide
  simp only [geom,Tile.Section4.U4.DelayStructuralPositions.stationPositions,List.mem_append,
    List.mem_singleton]
  tauto

theorem stationWrites (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    nextReadGuard (delta s b).1 ∈ (template μ p s b).map Prod.fst ∧
    nextReadGuard (!(delta s b).1) ∉ (template μ p s b).map Prod.fst := by
  rw [template_fst]
  exact source_positions_write p b (delta s b).1

#print axioms stationWrites
end Tile.Section4.Round3.PassDriverDelay
