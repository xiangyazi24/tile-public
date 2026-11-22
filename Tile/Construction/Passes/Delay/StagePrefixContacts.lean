/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.StageBoxes
public import Tile.Construction.Passes.Delay.StagePrefixBoundary

@[expose] public section


/-! The derived serial boundary invariant excludes the remaining stage
contacts with stations, reset segments and heads at their actual offsets. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.StagePrefixContacts
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Positions
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.StageNear
open Tile.Construction.Passes.Delay.StageBoxes
open Tile.Construction.Passes.Delay.StagePrefixBoundary

private theorem apart_of_boundary (A B : List (Position 3)) (m n : Int)
    (hA : ∀ q ∈ A, BoundaryRegion q)
    (hB : ∀ r ∈ B, ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r)) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply hB r hr
  have hback : Position.translate (pos (-32*m) (-17*n) 0) r = q := by
    rw [← heq]
    funext i
    fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
  rw [hback]
  exact hA q hq

private theorem reader_outside_boundary (b : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (readerPositions b), ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> cases b <;> decide

private theorem store_outside_boundary (p : Parity) (b w : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (nativeStorePositions p b w), ¬BoundaryRegion
        (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with
                                  rfl | rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

private theorem return_outside_boundary (p : Parity) (w : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (nativeReturnPositions p w), ¬BoundaryRegion
        (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> cases p <;> cases w <;> decide

private theorem guide_outside_boundary  (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (guidePositions), ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> skip <;> decide

private theorem fork_outside_boundary  (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ ([pos 31 1 0]), ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> skip <;> decide

/-- A serial source piece is east of every station. Its boundary strip
misses the station guide and fork in all neighboring generations. -/
theorem boundary_station_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (p : Parity) (b w : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    NearApart A (stationPositions p b w) m n := by
  apply apart_of_boundary A _ m n hA
  intro r hr
  simp only [stationPositions,List.mem_append,or_assoc] at hr
  rcases hr with h | h | h | h | h
  · exact reader_outside_boundary b m n hm hn r h
  · exact store_outside_boundary p b w m n hm hn r h
  · exact return_outside_boundary p w m n hm hn r h
  · exact guide_outside_boundary m n hm hn r h
  · exact fork_outside_boundary m n hm hn r h

/-- Only a first segment can occupy column zero below a serial piece.
The middle-segment marker is therefore excluded at this particular offset. -/
theorem boundary_segment_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (first : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1)
    (hfirst : m = 0 → n = 1 → first = true) :
    NearApart A (segmentPositions first) m n := by
  apply apart_of_boundary A _ m n hA
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> cases first
  all_goals first | (have h := hfirst rfl rfl; cases h; done) | decide

/-- Heads are entirely west of the source serial boundary. -/
theorem boundary_head_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (m n : Int) (hm : 0 ≤ m) :
    NearApart A headGeom m n := by
  apply apart_of_boundary A _ m n hA
  intro r hr hreg
  have h := head_rect r hr
  have hx := hreg.1
  have hrx : r 0 ≤ 1 := h.2.1
  simp [Position.translate_apply,pos] at hx
  omega

#print axioms boundary_station_apart
#print axioms boundary_segment_apart
#print axioms boundary_head_apart
end Tile.Construction.Passes.Delay.StagePrefixContacts
