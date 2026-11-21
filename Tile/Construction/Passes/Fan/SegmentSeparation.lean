/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.MiddleSegmentFirst

@[expose] public section


/-! Structural coordinate separation for arbitrary source FAN segments. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SegmentSeparation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralTranslate
open Tile.Construction.Passes.Fan.MiddlePolyline

theorem polyline_x_bounds (xs : List Pt) (lo hi : Int)
    (hcorner : ∀ q ∈ xs, lo ≤ q.1 ∧ q.1 ≤ hi) :
    ∀ q ∈ polyline xs, lo ≤ q.1 ∧ q.1 ≤ hi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      simpa [polyline] using hcorner q (by simpa [polyline] using hq)
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hcorner q (by simp)
      · have ha := hcorner a (by simp)
        have hb := hcorner b (by simp)
        have hx := axisSegment_x_between a b q hs
        omega
      · exact ih (fun r hr => hcorner r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

theorem lowerPoints_x_bounds (first : Bool) (x : Int)
    (q : Pt) (hq : q ∈ lowerPoints first x) :
    x-1 ≤ q.1 ∧ q.1 ≤ x + (if first then 1 else 0) := by
  have hc : ∀ r ∈ lowerCorners first x,
      x-1 ≤ r.1 ∧ r.1 ≤ x + (if first then 1 else 0) := by
    cases first <;> simp [lowerCorners] <;> omega
  exact polyline_x_bounds (lowerCorners first x)
    (x-1) (x + (if first then 1 else 0)) hc q hq

theorem lowerPiece_x_bounds (p : Parity) (first : Bool) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ lowerPiece p first x) :
    x-1 ≤ a.1 0 ∧ a.1 0 ≤ x + (if first then 1 else 0) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hq := lowerPoints_x_bounds first x (point (lowerPoints first x) i)
    (List.getElem_mem i.isLt)
  simpa [serialPiece,pos] using hq

theorem westPiece_x_bounds (p : Parity) (x : Int)
    (a : PhysicalMove 3 Label) (ha : a ∈ westRoutePiece p x) :
    x-31 ≤ a.1 0 ∧ a.1 0 ≤ x-2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hii : i.val < 30 := i.isLt
  simp [pos]
  omega

theorem segment_x_bounds (p : Parity) (first : Bool) (j : Nat)
    (a : PhysicalMove 3 Label) (ha : a ∈ segmentPiece p first j) :
    routeColumn j-32 ≤ a.1 0 ∧
      a.1 0 ≤ routeColumn j + (if first then 1 else 0) := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · have h := lowerPiece_x_bounds p first (routeColumn j) a hlower
      omega
    · have h := westPiece_x_bounds p (routeColumn j) a hwest
      omega
  · simp only [List.mem_singleton] at hfork
    subst a
    cases first <;> simp [pos] <;> omega

#print axioms polyline_x_bounds
#print axioms lowerPoints_x_bounds
#print axioms lowerPiece_x_bounds
#print axioms westPiece_x_bounds
#print axioms segment_x_bounds

end Tile.Construction.Passes.Fan.SegmentSeparation
