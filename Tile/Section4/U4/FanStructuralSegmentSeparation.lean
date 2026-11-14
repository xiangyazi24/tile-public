/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralMiddleSegmentFirst

@[expose] public section


/-! Structural coordinate separation for arbitrary source FAN segments. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralSegmentSeparation

open Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralTranslate
open Tile.Section4.U4.FanStructuralMiddlePolyline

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

theorem segment_left_boundary (p : Parity) (first : Bool) (j : Nat)
    (a : PhysicalMove 3 Label) (ha : a ∈ segmentPiece p first j)
    (hx : a.1 0 = routeColumn j - 32) :
    a.1 = pos (routeColumn j - 32) 8 5 := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · have h := lowerPiece_x_bounds p first (routeColumn j) a hlower
      omega
    · have h := westPiece_x_bounds p (routeColumn j) a hwest
      omega
  · simp only [List.mem_singleton] at hfork
    exact congrArg Prod.fst hfork

theorem middle_parent_fresh_at (x : Int) :
    (x,8,5) ∉ lowerPoints false x := by
  have hs := lowerPoints_shiftX false 31 (x-31)
  rw [show (31 : Int) + (x-31) = x by omega] at hs
  intro hm
  rw [hs] at hm
  obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
  have hqeq : q = ((31,8,5) : Pt) := by
    rcases q with ⟨qx,qy,qz⟩
    simp only [shiftX,Prod.mk.injEq] at he
    rcases he with ⟨hx,hy,hz⟩
    apply Prod.ext
    · omega
    · exact Prod.ext hy hz
  exact middle_parent_fresh (hqeq ▸ hq)

theorem middle_segment_east_fork_fresh (p : Parity) (j : Nat)
    (a : PhysicalMove 3 Label) (ha : a ∈ segmentPiece p false j) :
    a.1 ≠ pos (routeColumn j) 8 5 := by
  intro he
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hmain | hfork
  · rcases List.mem_append.mp hmain with hlower | hwest
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hlower
      have hq : point (lowerPoints false (routeColumn j)) i ∈
          lowerPoints false (routeColumn j) := List.getElem_mem i.isLt
      have hqeq : point (lowerPoints false (routeColumn j)) i =
          ((routeColumn j,8,5) : Pt) := by
        have hx := congrFun he 0
        have hy := congrFun he 1
        have hz := congrFun he 2
        apply Prod.ext
        · simpa [pos] using hx
        · apply Prod.ext
          · simpa [pos] using hy
          · simpa [pos] using hz
      exact middle_parent_fresh_at (routeColumn j) (hqeq ▸ hq)
    · have h := westPiece_x_bounds p (routeColumn j) a hwest
      have hx := congrFun he 0
      simp [pos] at hx
      omega
  · simp only [List.mem_singleton] at hfork
    subst a
    have hx := congrFun he 0
    simp [pos] at hx

/-- One generic certificate separates every earlier first/middle segment from
every later middle segment. Adjacent x strips touch only at the earlier fork,
which is not a cell of the next lower or west route. -/
theorem segment_positions_disjoint (p : Parity) (first : Bool)
    (j k : Nat) (hjk : k < j)
    (a b : PhysicalMove 3 Label)
    (ha : a ∈ segmentPiece p first j)
    (hb : b ∈ segmentPiece p false k) :
    a.1 ≠ b.1 := by
  intro he
  have haBound := segment_x_bounds p first j a ha
  have hbBound := segment_x_bounds p false k b hb
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hbBound
  have he0 : a.1 0 = b.1 0 := congrFun he 0
  by_cases hadj : j = k+1
  · have hcoord : routeColumn j - 32 = routeColumn k := by
      simp [routeColumn,hadj]
      omega
    have hat : a.1 0 = routeColumn j - 32 := by
      rw [hcoord]
      omega
    have hleft := segment_left_boundary p first j a ha hat
    rw [hcoord] at hleft
    exact (middle_segment_east_fork_fresh p k b hb) (he.symm.trans hleft)
  · have hgap : k+2 ≤ j := by omega
    have hxgap : routeColumn k < routeColumn j - 32 := by
      simp [routeColumn]
      omega
    omega

#print axioms polyline_x_bounds
#print axioms lowerPoints_x_bounds
#print axioms lowerPiece_x_bounds
#print axioms westPiece_x_bounds
#print axioms segment_x_bounds
#print axioms segment_left_boundary
#print axioms middle_parent_fresh_at
#print axioms middle_segment_east_fork_fresh
#print axioms segment_positions_disjoint

end Tile.Section4.U4.FanStructuralSegmentSeparation
