/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRoute

@[expose] public section


/-! One indexed route induction for both DELAY station parities. Geometry and
receiver fibres enter only through the indexed LocalStep hypothesis. -/

set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralIndexedRoute
open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace

/-- Occupied cells before a natural-indexed route edge: the initial cut and
exactly the previously placed indexed cells. -/
def rangeOccupied {d : Nat} {Label : Type*}
    (B : Finset (Position d)) (move : Nat → PhysicalMove d Label) (k : Nat) :
    Finset (Position d) :=
  B ∪ (Finset.range k).image (fun j => (move j).1)

theorem rangeOccupied_succ {d : Nat} {Label : Type*}
    (B : Finset (Position d)) (move : Nat → PhysicalMove d Label) (k : Nat) :
    rangeOccupied B move (k+1) = insert (move k).1 (rangeOccupied B move k) := by
  ext q
  simp [rangeOccupied,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (hB | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl hB)
    · by_cases he : j = k
      · subst j; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j,by omega,rfl⟩)
  · rintro (he | hB | ⟨j,hj,rfl⟩)
    · exact Or.inr ⟨k,by omega,he.symm⟩
    · exact Or.inl hB
    · exact Or.inr ⟨j,by omega,rfl⟩

/-- Occupancy accumulated along an arbitrary source prefix. -/
def occupiedAfter {d : Nat} {Label : Type*} (A : Finset (Position d))
    (xs : List (PhysicalMove d Label)) : Finset (Position d) :=
  xs.foldl (fun acc x => insert x.1 acc) A

theorem mem_occupiedAfter {d : Nat} {Label : Type*}
    (A : Finset (Position d)) (xs : List (PhysicalMove d Label)) (q : Position d) :
    q ∈ occupiedAfter A xs ↔ q ∈ A ∨ q ∈ xs.map Prod.fst := by
  induction xs generalizing A with
  | nil => simp [occupiedAfter]
  | cons x xs ih =>
    simpa [occupiedAfter,ih,Finset.mem_insert,or_assoc,or_left_comm,or_comm]
      using ih (insert x.1 A)

/-- Join source routes at their common current tile and exact prefix occupancy. -/
theorem route_splice {d : Nat} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (index : PortIndex d Label) (A : Finset (Position d))
    (pre : List (PhysicalMove d Label)) (current : PhysicalMove d Label)
    (post : List (PhysicalMove d Label))
    (hpre : RouteOK S index A (pre ++ [current]))
    (hpost : RouteOK S index (occupiedAfter A pre) (current :: post)) :
    RouteOK S index A (pre ++ current :: post) := by
  induction pre generalizing A with
  | nil => exact hpost
  | cons a pre ih =>
    cases pre with
    | nil => exact ⟨hpre.1,hpost⟩
    | cons c rest => exact ⟨hpre.1,ih (insert a.1 A) hpre.2 hpost⟩

/-- Consecutive local steps assemble a route at its accumulated prefix cut.
The occupied-set successor law states exactly which current cell is inserted;
no parity, fixed terminal length, or receiver identity enters the induction. -/
theorem indexed_range_route {d : Nat} {Label : Type*} [DecidableEq Label]
    (S : System d Label) (index : PortIndex d Label)
    (move : Nat → PhysicalMove d Label)
    (occupied : Nat → Finset (Position d)) (count : Nat)
    (hsucc : ∀ k, occupied (k+1) = insert (move k).1 (occupied k))
    (hstep : ∀ k, k+1 < count →
      ∃ out, LocalStepOK S index (occupied k) ⟨move k,out,move (k+1)⟩)
    (n k : Nat) (hbound : k+n ≤ count) :
    RouteOK S index (occupied k) ((List.range' k n).map move) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S index (occupied k)
        ⟨move k,out,move (k+1)⟩) ∧ _
      constructor
      · exact hstep k (by omega)
      · have h := ih (k+1) (by omega)
        simpa only [hsucc,List.range'_succ,List.map_cons] using h

#print axioms indexed_range_route
end Tile.Section4.U4.DelayStructuralIndexedRoute
