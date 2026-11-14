/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- The eight actual non-edge working-reset boundary strings and their exact
   constructor sources. This is a decoder, not a replacement tile system. -/
module
public import Tile.Section4.Round3.WorkingResetLabels

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset

inductive Boundary where
  | entry | lowerFirst | lowerMiddle | westIn | upper | tailFork | arrive | returnEntry
  deriving DecidableEq

def boundaryLabel : Boundary → String
  | .entry => firstLabel .tail
  | .lowerFirst => firstLabel .lowerFirst
  | .lowerMiddle => firstLabel .lowerMiddle
  | .westIn => firstLabel .west
  | .upper => firstLabel .head
  | .tailFork => finalLabel .tail
  | .arrive => finalLabel .west
  | .returnEntry => finalLabel .head

def firstBoundary : ResetPhase → Boundary
  | .tail => .entry
  | .lowerFirst => .lowerFirst
  | .lowerMiddle => .lowerMiddle
  | .west => .westIn
  | .head => .upper

def finalBoundary : ResetPhase → Boundary
  | .tail => .tailFork
  | .lowerFirst | .lowerMiddle => .westIn
  | .west => .arrive
  | .head => .returnEntry

theorem firstLabel_boundary (p : ResetPhase) : firstLabel p = boundaryLabel (firstBoundary p) := by
  cases p <;> rfl

theorem finalLabel_boundary (p : ResetPhase) : finalLabel p = boundaryLabel (finalBoundary p) := by
  cases p <;> rfl

/-- Only eight fixed strings are compared; there are no source-index or
physical-stock computations in this label decoder. -/
theorem boundaryLabel_injective : Function.Injective boundaryLabel := by
  intro p q h
  cases p <;> cases q <;> first | rfl | exact False.elim (absurd h (by decide))

theorem boundaryLabel_ne_edge (b : Boundary) (p : ResetPhase) (k : Nat) :
    boundaryLabel b ≠ edge p k := by
  cases b with
  | entry => exact firstLabel_ne_edge .tail p k
  | lowerFirst => exact firstLabel_ne_edge .lowerFirst p k
  | lowerMiddle => exact firstLabel_ne_edge .lowerMiddle p k
  | westIn => exact firstLabel_ne_edge .west p k
  | upper => exact firstLabel_ne_edge .head p k
  | tailFork => exact finalLabel_ne_edge .tail p k
  | arrive => exact finalLabel_ne_edge .west p k
  | returnEntry => exact finalLabel_ne_edge .head p k

theorem firstLabel_eq_boundary_iff (p : ResetPhase) (b : Boundary) :
    firstLabel p = boundaryLabel b ↔ firstBoundary p = b := by
  rw [firstLabel_boundary]
  exact boundaryLabel_injective.eq_iff

theorem finalLabel_eq_boundary_iff (p : ResetPhase) (b : Boundary) :
    finalLabel p = boundaryLabel b ↔ finalBoundary p = b := by
  rw [finalLabel_boundary]
  exact boundaryLabel_injective.eq_iff

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.boundaryLabel_injective
#print axioms Tile.Section4.Round3.WorkingResetFibres.boundaryLabel_ne_edge
