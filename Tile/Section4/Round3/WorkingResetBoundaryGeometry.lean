/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Actual first/last face geometry, with only five source-head Bool rows. -/
module
public import Tile.Section4.Round3.WorkingResetBoundarySources

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)
open Tile.Section4.Round3.WorkingResetGeometry

def firstDirection : ResetPhase → Direction 3
  | .tail => ym
  | .lowerFirst | .lowerMiddle => zp
  | .west => xp
  | .head => zm

def firstDirectionCheck (p : ResetPhase) : Bool :=
  decide (incomingDir p (firstIndex p) = firstDirection p)

private theorem firstDirection_checked (p : ResetPhase) : firstDirectionCheck p = true := by
  cases p <;> decide +kernel

/-- Soundness of the five small Bool rows over actual source points. -/
theorem incoming_first (p : ResetPhase) :
    incomingDir p (firstIndex p) = firstDirection p := by
  exact of_decide_eq_true (firstDirection_checked p)

theorem first_receives (p : ResetPhase) :
    resetTile p (firstIndex p) (firstDirection p) = some (firstLabel p) := by
  rw [← incoming_first, resetTile_incoming]
  rfl

theorem outgoing_last (p : ResetPhase) :
    outgoingDir p (lastIndex p) = finalDirection p := by
  have hp := points_pos p
  have hn : ¬ (lastIndex p).val + 1 < (points p).length := by
    simp only [lastIndex]
    omega
  exact dif_neg hn

theorem last_exposes (p : ResetPhase) :
    resetTile p (lastIndex p) (finalDirection p) = some (finalLabel p) := by
  have hp := points_pos p
  have hn : ¬ (lastIndex p).val + 1 < (points p).length := by
    simp only [lastIndex]
    omega
  have hne : finalDirection p ≠ incomingDir p (lastIndex p) := by
    rw [← outgoing_last]
    exact (incoming_ne_outgoing p (lastIndex p)).symm
  unfold resetTile
  change (if finalDirection p = incomingDir p (lastIndex p) then _ else _) = _
  rw [if_neg hne, dif_neg hn]
  simp

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.incoming_first
#print axioms Tile.Section4.Round3.WorkingResetFibres.first_receives
#print axioms Tile.Section4.Round3.WorkingResetFibres.last_exposes
