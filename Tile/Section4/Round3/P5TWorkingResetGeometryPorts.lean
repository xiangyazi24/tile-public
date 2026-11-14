/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TWorkingResetGeometryDirections

@[expose] public section


/-! Actual working-reset source tiles at their symbolic input and internal
output ports. This is the geometry dependency of edge-fibre replay. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TWorkingResetGeometryPorts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Q6StructuralNativeReturn (toward)
open Q6StructuralStitch (ResetPhase points)
open Q6StructuralWorkingReset
open P5TWorkingResetGeometryDirections

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) := by
  simp only [resetTile, incomingDir, if_pos rfl]

theorem resetTile_internal_outgoing (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    resetTile p i (outgoingDir p i) = some (edge p i.val) := by
  have hne := (incoming_ne_outgoing p i).symm
  unfold resetTile
  change (if outgoingDir p i = incomingDir p i then _ else _) = _
  rw [if_neg hne, dif_pos hi]
  simp [outgoingDir, hi]

theorem next_incomingDir (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    incomingDir p ⟨i.val+1, hi⟩ = (outgoingDir p i).opposite := by
  rw [outgoingDir, dif_pos hi, internal_toward_opposite p i hi]
  simp [incomingDir]

theorem resetTile_next_receives (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    resetTile p ⟨i.val+1, hi⟩ (outgoingDir p i).opposite =
      some (edge p i.val) := by
  rw [← next_incomingDir p i hi, resetTile_incoming]
  simp

/-- Exact adapter for the an earlier draft edge-fibre singleton proof. -/
theorem resetTile_next_receives_toward (p : ResetPhase)
    (i : Fin (points p).length) (hi : i.val+1 < (points p).length) :
    resetTile p ⟨i.val+1, hi⟩
      (toward ((points p)[i.val]) ((points p)[i.val+1]'hi)).opposite =
      some (edge p i.val) := by
  simpa only [outgoingDir, dif_pos hi] using resetTile_next_receives p i hi

end Tile.Section4.Round3.P5TWorkingResetGeometryPorts
#print axioms Tile.Section4.Round3.P5TWorkingResetGeometryPorts.resetTile_internal_outgoing
#print axioms Tile.Section4.Round3.P5TWorkingResetGeometryPorts.resetTile_next_receives_toward
