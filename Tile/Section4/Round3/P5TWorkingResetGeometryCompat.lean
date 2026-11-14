/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TWorkingResetGeometryPorts

@[expose] public section


/-! Compatibility interface for replaying the WorkingReset owner proofs without
the whole-phase pathGeometryCheck certificate. The names and signatures below
match the source geometry API used by the edge and boundary fibre modules. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Q6StructuralNativeReturn (toward)
open Q6StructuralStitch (ResetPhase points)
open Q6StructuralWorkingReset

abbrev incomingDir := P5TWorkingResetGeometryDirections.incomingDir
abbrev outgoingDir := P5TWorkingResetGeometryDirections.outgoingDir

theorem internal_toward_opposite (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    (toward ((points p)[i.val]) ((points p)[i.val+1]'hi)).opposite =
      toward ((points p)[i.val+1]'hi) ((points p)[i.val]) :=
  P5TWorkingResetGeometryDirections.internal_toward_opposite p i hi

theorem incoming_ne_outgoing (p : ResetPhase) (i : Fin (points p).length) :
    incomingDir p i ≠ outgoingDir p i :=
  P5TWorkingResetGeometryDirections.incoming_ne_outgoing p i

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  P5TWorkingResetGeometryPorts.resetTile_incoming p i

theorem resetTile_internal_outgoing (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    resetTile p i (outgoingDir p i) = some (edge p i.val) :=
  P5TWorkingResetGeometryPorts.resetTile_internal_outgoing p i hi

theorem next_incomingDir (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    incomingDir p ⟨i.val+1, hi⟩ = (outgoingDir p i).opposite :=
  P5TWorkingResetGeometryPorts.next_incomingDir p i hi

theorem resetTile_next_receives (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    resetTile p ⟨i.val+1, hi⟩ (outgoingDir p i).opposite =
      some (edge p i.val) :=
  P5TWorkingResetGeometryPorts.resetTile_next_receives p i hi

theorem resetTile_next_receives_toward (p : ResetPhase)
    (i : Fin (points p).length) (hi : i.val+1 < (points p).length) :
    resetTile p ⟨i.val+1, hi⟩
      (toward ((points p)[i.val]) ((points p)[i.val+1]'hi)).opposite =
      some (edge p i.val) :=
  P5TWorkingResetGeometryPorts.resetTile_next_receives_toward p i hi

end Tile.Section4.Round3.WorkingResetGeometry
#print axioms Tile.Section4.Round3.WorkingResetGeometry.internal_toward_opposite
#print axioms Tile.Section4.Round3.WorkingResetGeometry.incoming_ne_outgoing
#print axioms Tile.Section4.Round3.WorkingResetGeometry.resetTile_next_receives_toward
