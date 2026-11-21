/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts

@[expose] public section


/-! Compatibility interface for replaying the WorkingReset owner proofs without
the whole-phase pathGeometryCheck certificate. The names and signatures below
match the source geometry API used by the edge and boundary fibre modules. -/
set_option autoImplicit false
namespace Tile.Construction.Reset.WorkingResetGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.NativeReturn (toward)
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.WorkingReset

abbrev incomingDir := Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incomingDir
abbrev outgoingDir := Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.outgoingDir

theorem internal_toward_opposite (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    (toward ((points p)[i.val]) ((points p)[i.val+1]'hi)).opposite =
      toward ((points p)[i.val+1]'hi) ((points p)[i.val]) :=
  Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.internal_toward_opposite p i hi

theorem incoming_ne_outgoing (p : ResetPhase) (i : Fin (points p).length) :
    incomingDir p i ≠ outgoingDir p i :=
  Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.incoming_ne_outgoing p i

theorem resetTile_incoming (p : ResetPhase) (i : Fin (points p).length) :
    resetTile p i (incomingDir p i) =
      some (if i.val = 0 then firstLabel p else edge p (i.val-1)) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_incoming p i

theorem resetTile_internal_outgoing (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    resetTile p i (outgoingDir p i) = some (edge p i.val) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_internal_outgoing p i hi

theorem next_incomingDir (p : ResetPhase) (i : Fin (points p).length)
    (hi : i.val+1 < (points p).length) :
    incomingDir p ⟨i.val+1, hi⟩ = (outgoingDir p i).opposite :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.next_incomingDir p i hi

theorem resetTile_next_receives_toward (p : ResetPhase)
    (i : Fin (points p).length) (hi : i.val+1 < (points p).length) :
    resetTile p ⟨i.val+1, hi⟩
      (toward ((points p)[i.val]) ((points p)[i.val+1]'hi)).opposite =
      some (edge p i.val) :=
  Tile.Construction.Reset.ProbeTailWorkingResetGeometryPorts.resetTile_next_receives_toward p i hi

end Tile.Construction.Reset.WorkingResetGeometry
#print axioms Tile.Construction.Reset.WorkingResetGeometry.internal_toward_opposite
#print axioms Tile.Construction.Reset.WorkingResetGeometry.incoming_ne_outgoing
#print axioms Tile.Construction.Reset.WorkingResetGeometry.resetTile_next_receives_toward
