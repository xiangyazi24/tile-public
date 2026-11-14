/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact source support needed by the later aggregate seam-repair adapter. -/
module
public import Tile.Section4.Round3.P5TWorkingResetGeometryCompat
public import Tile.Section4.Round3.PeriodicReturnSupport
public import Tile.Section4.U4.FrozenFrames

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralStitch (ResetPhase points)
open Tile.Section4.Round3.Q6StructuralWorkingReset
open Tile.Section4.Round3.Q6StructuralReturn (zm)
open Tile.Section4.Round3.WorkingResetGeometry
open Tile.Section4.Round3.PeriodicReturnFibres (TwoSupported twoSupported_map)

theorem resetTile_twoSupported (p : ResetPhase) (i : Fin (points p).length) :
    TwoSupported (resetTile p i) := by
  refine ⟨incomingDir p i, outgoingDir p i, ?_⟩
  intro e hin hout
  unfold resetTile
  change (if e = incomingDir p i then _ else _) = none
  rw [if_neg hin]
  by_cases hn : i.val + 1 < (points p).length
  · rw [dif_pos hn]
    have ho : e ≠ Q6StructuralNativeReturn.toward
        ((points p)[i.val]) ((points p)[i.val + 1]'hn) := by
      simpa only [outgoingDir, P5TWorkingResetGeometryDirections.outgoingDir,
        dif_pos hn] using hout
    exact if_neg ho
  · rw [dif_neg hn]
    have ho : e ≠ finalDirection p := by
      simpa only [outgoingDir, P5TWorkingResetGeometryDirections.outgoingDir,
        dif_neg hn] using hout
    exact if_neg ho

theorem frozen_resetTile_twoSupported (p : ResetPhase) (i : Fin (points p).length)
    (j : Fin 4) : TwoSupported (FrozenFrames.tile j (resetTile p i)) :=
  twoSupported_map _ (FrozenFrames.label j)
    (FrameAction.dirPerm (QT.rhoPow j.val)).symm (resetTile_twoSupported p i)

/-- The true three-face fork is distinguished from an old deletion key by
its nonblank downward face; it is not treated as a two-face serial tile. -/
theorem resetFork_zm (b : Bool) :
    resetFork b zm = some (firstLabel (if b then .lowerFirst else .lowerMiddle)) := by
  cases b <;> rfl

end Tile.Section4.Round3.WorkingResetFibres

#print axioms Tile.Section4.Round3.WorkingResetFibres.resetTile_twoSupported
#print axioms Tile.Section4.Round3.WorkingResetFibres.frozen_resetTile_twoSupported
#print axioms Tile.Section4.Round3.WorkingResetFibres.resetFork_zm
