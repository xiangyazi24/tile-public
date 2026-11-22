/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact source support needed by the later aggregate seam-repair adapter. -/
module
public import Tile.Construction.Reset.ProbeTailWorkingResetGeometryCompat
public import Tile.Construction.Return.PeriodicReturnSupport
public import Tile.Construction.Frames.Frozen

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Reset.WorkingResetFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Stitch (ResetPhase points)
open Tile.Construction.Prefix.WorkingReset
open Tile.Construction.Prefix.Return (zm)
open Tile.Construction.Reset.WorkingResetGeometry
open Tile.Construction.Return.PeriodicReturnFibres (TwoSupported twoSupported_map)

theorem resetTile_twoSupported (p : ResetPhase) (i : Fin (points p).length) :
    TwoSupported (resetTile p i) := by
  refine ⟨incomingDir p i, outgoingDir p i, ?_⟩
  intro e hin hout
  unfold resetTile
  change (if e = incomingDir p i then _ else _) = none
  rw [if_neg hin]
  by_cases hn : i.val + 1 < (points p).length
  · rw [dif_pos hn]
    have ho : e ≠ Tile.Construction.Prefix.NativeReturn.toward
        ((points p)[i.val]) ((points p)[i.val + 1]'hn) := by
      simpa only
          [outgoingDir,
          Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.outgoingDir,
        dif_pos hn] using hout
    exact if_neg ho
  · rw [dif_neg hn]
    have ho : e ≠ finalDirection p := by
      simpa only
          [outgoingDir,
          Tile.Construction.Prefix.ProbeTailWorkingResetGeometryDirections.outgoingDir,
        dif_neg hn] using hout
    exact if_neg ho

theorem frozen_resetTile_twoSupported (p : ResetPhase) (i : Fin (points p).length)
    (j : Fin 4) : TwoSupported (Tile.Construction.Frames.Frozen.tile j (resetTile p i)) :=
  twoSupported_map _ (Tile.Construction.Frames.Frozen.label j)
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        (resetTile_twoSupported p i)

/-- The true three-face fork is distinguished from an old deletion key by
its nonblank downward face; it is not treated as a two-face serial tile. -/
theorem resetFork_zm (b : Bool) :
    resetFork b zm = some (firstLabel (if b then .lowerFirst else .lowerMiddle)) := by
  cases b <;> rfl

end Tile.Construction.Reset.WorkingResetFibres

#print axioms Tile.Construction.Reset.WorkingResetFibres.resetTile_twoSupported
#print axioms Tile.Construction.Reset.WorkingResetFibres.frozen_resetTile_twoSupported
#print axioms Tile.Construction.Reset.WorkingResetFibres.resetFork_zm
