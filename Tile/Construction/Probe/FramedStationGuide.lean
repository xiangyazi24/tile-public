/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.ProbeTailStringPrefix
public import Tile.Construction.Probe.ForkIdentity

@[expose] public section


/-! Actual station repair, then framing: raw PROBE ports use the frame decoder;
the selected yp/#side0 branch is excluded separately. A concrete legal
terminal transition supplies stock membership, not an assumed old-key premise.
This is one structural station family, not installed full-stock acceptance.
-/
set_option autoImplicit false
namespace Tile.Construction.Probe.P5FramedStationGuide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.ProbeState Tile.Construction.Prefix.ProbeReader
open Tile.Construction.FrameZero.ProbeSemantics
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- A legal strict prefix of END with borrow=true. This is a semantic stock
witness, not a claim that a seed-fed execution reaches the state. -/
def terminalPredecessor : State :=
  .ending true ⟨Tile.Construction.Prefix.State.endWord.take 5, by decide⟩

theorem terminal_step : step terminalPredecessor false = (false, .done true) := by
  decide +kernel

def terminalIndex (p : Bool) : Tile.Construction.Prefix.ProbeFamily.StationIndex :=
  ⟨(p, terminalPredecessor, false), finalForkIndex p terminalPredecessor false⟩

theorem terminalIndex_isTerminal (p : Bool) : IsTerminalStationRole (terminalIndex p) := by
  refine ⟨rfl, ?_⟩
  exact congrArg Prod.snd terminal_step

/-- oldFork is DEFINED as frame-after-sideZeroFork, exactly the order of the
actual installed structural station. There is no alternative tag order here. -/
theorem terminal_gen_eq_oldFork (j : Fin 4) (p : Bool) :
    (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.stationFamily).gen
        (terminalIndex p) =
      oldFork j p := by
  exact P5StructuralForkIdentity.framed_terminal_gen_eq_oldFork j (terminalIndex p)
    (terminalIndex_isTerminal p)

theorem oldFork_mem_framed_station (j : Fin 4) (p : Bool) :
    oldFork j p ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.FrameZero.Probe.stationFamily).stock := by
  rw [← terminal_gen_eq_oldFork j p]
  exact Tile.Construction.Family.Family.gen_mem_stock _ _

end Tile.Construction.Probe.P5FramedStationGuide

#print axioms Tile.Construction.Probe.P5FramedStationGuide.terminal_step
#print axioms Tile.Construction.Probe.P5FramedStationGuide.oldFork_mem_framed_station