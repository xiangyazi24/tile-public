/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.P5StringPrefix
public import Tile.Section4.U4.StructuralForkIdentity

@[expose] public section


/-! Actual station repair, then framing: raw PROBE ports use the frame decoder;
the selected yp/#side0 branch is excluded separately. A concrete legal
terminal transition supplies stock membership, not an assumed old-key premise.
This is one structural station family, not installed full-stock acceptance.
-/
set_option autoImplicit false
namespace Tile.Section4.U4.P5FramedStationGuide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3
open Q6StructuralProbeState Q6StructuralProbeReader
open Z10BStructuralProbeSemantics P5ForkReplacementDesign

/-- A legal strict prefix of END with borrow=true. This is a semantic stock
witness, not a claim that a seed-fed execution reaches the state. -/
def terminalPredecessor : State :=
  .ending true ⟨Q6StructuralState.endWord.take 5, by decide⟩

theorem terminal_step : step terminalPredecessor false = (false, .done true) := by
  decide +kernel

def terminalIndex (p : Bool) : Q6StructuralProbeFamily.StationIndex :=
  ⟨(p, terminalPredecessor, false), finalForkIndex p terminalPredecessor false⟩

theorem terminalIndex_isTerminal (p : Bool) : IsTerminalStationRole (terminalIndex p) := by
  refine ⟨rfl, ?_⟩
  exact congrArg Prod.snd terminal_step

/-- oldFork is DEFINED as frame-after-sideZeroFork, exactly the order of the
actual installed structural station. There is no alternative tag order here. -/
theorem terminal_gen_eq_oldFork (j : Fin 4) (p : Bool) :
    (FrozenFrames.family j Z10BStructuralProbe.stationFamily).gen (terminalIndex p) =
      oldFork j p := by
  exact P5StructuralForkIdentity.framed_terminal_gen_eq_oldFork j (terminalIndex p)
    (terminalIndex_isTerminal p)

theorem oldFork_mem_framed_station (j : Fin 4) (p : Bool) :
    oldFork j p ∈ (FrozenFrames.family j Z10BStructuralProbe.stationFamily).stock := by
  rw [← terminal_gen_eq_oldFork j p]
  exact Family.gen_mem_stock _ _

end Tile.Section4.U4.P5FramedStationGuide

#print axioms Tile.Section4.U4.P5FramedStationGuide.terminal_step
#print axioms Tile.Section4.U4.P5FramedStationGuide.oldFork_mem_framed_station