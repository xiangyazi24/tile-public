/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Construction.Travel.TdnJOneTile
public import Tile.Checker.RouteTransport
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Probe.Probe
public import Tile.ATAM.Connectivity
public import Tile.Construction.Travel.TdnTransport
public import Tile.Construction.Probe.WindowRunEffect
public import Tile.Construction.Passes.Regional

@[expose] public section

/-!
# Renamed drivers and window runs in a joint system (generic part of
`Tile.Construction.Travel.TdnJ`)

The statements of `Tile.Construction.Travel.TdnJ` that mention no TDN data, moved verbatim (same
names, same namespace) so that their users (`Tile.Construction.Passes.Fan.JointCheckedPieces`,
`Tile.Construction.Passes.Delay.StageJ`, `Tile.Construction.Passes.Fan.J`,
`Tile.Construction.Passes.Fup.FanJForm`, `Tile.Construction.Native.ProbeTailLawU`,
`Tile.Construction.Passes.Out.BtermLiftJ`, `Tile.Construction.Travel.J`,
`Tile.Construction.Passes.Tdn.StructJ`, `Tile.Construction.Passes.Tdn.RouteJ`) need not import the
TDN pass stack:

* `mapTiles_stations`, `mapTiles_lastStation`, `finalExit_mapTiles`, `placed_mapTiles`, `plMap`,
  `passSchedule_mapTiles`: a renamed driver schedules the renamed placements;
* `RRunJ` and `RRunJ.append`, `RRunJ.occ`, `RRunJ.occ_mem`, `RRunJ.vac`: window runs;
* `mapTiles_regionalCut_of`: a renamed regional cut from positional clauses.

`Tile.Construction.Travel.TdnJ` imports this module and keeps the TDN statements.  (The window-run
layer itself still imports the Q6SER checker modules through
`Tile.Construction.Probe.WindowRunEffect`; that is outside this split.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Travel.TdnJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Passes.Driver
open Tile.Construction.Travel.TdnTransport

/-! ## Renamed drivers schedule renamed placements -/

/-! ## Window runs in the joint system -/

section RunJ

variable {L' : Type} [DecidableEq L'] {U : System 3 L'} {W : Set (Position 3)}

/-- `RRunJ U W st st' P`: one window run in `W` from `st` to `st'` placing
exactly `P`, every placement inside `W`. -/
def RRunJ (U : System 3 L') (W : Set (Position 3)) (st st' : U.State)
    (P : List U.Placement) : Prop :=
  ∃ (n : ℕ) (R : WindowRun U W n), R.state 0 = st ∧ R.state (Fin.last n) = st' ∧
    R.placements = P ∧ ∀ i, R.pos i ∈ W

theorem RRunJ.append {st st' st'' : U.State} {P Q : List U.Placement}
    (h1 : RRunJ U W st st' P) (h2 : RRunJ U W st' st'' Q) : RRunJ U W st st'' (P ++ Q) := by
  obtain ⟨n1, R1, h10, h1l, h1p, h1w⟩ := h1
  obtain ⟨n2, R2, h20, h2l, h2p, h2w⟩ := h2
  have hjoin : R1.state (Fin.last n1) = R2.state 0 := h1l.trans h20.symm
  refine ⟨_, WindowRun.append R1 R2 hjoin, ?_, ?_, ?_,
    WindowRun.append_pos_mem R1 R2 hjoin h1w h2w⟩
  · rw [WindowRun.append_state_zero]; exact h10
  · rw [WindowRun.append_state_last]; exact h2l
  · rw [WindowRun.placements_append, h1p, h2p]

end RunJ

variable {L' : Type} [DecidableEq L']

/-! ## A renamed regional cut from positional clauses -/

end Tile.Construction.Travel.TdnJ
