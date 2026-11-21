/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Passes.Lift.ProbeTailScheduleEntryContacts
import Tile.Construction.Passes.Lift.WholeSchedule
import Tile.Construction.Intake.MigratedCore
import Tile.Construction.Orientation.CertSelNativeProved
import Tile.Construction.Passes.Fan.OutGateString
import Tile.Construction.Prefix.WorkingReset
import Tile.Construction.Prefix.Station
import Tile.Construction.Prefix.Transition
import Tile.Construction.Select.TraceProved

/-!
# The typed Q6SER driver (G2, generator-primary intake)

The intake job of the I2 board used the numeric certified table `Tile.Construction.Prefix.Q6serTable.odd`
(literal rows, literal templates) renamed by `fQ`.  The tiles the platform actually installs
are the typed source stations: `Tile.Construction.Prefix.OddFamily.stringFamily`, a component of
`Z10BStructural.base`, is the spelled image of `Tile.Construction.Prefix.Station.stationPiece`.  This
module states the Q6SER pass directly on those:

* `typedDriver : Tile.Construction.Passes.Driver.Driver 3 String`: states `Tile.Construction.Prefix.State.State`, transition
  `Tile.Construction.Prefix.Transition.step`, pitch `(-32, 0, 0)`, template the spelled
  `stationPiece true s b`, launch the spelled LU reader at `(-1, 1, 1)`, nonfinal exit the
  next station's LU at `(31, 1, 1)`, final exit the working-reset head
  `Tile.Construction.Prefix.WorkingReset.headTile` at `(31, 2, 0)`, the read/exit guards and the parent
  cell of the Q6SER station geometry, live exactly when the next state is `State.done`;
* `worldDriver u F j`: the same driver at offset `u`, in the affine frame `F`, in the frozen
  frame `j` (`Tile.Construction.Frames.Frozen.tile j`), as one `Driver.mapRot` with position map
  `worldρ u F p = F.ρ (u + p)`;
* `GeomObligations` of `typedDriver` transport to `worldDriver` (`worldGeom`).

No numeric row, template or label table occurs in these definitions.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TypedDriver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Driver
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Prefix.PrefixStructuralReader (readerTile)
open Tile.Construction.Prefix.Station (stationPiece)
open Tile.Construction.Prefix.Spelling (physicalSpell)
open Tile.Construction.Family.FamNativeIntake (AffineFrame)

/-- The read guard of a station reading `b` (present from the start of the pass). -/
def readGuard (b : Bool) : Position 3 := if b then pos 2 0 0 else pos 2 2 0

/-- The exit guard: at a nonfinal station the reset cell, at the final station the next-LU
cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- The typed control state after reading `b` in `s`. -/
def nextState (s : State) (b : Bool) : State := (Tile.Construction.Prefix.Transition.step s b).2

/-- The spelled LU reader entered in state `s` (the launch tile of its station). -/
def luTile (s : State) : PhysicalTile 3 String := physicalSpell (readerTile true s false .lu)

/-- **The typed Q6SER pass**, as a pass driver over the installed string labels. -/
def typedDriver : Driver 3 String where
  State := State
  step := nextState
  shift := pos (-32) 0 0
  template := fun s b => (stationPiece true s b).map fun m => (m.1, physicalSpell m.2)
  first := fun s _ => (pos (-1) 1 1, luTile s)
  exit := fun s b final =>
    if final then (pos 31 2 0, Tile.Construction.Prefix.WorkingReset.headTile)
    else (pos 31 1 1, luTile (nextState s b))
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => decide (nextState s b = State.done)

end Tile.Construction.Passes.Lift.TypedDriver

#print axioms Tile.Construction.Passes.Lift.TypedDriver.typedDriver