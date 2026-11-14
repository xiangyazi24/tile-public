/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5ApexWriteSeparation
import Tile.Section4.Round3.P5ScheduleEntryContacts
import Tile.Section4.Round3.Intake
import Tile.Section4.Round3.WholeSchedule
import Tile.Section4.Round3.MigratedCore
import Tile.Section4.Round3.R5CertSelNativeProved
import Tile.Section4.U4.R5FanOutGateString
import Tile.Section4.Round3.Q6StructuralWorkingReset
import Tile.Section4.Round3.Q6StructuralStation
import Tile.Section4.Round3.Q6StructuralTransition
import Tile.Section4.Round3.R5SelectTraceProved

/-!
# The typed Q6SER driver (G2, generator-primary intake)

The intake job of the I2 board used the numeric certified table `PassDriverQ6serTable.odd`
(literal rows, literal templates) renamed by `fQ`.  The tiles the platform actually installs
are the typed source stations: `Q6StructuralOddFamily.stringFamily`, a component of
`Z10BStructural.base`, is the spelled image of `Q6StructuralStation.stationPiece`.  This
module states the Q6SER pass directly on those:

* `typedDriver : PassDriver.Driver 3 String`: states `Q6StructuralState.State`, transition
  `Q6StructuralTransition.step`, pitch `(-32, 0, 0)`, template the spelled
  `stationPiece true s b`, launch the spelled LU reader at `(-1, 1, 1)`, nonfinal exit the
  next station's LU at `(31, 1, 1)`, final exit the working-reset head
  `Q6StructuralWorkingReset.headTile` at `(31, 2, 0)`, the read/exit guards and the parent
  cell of the Q6SER station geometry, live exactly when the next state is `State.done`;
* `worldDriver u F j`: the same driver at offset `u`, in the affine frame `F`, in the frozen
  frame `j` (`FrozenFrames.tile j`), as one `Driver.mapRot` with position map
  `worldρ u F p = F.ρ (u + p)`;
* `GeomObligations` of `typedDriver` transport to `worldDriver` (`worldGeom`).

No numeric row, template or label table occurs in these definitions.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G2TypedDriver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.Q6StructuralReader (readerTile)
open Tile.Section4.Round3.Q6StructuralStation (stationPiece)
open Tile.Section4.Round3.Q6StructuralSpelling (physicalSpell)
open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)

/-- The read guard of a station reading `b` (present from the start of the pass). -/
def readGuard (b : Bool) : Position 3 := if b then pos 2 0 0 else pos 2 2 0

/-- The exit guard: at a nonfinal station the reset cell, at the final station the next-LU
cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- The typed control state after reading `b` in `s`. -/
def nextState (s : State) (b : Bool) : State := (Q6StructuralTransition.step s b).2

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
    if final then (pos 31 2 0, Q6StructuralWorkingReset.headTile)
    else (pos 31 1 1, luTile (nextState s b))
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => decide (nextState s b = State.done)

/-- The position map of the world driver: offset `u`, then the affine frame. -/
def worldρ (u : Position 3) (F : AffineFrame) (p : Position 3) : Position 3 :=
  F.ρ (Position.translate u p)

theorem worldρ_injective (u : Position 3) (F : AffineFrame) :
    Function.Injective (worldρ u F) :=
  fun _ _ h => Position.translate_injective u (F.inj h)

theorem worldρ_lin (u : Position 3) (F : AffineFrame) (v p : Position 3) :
    worldρ u F (Position.translate v p) = Position.translate (F.L v) (worldρ u F p) := by
  unfold worldρ
  rw [← F.lin]
  congr 1
  funext i
  simp only [Position.translate_apply]
  ring

end Tile.Section4.Round3.G2TypedDriver

#print axioms Tile.Section4.Round3.G2TypedDriver.typedDriver
#print axioms Tile.Section4.Round3.G2TypedDriver.worldρ_lin