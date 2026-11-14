/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralProbeStationShift

@[expose] public section


/-!
# Source-native PROBE6 bit station

This is the station rule of `c43_r1_r2_seam.native_and_guide` for the
`probe6_runtime` driver: eight native reader tiles, pitched store and return,
the LO3 guide junction, the 63 interior guide tiles, and the decision fork.
Its semantic index is parity, countdown state, input bit, and source role.
The after-row reset and full local stock are separate constructors.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralProbeStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralProbeState
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.Q6StructuralProbeStore
open Tile.Section4.Round3.Q6StructuralProbeNativeReturn
open Tile.Section4.Round3.Q6StructuralProbeGuide
open Tile.Section4.Round3.Q6StructuralProbeStationShift

/-- `private_native` removes the old LO3 launch and joins the guide. -/
def nativeLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if q = pos 7 1 0 && e = zp then none
    else if q = pos 7 1 0 && e = xp then some (.guide p next .entrance)
    else t e

def nativePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  readerPiece p s b ++ shiftedStorePiece p s b ++
    shiftedReturnPiece p s b ++
    (shiftedLoTail p s b).map fun (q,t) => (q, nativeLoTile p s b q t)

def resetKey : State → ResetKey
  | .done false => .continueKey
  | .done true => .terminalKey
  | s => .dormant s

def forkTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if e = xm then some (.guide p next .fork)
    else if e = zp then some (.north (.lo p next 3))
    else if e = yp then some (.resetStart p (resetKey next))
    else none

def stationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  nativePiece p s b ++ guidePiece p (step s b).2 ++
    [(pos 31 1 0, forkTile p s b)]

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (step s b).2 .fork) := by
  simp [forkTile, xm, zp, yp]

theorem fork_launch_port (p : Parity) (s : State) (b : Bool) :
    forkTile p s b zp = some (.north (.lo p (step s b).2 3)) := by
  simp [forkTile, xm, zp, yp]

end Tile.Section4.Round3.Q6StructuralProbeStation

#check Tile.Section4.Round3.Q6StructuralProbeStation.fork_guide_bond
#print axioms Tile.Section4.Round3.Q6StructuralProbeStation.fork_guide_bond
#check Tile.Section4.Round3.Q6StructuralProbeStation.fork_launch_port
#print axioms Tile.Section4.Round3.Q6StructuralProbeStation.fork_launch_port
