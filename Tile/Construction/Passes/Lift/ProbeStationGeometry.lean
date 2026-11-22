/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.ProbeNumericGeometry
public import Tile.Construction.Passes.Lift.ProbeTransition

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.ProbeStationGeometry
open Tile.Construction.Probe.Lu (sourceParity)
open ProbeState (sourceState)

/-- The unchanged numeric station and the typed station at its translated
state have exactly the same ordered positions. Tile-label correspondence
is separate; this theorem transports only the established emitted-bit flag. -/
theorem station_positions_eq (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool) :
    (Tile.Construction.Probe.Probe.localMoves p s b).map Prod.fst =
      (Tile.Construction.Prefix.ProbeStation.stationPiece (sourceParity p) (sourceState s) b).map
        Prod.fst := by
  rw [Tile.Construction.Passes.Lift.ProbeNumericGeometry.numeric_positions,
    Tile.Construction.Passes.Lift.ProbeGeometry.station_geometry,
    Tile.Construction.Passes.Lift.ProbeTransition.pdelta_written]

#print axioms station_positions_eq
end Tile.Construction.Passes.Lift.ProbeStationGeometry
