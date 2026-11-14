/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeNumericGeometry
public import Tile.Section4.Round3.G1P5ProbeTransition

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.Round3.G1P5ProbeStationGeometry
open ProbeLu (sourceParity)
open ProbeState (sourceState)

/-- The unchanged numeric station and the typed station at its translated
state have exactly the same ordered positions. Tile-label correspondence
is separate; this theorem transports only the established emitted-bit flag. -/
theorem station_positions_eq (p : Q6serGen.Parity) (s : Q6serGen.PState) (b : Bool) :
    (PassDriverProbe.localMoves p s b).map Prod.fst =
      (Q6StructuralProbeStation.stationPiece (sourceParity p) (sourceState s) b).map
        Prod.fst := by
  rw [G1P5ProbeNumericGeometry.numeric_positions,
    G1P5ProbeGeometry.station_geometry,
    G1P5ProbeTransition.pdelta_written]

#print axioms station_positions_eq
end Tile.Section4.Round3.G1P5ProbeStationGeometry
