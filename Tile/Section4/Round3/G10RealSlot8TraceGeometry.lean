/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5FLaunchFree
import Tile.Section4.Round3.R5OutWindowGate
import Tile.Section4.U4.R5FanOutGateString
import Tile.Section4.Round3.R5ChainTableEqs
import Tile.Section4.Round3.R5ChainTableEqsLiftPass
import Tile.Section4.Round3.R5NativeDispDataPB

/-!
# The actual TDN trace in its station frame

The original numeric trace already has a structural ordered-position
theorem.  Normalizing it here exposes exactly the station, prefix,
descending segments, and head that the typed producer must render.
All control data remain arbitrary; no placeholder word is selected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G10RealSlot8TraceGeometry

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3

/-- The common ordered local cells, including the terminal gate. -/
def cells (p b : Bool) (w : List Bool) : List ScaleR5.Pt :=
  R5ChainTableEqsLiftPass.stationsOf (PassDriverTdnKTables.stationCells p) w.length (b :: w) ++
    R5ChainTableEqsLift.sxL (32 * (w.length : ℤ)) (PassDriverTdnKTables.prefixCells p) ++
    R5ChainTableEqsLiftPass.segsOf (PassDriverTdnKTables.segCells p) w.length (b :: w) ++ PassDriverTdnKTables.headCells p

/-- The original full numeric schedule has this exact ordered local
geometry, independently of the chosen reference system and base. -/
theorem original_cells (j : Fin 12)
    (S : System 3 PassDriverTDNPieceGenerated.Label)
    (p b : Bool) (w : List Bool) (u : Position 3) :
    (PassDriverTdnKPass.fullSched j S p b w u).map
      (fun pl => R5ChainTdnBox.legLocal w u pl.position) = cells p b w := by
  have h := congrArg (List.map (R5ChainTdmBox.tdmLocal w u))
    (R5ChainTableEqs.tdnk_fullSched_positions j S p u b w)
  rw [List.map_map, R5ChainTableEqsLiftPass.tdm_local_eq] at h
  exact h

end Tile.Section4.Round3.G10RealSlot8TraceGeometry

#print axioms Tile.Section4.Round3.G10RealSlot8TraceGeometry.original_cells