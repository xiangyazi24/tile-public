/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FLaunchFree
import Tile.Construction.Passes.Out.WindowGate
import Tile.Construction.Passes.Fan.OutGateString
import Tile.Construction.Chain.TdnBox
import Tile.Construction.Chain.TableEqsLiftPass
import Tile.Construction.Native.DispDataPB

/-!
# The actual TDN trace in its station frame

The TDN position schedule (`Tile.Construction.Passes.Tdn.KPass.fullCells`) already has a structural
ordered-position theorem.  Normalizing it here exposes exactly the station, prefix,
descending segments, and head that the typed producer must render.
All control data remain arbitrary; no placeholder word is selected.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailTraceGeometry

open Tile.ATAM Tile.Geometry

/-- The common ordered local cells, including the terminal gate. -/
def cells (p b : Bool) (w : List Bool) : List Tile.Construction.Model.Scale.Pt :=
  Tile.Construction.Chain.TableEqsLiftPass.stationsOf
      (Tile.Construction.Passes.Tdn.KTables.stationCells p) w.length (b :: w) ++
    Tile.Construction.Chain.TableEqsLift.sxL (32 * (w.length : ℤ))
        (Tile.Construction.Passes.Tdn.KTables.prefixCells p) ++
    Tile.Construction.Chain.TableEqsLiftPass.segsOf (Tile.Construction.Passes.Tdn.KTables.segCells
        p) w.length (b :: w) ++ Tile.Construction.Passes.Tdn.KTables.headCells p

/-- The TDN position schedule has this exact ordered local geometry, independently of
the base. (The numeric pass `fullSched` places these positions:
`original_cells`, module `R5TdnNumericBridge`.) -/
theorem fullCells_local (p b : Bool) (w : List Bool) (u : Position 3) :
    (Tile.Construction.Passes.Tdn.KPass.fullCells p b w u).map
        (Tile.Construction.Chain.TdnBox.legLocal w u) = cells p b w := by
  rw [← Tile.Construction.Chain.TdmBox.tdmSched_eq_fullCells]
  exact Tile.Construction.Chain.TableEqsLiftPass.tdm_local_eq p b w u

end Tile.Construction.Passes.Lift.TdnTailTraceGeometry

#print axioms Tile.Construction.Passes.Lift.TdnTailTraceGeometry.fullCells_local
