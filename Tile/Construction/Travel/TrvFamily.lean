/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Travel.TrvRoute

@[expose] public section


/-!
The structural String family emitted by the source `f0_parts4()["TRV"]`
loop: native station roles together with all eleven keyed return routes.
External six-face comparison with the frozen v7g TRV row is deliberately a
separate check.
-/

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def trvFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Travel.TrvStation.stationFamily.union
    Tile.Construction.Travel.TrvRoute.routeFamily

theorem trv_stock :
    trvFamily.stock =
      Tile.Construction.Travel.TrvStation.stationFamily.stock ∪
        Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  exact Tile.Construction.Family.Family.stock_union _ _

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

theorem trv_fibre_eq_union (e : Direction 3) (p : GluePort String) :
    trvFamily.fibre e p =
      Tile.Construction.Travel.TrvStation.stationFamily.fibre e p ∪
        Tile.Construction.Travel.TrvRoute.routeFamily.fibre e p := by
  simp only [trvFamily, Tile.Construction.Family.Family.fibre_union]

#print axioms trv_stock
#print axioms mem_trvFamily_stock_iff
#print axioms trv_fibre_eq_union

end Tile.Construction.Travel.TrvFamily
