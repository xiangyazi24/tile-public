/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTrvR5Route

@[expose] public section


/-!
The structural String family emitted by the source `f0_parts4()["TRV"]`
loop: native station roles together with all eleven keyed return routes.
External six-face comparison with the frozen v7g TRV row is deliberately a
separate check.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.TravelTrvR5Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def trvFamily : Family String :=
  Tile.Section4.U4.TravelTrvR5Station.stationFamily.union
    Tile.Section4.U4.TravelTrvR5Route.routeFamily

theorem trv_stock :
    trvFamily.stock =
      Tile.Section4.U4.TravelTrvR5Station.stationFamily.stock ∪
        Tile.Section4.U4.TravelTrvR5Route.routeFamily.stock := by
  exact Family.stock_union _ _

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Section4.U4.TravelTrvR5Station.stationFamily.stock ∨
      t ∈ Tile.Section4.U4.TravelTrvR5Route.routeFamily.stock := by
  simp only [trvFamily, Family.stock_union, Finset.mem_union]

theorem trv_fibre_eq_union (e : Direction 3) (p : GluePort String) :
    trvFamily.fibre e p =
      Tile.Section4.U4.TravelTrvR5Station.stationFamily.fibre e p ∪
        Tile.Section4.U4.TravelTrvR5Route.routeFamily.fibre e p := by
  simp only [trvFamily, Family.fibre_union]

#print axioms trv_stock
#print axioms mem_trvFamily_stock_iff
#print axioms trv_fibre_eq_union

end Tile.Section4.U4.TravelTrvR5Family
