/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED ROUND-3 TRAVEL V2 PACKED TABLE ROOT. DO NOT EDIT BY HAND.
   Generator: .tilecc/rebuild/tables/gen_round3_travel_v2_lean.py -/
module
public import Tile.Section4.Round3.TravelV2Gen.RowTab0
public import Tile.Section4.Round3.TravelV2Gen.RowTab1
public import Tile.Section4.Round3.TravelV2Gen.RowTab2
public import Tile.Section4.Round3.TravelV2Gen.RowTab3

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.TravelV2Gen

open Tile.Checker.PackedTable

/-- Row `i` of the stock: its six face codes, 19 bits each, `xm xp ym yp zm zp` from the low end. -/
noncomputable def rowTab : Packed :=
  ⟨(.node (.node rowTabTree0 rowTabTree1) (.node rowTabTree2 rowTabTree3)), 512, 114, 574, 20769187434139310514121985316880384⟩

end Tile.Section4.Round3.TravelV2Gen
