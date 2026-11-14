/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED ROUND-3 TRAVEL V2 PACKED TABLE. DO NOT EDIT BY HAND.
   Generator: .tilecc/rebuild/tables/gen_round3_travel_v2_lean.py -/
module
public import Tile.Checker.PackedTable

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.TravelV2Gen

open Tile.Checker.PackedTable

/-- Leaves 0 … 0 of the packed table `keyTab`. -/
noncomputable def keyTabTree : NTree :=
  (.leaf 0x1e3d51)

/-- `keyTab s`: the live key of state `s` (`0` none, `1 … 7` = TRVcD, TRVcT, TRVnD, TRVnT, TRVdlyD, TRVdlyT, TRVtdn). -/
noncomputable def keyTab : Packed :=
  ⟨keyTabTree, 1, 3, 21845, 8⟩

end Tile.Section4.Round3.TravelV2Gen
