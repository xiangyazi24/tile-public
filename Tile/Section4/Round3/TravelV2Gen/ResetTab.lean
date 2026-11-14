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

/-- Leaves 0 … 0 of the packed table `resetTab`. -/
noncomputable def resetTabTree : NTree :=
  (.leaf 0x5d5b6bab61756baeada5d5b2bab59756a800005d56cbaacd75592eab55d568baac5755800000)

/-- `resetTab (p * 8 + key)`: the head row of the route of a live key (index 0: the blank guard row, never used). -/
noncomputable def resetTab : Packed :=
  ⟨resetTabTree, 1, 19, 3449, 524288⟩

end Tile.Section4.Round3.TravelV2Gen
