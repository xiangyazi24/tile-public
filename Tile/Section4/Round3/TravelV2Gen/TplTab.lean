/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED ROUND-3 TRAVEL V2 PACKED TABLE ROOT. DO NOT EDIT BY HAND.
   Generator: .tilecc/rebuild/tables/gen_round3_travel_v2_lean.py -/
module
public import Tile.Section4.Round3.TravelV2Gen.TplTab0
public import Tile.Section4.Round3.TravelV2Gen.TplTab1

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.TravelV2Gen

open Tile.Checker.PackedTable

/-- Template entry `e`: `key * 2^19 + row`. -/
noncomputable def tplTab : Packed :=
  ⟨(.node tplTabTree0 tplTabTree1), 128, 37, 1771, 137438953472⟩

end Tile.Section4.Round3.TravelV2Gen
