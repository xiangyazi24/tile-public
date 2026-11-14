/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED ROUND-3 TRAVEL V2 PACKED TABLE ROOT. DO NOT EDIT BY HAND.
   Generator: .tilecc/rebuild/tables/gen_round3_travel_v2_lean.py -/
module
public import Tile.Section4.Round3.TravelV2Gen.IncTab0
public import Tile.Section4.Round3.TravelV2Gen.IncTab1

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.TravelV2Gen

open Tile.Checker.PackedTable

/-- Incidence `j`: `row * 8 + direction index`, sorted by (code, direction, row). -/
noncomputable def incTab : Packed :=
  ⟨(.node incTabTree0 incTabTree1), 128, 22, 2978, 4194304⟩

end Tile.Section4.Round3.TravelV2Gen
