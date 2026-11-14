/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED ROUND-3 TRAVEL V2 CHECK CHUNKS. DO NOT EDIT BY HAND.
   Generator: .tilecc/rebuild/tables/gen_round3_travel_v2_lean.py -/
module
public import Tile.Section4.Round3.TravelV2Defs

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.TravelV2Gen

open Tile.Checker.PackedTable Tile.Checker.PackedStock Tile.Checker.PackedRoute

theorem tplChunk128 : allFrom tplOK (128 * 16) 16 = true := by decide +kernel

end Tile.Section4.Round3.TravelV2Gen
