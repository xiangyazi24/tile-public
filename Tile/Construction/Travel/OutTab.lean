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

namespace Tile.Construction.Travel.PackedTables

open Tile.Checker.PackedTable

/-- Leaves 0 … 0 of the packed table `outTab`. -/
noncomputable def outTabTree : NTree :=
  (.leaf 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaaaaaaa2aaaaaaeaaaaaaa2aaaaaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaa8a88aaaaaaaa2aaaaaaaaaaa2aaaaaaaaaaaaaaaaaaaaaa2aaaa2aaaaaaaaaa2aaaaaaaaaaaaaaaaaa9aaa9aaaaaaaaaaaa2aaaaaaabaaaaaaaaaaaaaaaaaaaaaaaaaaaa0aaaaa)

/-- `outTab (2 * s + b)`: the bit the station writes (the Mealy output). -/
noncomputable def outTab : Packed :=
  ⟨outTabTree, 1, 1, 65536, 2⟩

end Tile.Construction.Travel.PackedTables
