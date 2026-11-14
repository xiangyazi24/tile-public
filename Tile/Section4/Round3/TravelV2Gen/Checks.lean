/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED ROUND-3 TRAVEL V2 CHECK ASSEMBLY. DO NOT EDIT BY HAND.
   Generator: .tilecc/rebuild/tables/gen_round3_travel_v2_lean.py -/
module
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl000
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl001
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl002
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl003
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl004
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl005
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl006
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl007
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl008
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl009
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl010
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl011
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl012
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl013
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl014
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl015
public import Tile.Section4.Round3.TravelV2Gen.CheckTpl016

@[expose] public section


set_option autoImplicit false

/-! Assembly of the chunked kernel checks of the packed TRAVEL v2 data. -/

namespace Tile.Section4.Round3.TravelV2Gen

open Tile.Checker.PackedTable Tile.Checker.PackedStock Tile.Checker.PackedRoute

/-- The chunk sums of the nonblank-face count. -/
def rowCounts : List ℕ := [8189, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8191, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8196, 8192, 8192, 8192, 8192, 8192, 8640, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 8192, 9568, 9572, 8192, 8192, 8192, 8192, 8192, 8192, 4796]

theorem rowCounts_length : rowCounts.length = 76 := rfl

theorem tpl_chunks : ∀ k, k < 129 → allFrom tplOK (k * 16) 16 = true := by
  intro k hk
  interval_cases k
  exacts [tplChunk0, tplChunk1, tplChunk2, tplChunk3, tplChunk4, tplChunk5, tplChunk6, tplChunk7, tplChunk8, tplChunk9, tplChunk10, tplChunk11, tplChunk12, tplChunk13, tplChunk14, tplChunk15, tplChunk16, tplChunk17, tplChunk18, tplChunk19, tplChunk20, tplChunk21, tplChunk22, tplChunk23, tplChunk24, tplChunk25, tplChunk26, tplChunk27, tplChunk28, tplChunk29, tplChunk30, tplChunk31, tplChunk32, tplChunk33, tplChunk34, tplChunk35, tplChunk36, tplChunk37, tplChunk38, tplChunk39, tplChunk40, tplChunk41, tplChunk42, tplChunk43, tplChunk44, tplChunk45, tplChunk46, tplChunk47, tplChunk48, tplChunk49, tplChunk50, tplChunk51, tplChunk52, tplChunk53, tplChunk54, tplChunk55, tplChunk56, tplChunk57, tplChunk58, tplChunk59, tplChunk60, tplChunk61, tplChunk62, tplChunk63, tplChunk64, tplChunk65, tplChunk66, tplChunk67, tplChunk68, tplChunk69, tplChunk70, tplChunk71, tplChunk72, tplChunk73, tplChunk74, tplChunk75, tplChunk76, tplChunk77, tplChunk78, tplChunk79, tplChunk80, tplChunk81, tplChunk82, tplChunk83, tplChunk84, tplChunk85, tplChunk86, tplChunk87, tplChunk88, tplChunk89, tplChunk90, tplChunk91, tplChunk92, tplChunk93, tplChunk94, tplChunk95, tplChunk96, tplChunk97, tplChunk98, tplChunk99, tplChunk100, tplChunk101, tplChunk102, tplChunk103, tplChunk104, tplChunk105, tplChunk106, tplChunk107, tplChunk108, tplChunk109, tplChunk110, tplChunk111, tplChunk112, tplChunk113, tplChunk114, tplChunk115, tplChunk116, tplChunk117, tplChunk118, tplChunk119, tplChunk120, tplChunk121, tplChunk122, tplChunk123, tplChunk124, tplChunk125, tplChunk126, tplChunk127, tplChunk128]

/-- The driver tables are well-formed. -/
theorem driver_all : ∀ i, i < 2 * NS → driverOK i = true :=
  allFrom_zero_of driverOK (2 * NS) (by decide +kernel)

/-- **Every station template passes its checks.** -/
theorem tpl_all : ∀ t, t < 2064 → tplOK t = true :=
  allFrom_cover _ 16 129 2064 (by decide) tpl_chunks

end Tile.Section4.Round3.TravelV2Gen
