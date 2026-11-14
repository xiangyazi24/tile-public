/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.OutPrefixEffect
public import Tile.Section4.Round3.PassDriverBF0eOut
public import Tile.Section4.Round3.PassDriverBF0oOut
public import Tile.Section4.Round3.PassDriverBF1eOut
public import Tile.Section4.Round3.PassDriverBF1oOut
public import Tile.Section4.Round3.PassDriverBF2eOut
public import Tile.Section4.Round3.PassDriverBF2oOut
public import Tile.Section4.Round3.PassDriverBF3eOut
public import Tile.Section4.Round3.PassDriverBF3oOut
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! # The OUT prefix-effect fact on the eight installed OUT tables

One kernel evaluation of the linear `OutPrefixEffect.outCheck` per certified OUT table
(4 sides × 2 parities), and the record-tree fit of the four odd tables (the even ones are
`SelectTraceTable.treeOK_*`). Soundness is `OutPrefixEffect.outPrefixEffect_sound`. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.OutPrefixEffectBF

open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.OutPrefixEffect
open Tile.Section4.U4.SelectTraceTable (recTree TreeOK)

theorem treeOK_BF0o : TreeOK BF0o.data := by decide +kernel
theorem treeOK_BF1o : TreeOK BF1o.data := by decide +kernel
theorem treeOK_BF2o : TreeOK BF2o.data := by decide +kernel
theorem treeOK_BF3o : TreeOK BF3o.data := by decide +kernel

theorem check_0e : outCheck (recTree BF.data) BF.outTable = true := by decide +kernel
theorem check_0o : outCheck (recTree BF0o.data) BF0o.outTable = true := by decide +kernel
theorem check_1e : outCheck (recTree BF1e.data) BF1e.outTable = true := by decide +kernel
theorem check_1o : outCheck (recTree BF1o.data) BF1o.outTable = true := by decide +kernel
theorem check_2e : outCheck (recTree BF2e.data) BF2e.outTable = true := by decide +kernel
theorem check_2o : outCheck (recTree BF2o.data) BF2o.outTable = true := by decide +kernel
theorem check_3e : outCheck (recTree BF3e.data) BF3e.outTable = true := by decide +kernel
theorem check_3o : outCheck (recTree BF3o.data) BF3o.outTable = true := by decide +kernel

theorem fact_0e : OutPrefixEffectFact BF.outTable :=
  outPrefixEffect_sound _ Tile.Section4.U4.SelectTraceTable.treeOK_BF check_0e
theorem fact_0o : OutPrefixEffectFact BF0o.outTable :=
  outPrefixEffect_sound _ treeOK_BF0o check_0o
theorem fact_1e : OutPrefixEffectFact BF1e.outTable :=
  outPrefixEffect_sound _ Tile.Section4.U4.SelectTraceTable.treeOK_BF1e check_1e
theorem fact_1o : OutPrefixEffectFact BF1o.outTable :=
  outPrefixEffect_sound _ treeOK_BF1o check_1o
theorem fact_2e : OutPrefixEffectFact BF2e.outTable :=
  outPrefixEffect_sound _ Tile.Section4.U4.SelectTraceTable.treeOK_BF2e check_2e
theorem fact_2o : OutPrefixEffectFact BF2o.outTable :=
  outPrefixEffect_sound _ treeOK_BF2o check_2o
theorem fact_3e : OutPrefixEffectFact BF3e.outTable :=
  outPrefixEffect_sound _ Tile.Section4.U4.SelectTraceTable.treeOK_BF3e check_3e
theorem fact_3o : OutPrefixEffectFact BF3o.outTable :=
  outPrefixEffect_sound _ treeOK_BF3o check_3o

end Tile.Section4.Round3.OutPrefixEffectBF

#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_0e
#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_0o
#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_1e
#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_1o
#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_2e
#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_2o
#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_3e
#print axioms Tile.Section4.Round3.OutPrefixEffectBF.fact_3o
