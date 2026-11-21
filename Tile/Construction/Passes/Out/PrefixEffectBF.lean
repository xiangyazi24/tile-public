/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.PrefixEffect
public import Tile.Construction.Select.BF0eOut
public import Tile.Construction.Select.BF0oOut
public import Tile.Construction.Select.BF1eOut
public import Tile.Construction.Select.BF1oOut
public import Tile.Construction.Select.BF2eOut
public import Tile.Construction.Select.BF2oOut
public import Tile.Construction.Select.BF3eOut
public import Tile.Construction.Select.BF3oOut
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! # The OUT prefix-effect fact on the eight installed OUT tables

One kernel evaluation of the linear `Tile.Construction.Passes.Out.PrefixEffect.outCheck` per certified OUT table
(4 sides × 2 parities), and the record-tree fit of the four odd tables (the even ones are
`Tile.Construction.Select.TraceTable.treeOK_*`). Soundness is `Tile.Construction.Passes.Out.PrefixEffect.outPrefixEffect_sound`. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffectBF

open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.PrefixEffect
open Tile.Construction.Select.TraceTable (recTree TreeOK)

/-- The tree fits of the odd tables are the certificate modules' `treeOK`. -/
theorem treeOK_BF0o : TreeOK BF0o.data := BF0o.treeOK
theorem treeOK_BF1o : TreeOK BF1o.data := BF1o.treeOK
theorem treeOK_BF2o : TreeOK BF2o.data := BF2o.treeOK
theorem treeOK_BF3o : TreeOK BF3o.data := BF3o.treeOK

/-- `outCheck` reads only `n`, the machine tables, the OUT start and the OUT codes. -/
theorem outCheck_congr {B B' : BFOutTable} (hn : B.base.data.n = B'.base.data.n)
    (hk : B.base.data.keyTable = B'.base.data.keyTable)
    (ho : B.base.data.optTable = B'.base.data.optTable) (hs : B.outStart = B'.outStart)
    (hc : B.outCode = B'.outCode) :
    outCheck (recTree B.base.data) B = outCheck (recTree B'.base.data) B' := by
  unfold outCheck detCheck recTree
  rw [hn, hk, ho, hs, hc]

theorem check_0e : outCheck (recTree BF.data) BF.outTable = true := by decide +kernel
/-- The parity-`o` table of side `0` has the machine table, OUT start and OUT codes of `BF`. -/
theorem check_0o : outCheck (recTree BF0o.data) BF0o.outTable = true :=
  (outCheck_congr (B := BF0o.outTable) (B' := BF.outTable) rfl rfl rfl rfl rfl).trans check_0e
theorem check_1e : outCheck (recTree BF1e.data) BF1e.outTable = true := by decide +kernel
/-- The parity-`o` table of side `1` has the machine table, OUT start and OUT codes of `BF1e`. -/
theorem check_1o : outCheck (recTree BF1o.data) BF1o.outTable = true :=
  (outCheck_congr (B := BF1o.outTable) (B' := BF1e.outTable) rfl rfl rfl rfl rfl).trans check_1e
theorem check_2e : outCheck (recTree BF2e.data) BF2e.outTable = true := by decide +kernel
/-- The parity-`o` table of side `2` has the machine table, OUT start and OUT codes of `BF2e`. -/
theorem check_2o : outCheck (recTree BF2o.data) BF2o.outTable = true :=
  (outCheck_congr (B := BF2o.outTable) (B' := BF2e.outTable) rfl rfl rfl rfl rfl).trans check_2e
theorem check_3e : outCheck (recTree BF3e.data) BF3e.outTable = true := by decide +kernel
/-- The parity-`o` table of side `3` has the machine table, OUT start and OUT codes of `BF3e`. -/
theorem check_3o : outCheck (recTree BF3o.data) BF3o.outTable = true :=
  (outCheck_congr (B := BF3o.outTable) (B' := BF3e.outTable) rfl rfl rfl rfl rfl).trans check_3e

theorem fact_0e : OutPrefixEffectFact BF.outTable :=
  outPrefixEffect_sound _ Tile.Construction.Select.TraceTable.treeOK_BF check_0e
theorem fact_0o : OutPrefixEffectFact BF0o.outTable :=
  outPrefixEffect_sound _ treeOK_BF0o check_0o
theorem fact_1e : OutPrefixEffectFact BF1e.outTable :=
  outPrefixEffect_sound _ Tile.Construction.Select.TraceTable.treeOK_BF1e check_1e
theorem fact_1o : OutPrefixEffectFact BF1o.outTable :=
  outPrefixEffect_sound _ treeOK_BF1o check_1o
theorem fact_2e : OutPrefixEffectFact BF2e.outTable :=
  outPrefixEffect_sound _ Tile.Construction.Select.TraceTable.treeOK_BF2e check_2e
theorem fact_2o : OutPrefixEffectFact BF2o.outTable :=
  outPrefixEffect_sound _ treeOK_BF2o check_2o
theorem fact_3e : OutPrefixEffectFact BF3e.outTable :=
  outPrefixEffect_sound _ Tile.Construction.Select.TraceTable.treeOK_BF3e check_3e
theorem fact_3o : OutPrefixEffectFact BF3o.outTable :=
  outPrefixEffect_sound _ treeOK_BF3o check_3o

end Tile.Construction.Passes.Out.PrefixEffectBF

#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_0e
#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_0o
#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_1e
#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_1o
#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_2e
#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_2o
#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_3e
#print axioms Tile.Construction.Passes.Out.PrefixEffectBF.fact_3o
