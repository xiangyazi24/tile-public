/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.PrefixLocal
public import Tile.Construction.Select.PrefixNames
public import Tile.Construction.Select.PrefixEffect
public import Tile.Construction.Select.BF2eSelect
public import Tile.Construction.Select.PrefixEffectBF
public import Tile.Construction.Select.PrefixLocalTransfer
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


/-! The complete installed BF2e prefix-effect contract. The local transition check
is the `BF` check, transferred: the BF2e machine table agrees with the `BF` table
outside `BF2e.diffStates`, which no SELECT code or start reaches
(`Tile.Construction.Select.PrefixLocal.prefixLocalCheck_transfer`). -/
set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF2e
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF2e.data
    Tile.Construction.Select.Select.BF2e.selCodeS Tile.Construction.Select.Select.BF2e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF2e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF2e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF2e
    (start := Tile.Construction.Select.Select.BF2e.selStart)
        Tile.Construction.Select.Select.BF2e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

/-- The exact accepted six-field contract at the installed BF2e table. -/
theorem fact : PrefixEffectFact Tile.Construction.Select.Select.BF2e.data
    Tile.Construction.Select.Select.BF2e.selCodeS Tile.Construction.Select.Select.BF2e.selStart :=
  prefixLocal_sound _ _ _ Tile.Construction.Select.TraceTable.treeOK_BF2e check

#print axioms check
#print axioms fact
#check @check
#check @fact

end Tile.Construction.Select.PrefixEffectBF2e
