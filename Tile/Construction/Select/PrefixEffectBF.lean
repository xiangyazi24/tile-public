/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.PrefixLocal
public import Tile.Construction.Select.PrefixNames
public import Tile.Construction.Select.PrefixEffect
public import Tile.Construction.Select.PhysicalCarriedWord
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


/-! The complete installed BF prefix-effect contract. One local transition
check covers the actual table; the source-equivalent getter changes only
how the existing named-event function is reduced by the kernel. -/
set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF.data
    Tile.Construction.Select.Select.BF.selCodeS Tile.Construction.Select.Select.BF.selStart =
        true := by
  have he : namedTakeB = Tile.Construction.Select.PrefixNames.fastNamedTakeB := by
    funext s b bp t
    exact (Tile.Construction.Select.PrefixNames.fastNamedTakeB_eq s b bp t).symm
  unfold prefixLocalCheck
  rw [he]
  decide +kernel

/-- The exact accepted six-field contract at the installed BF table. -/
theorem fact : PrefixEffectFact Tile.Construction.Select.Select.BF.data
    Tile.Construction.Select.Select.BF.selCodeS Tile.Construction.Select.Select.BF.selStart :=
  prefixLocal_sound _ _ _ Tile.Construction.Select.TraceTable.treeOK_BF check

#print axioms check
#print axioms fact
#check @check
#check @fact

end Tile.Construction.Select.PrefixEffectBF
