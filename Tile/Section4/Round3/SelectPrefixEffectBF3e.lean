/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.SelectPrefixLocal
public import Tile.Section4.Round3.SelectPrefixNames
public import Tile.Section4.Round3.PassDriverBF3eSelect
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


/-! The complete installed BF3e prefix-effect contract. One local transition
check covers the actual table; the source-equivalent getter changes only
how the existing named-event function is reduced by the kernel. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.SelectPrefixEffectBF3e
open Tile.Section4.Round3.SelectPrefixEffect
open Tile.Section4.Round3.SelectPrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck PassDriverSelect.BF3e.data
    PassDriverSelect.BF3e.selCodeS PassDriverSelect.BF3e.selStart = true := by
  have he : namedTakeB = SelectPrefixNames.fastNamedTakeB := by
    funext s b bp t
    exact (SelectPrefixNames.fastNamedTakeB_eq s b bp t).symm
  unfold prefixLocalCheck
  rw [he]
  decide +kernel

/-- The exact accepted six-field contract at the installed BF3e table. -/
theorem fact : PrefixEffectFact PassDriverSelect.BF3e.data
    PassDriverSelect.BF3e.selCodeS PassDriverSelect.BF3e.selStart :=
  prefixLocal_sound _ _ _ Tile.Section4.U4.SelectTraceTable.treeOK_BF3e check

#print axioms check
#print axioms fact
#check @check
#check @fact

end Tile.Section4.Round3.SelectPrefixEffectBF3e
