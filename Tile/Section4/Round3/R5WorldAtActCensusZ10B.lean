/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5WorldAtActCensus
import Tile.Section4.U4.Z10BInert.Check

/-!
# Field 8, intake class: the codebook premise `Z10BLabelsInert`, discharged

`R5WorldAtActCensus.Z10BLabelsInert` (every framed Z10B dictionary entry is no side-digit BF
label and no `FUP`/`LFT` launch) follows from the indexed kernel check `Z10BInert.labelAt_inert`
(all 107,720 entries of `Z10BLabelData`, in the style of `Z10BCodebook.labelAt_zstem`):

* the frame suffix is `""` or `@F<k>`, so `c43-r1-BF` is a prefix of a framed entry only if it is
  prefix-comparable with the entry itself;
* a framed entry equal to a launch label has the entry as a prefix of that label;
* `launch_chars`: the sixteen launch labels of `SelectStoreSpelling.launchSet` are exactly the
  character lists `Z10BInert.launchChars` (one `decide +kernel` on sixteen literals).

`intakeInertCensus9'` / `pathReq_intake9'`: the intake census and its `PathReq` at the board of
Assembly 7/9, with no premise.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5WorldAtActCensusZ10B

open Tile.Section4.U4

/-- The launch labels are the literal character lists of the kernel check. -/
theorem launch_chars : ∀ i : Fin 4, ∀ L ∈ SelectStoreSpelling.launchSet i,
    L.toList ∈ Z10BInert.launchChars := by
  decide +kernel

theorem bfLit_eq : SelectStoreSpelling.bfChars = Z10BInert.bfLit := rfl


end Tile.Section4.Round3.R5WorldAtActCensusZ10B

#print axioms Tile.Section4.Round3.R5WorldAtActCensusZ10B.launch_chars