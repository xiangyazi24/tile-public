/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFProbeTrv
import Tile.Section4.Round3.R5StarFProbeDly
import Tile.Section4.Round3.P5TOwnLftSource

/-!
# The F source exclusion against the combined PROBE/reset/CHAIN heads, assembled

`f_source_ok`: every face label allowed by the F source (`R5LabelOwnershipR1F.sourceAllows`) is
`SourceOK P5TFCombinedTransport.heads`.  It is `P5TFSourceExclusion.source_ok_of_components`
applied to the five component producers, all now proved:

* TRAVEL `R5StarFProbe.trv_source_exclusion`, DELAY `dly_source_exclusion`,
  TDM `tdm_source_exclusion`, TDN `tdn_source_exclusion`, LFT `P5TOwnLftSource.lft_source_exclusion`.

Consequences, unconditional: every installed F frame is absent from every framed PROBE label
(`probe_absent`), every framed PROBE reset port (`reset_absent`) and every framed closed CHAIN wire
other than the completed-Q6 reset entry (`chain_absent`).  These are the `hf` inputs of the PROBE
receiver classification `P5TOwnPlatform.platform_receiver_mem`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFProbe

open Tile.Section4.U4
open P5TFSourceExclusion (SourceOK)
open P5TFCombinedTransport (heads)

/-- **The F source exclusion**: every F source label is `SourceOK heads`. -/
theorem f_source_ok (d : Tile.Geometry.Direction 3) (g : String × Fin 4)
    (hg : R5LabelOwnershipR1F.sourceAllows d g) : SourceOK heads g.1 :=
  P5TFSourceExclusion.source_ok_of_components heads trv_source_exclusion
    dly_source_exclusion P5TOwnLftSource.lft_source_exclusion tdm_source_exclusion
    tdn_source_exclusion d g hg

/-- No installed F frame presents a framed PROBE label. -/
theorem probe_absent (j k : Fin 4) (l : Q6StructuralProbeReader.Label) :
    P5TOwnPlatform.Absent (.f j)
      (FrozenFrames.label k (Q6StructuralProbeReader.labelSpell l)) :=
  P5TFCombinedTransport.probe_absent f_source_ok j k l

/-- No installed F frame presents a framed PROBE reset port. -/
theorem reset_absent (j k : Fin 4) (r : Q6StructuralProbeResetLN.Port) :
    P5TOwnPlatform.Absent (.f j) (FrozenFrames.label k (Q6StructuralProbeResetLN.spell r)) :=
  P5TFCombinedTransport.reset_absent f_source_ok j k r

/-- No installed F frame presents a framed closed CHAIN wire other than the reset entry. -/
theorem chain_absent (j k : Fin 4) (w : P5TRouteChainWire.W) (hr : w ≠ .resetEntry) :
    P5TOwnPlatform.Absent (.f j) (FrozenFrames.label k (P5TRouteChainWire.spellW w)) :=
  P5TFCombinedTransport.chain_absent f_source_ok j k w hr

end Tile.Section4.Round3.R5StarFProbe

#print axioms Tile.Section4.Round3.R5StarFProbe.f_source_ok
#print axioms Tile.Section4.Round3.R5StarFProbe.probe_absent
#print axioms Tile.Section4.Round3.R5StarFProbe.reset_absent
#print axioms Tile.Section4.Round3.R5StarFProbe.chain_absent
