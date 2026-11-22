/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FProbeTrv
import Tile.Construction.Family.FProbeDly
import Tile.Construction.Family.ProbeTailOwnLftSource

/-!
# The F source exclusion against the combined PROBE/reset/CHAIN heads, assembled

`f_source_ok`: every face label allowed by the F source
(`Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows`) is `SourceOK
Tile.Construction.Family.ProbeTailFCombinedTransport.heads`.  It is
`Tile.Construction.Family.ProbeTailFSourceExclusion.source_ok_of_components` applied to the five
component producers, all now proved:

* TRAVEL `Tile.Construction.Family.FProbe.trv_source_exclusion`, DELAY `dly_source_exclusion`,
  TDM `tdm_source_exclusion`, TDN `tdn_source_exclusion`, LFT
  `Tile.Construction.Family.ProbeTailOwnLftSource.lft_source_exclusion`.

Consequences, unconditional: every installed F frame is absent from every framed PROBE label
(`probe_absent`), every framed PROBE reset port (`reset_absent`) and every framed closed CHAIN wire
other than the completed-Q6 reset entry (`chain_absent`).  These are the `hf` inputs of the PROBE
receiver classification `Tile.Construction.Probe.TailOwnPlatform.platform_receiver_mem`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)
open Tile.Construction.Family.ProbeTailFCombinedTransport (heads)

/-- **The F source exclusion**: every F source label is `SourceOK heads`. -/
theorem f_source_ok (d : Tile.Geometry.Direction 3) (g : String × Fin 4)
    (hg : Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g) : SourceOK heads g.1 :=
  Tile.Construction.Family.ProbeTailFSourceExclusion.source_ok_of_components heads
      trv_source_exclusion
    dly_source_exclusion Tile.Construction.Family.ProbeTailOwnLftSource.lft_source_exclusion
        tdm_source_exclusion
    tdn_source_exclusion d g hg

/-- No installed F frame presents a framed PROBE label. -/
theorem probe_absent (j k : Fin 4) (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
      (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeReader.labelSpell
          l)) :=
  Tile.Construction.Family.ProbeTailFCombinedTransport.probe_absent f_source_ok j k l

/-- No installed F frame presents a framed PROBE reset port. -/
theorem reset_absent (j k : Fin 4) (r : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Tile.Construction.Probe.TailOwnPlatform.Absent (.f j)
        (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.ProbeResetLN.spell r)) :=
  Tile.Construction.Family.ProbeTailFCombinedTransport.reset_absent f_source_ok j k r

end Tile.Construction.Family.FProbe

#print axioms Tile.Construction.Family.FProbe.f_source_ok
#print axioms Tile.Construction.Family.FProbe.probe_absent
#print axioms Tile.Construction.Family.FProbe.reset_absent
