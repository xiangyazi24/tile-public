/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOddCbpRegistration
import Tile.Section4.Round3.R5StarDispatchReturnRegistration
import Tile.Section4.Round3.R5StarFupStationRegistration
import Tile.Section4.Round3.R5StarFupRegistration
import Tile.Section4.Round3.R5StarFanStationRegistration
import Tile.Section4.Round3.R5StarFanRegistration
import Tile.Section4.Round3.R5StarFanHeadRegistration
import Tile.Section4.Round3.R5StarFanGateRegistration
import Tile.Section4.Round3.R5StarBirthStep
import Tile.Section4.Round3.R5StarSeamLifts

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarDispatchAdmission

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every original DISPATCH source constructor is admitted from the existing checked
source-class leaves, preserving the actual occurrence, its dependent index/frame/word and
the selected-root binding. -/
theorem raw_dispatch_admitted
    (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (rawparent : (raw.parent c).atom.ref = .birth (history.rank a))
    (d : R5StarOutgoingSource.Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch d) :
    R5StarSeamLifts.Admitted raw c (prevOf T c hc) := by
  cases hsrc : d.source with
  | cbpStation root phase column trace =>
      exact R5StarOddCbpRegistration.raw_cbp_station_admitted
        raw T c hc a ha rawparent d registered root phase column trace hsrc
  | cbpExtra root phase exit key =>
      exact R5StarDispatchReturnRegistration.raw_dispatch_cbp_admitted
        raw T c hc a ha rawparent d registered root phase exit key (Or.inl hsrc)
  | cbpReturn root phase exit key =>
      exact R5StarDispatchReturnRegistration.raw_dispatch_cbp_admitted
        raw T c hc a ha rawparent d registered root phase exit key (Or.inr hsrc)
  | fupStation root pass column =>
      exact R5StarFupStationRegistration.raw_fup_station_admitted
        raw T c hc a ha rawparent d registered root pass column hsrc
  | fupPrefix root pass =>
      exact R5StarFupRegistration.raw_fup_return_total_admitted
        raw T c hc a ha rawparent d registered root pass (Or.inl hsrc)
  | fupSegment root pass segment =>
      exact R5StarFupRegistration.raw_fup_return_total_admitted
        raw T c hc a ha rawparent d registered root pass
        (Or.inr (Or.inl ⟨segment, hsrc⟩))
  | fupHead root pass =>
      exact R5StarFupRegistration.raw_fup_return_total_admitted
        raw T c hc a ha rawparent d registered root pass (Or.inr (Or.inr hsrc))
  | fanStation root column =>
      exact R5StarFanStationRegistration.raw_fan_station_admitted
        raw T c hc a ha rawparent d registered root column hsrc
  | fanReset root live =>
      exact R5StarFanRegistration.raw_fan_reset_admitted
        raw T c hc a ha rawparent d registered root live hsrc
  | fanHead root live =>
      exact R5StarFanHeadRegistration.raw_fan_head_admitted
        raw T c hc a ha rawparent d registered root live hsrc
  | fanGate root live bay =>
      exact R5StarFanGateRegistration.raw_fan_gate_admitted
        raw T c hc a ha rawparent d registered root live bay hsrc

#check @raw_dispatch_admitted
#print axioms raw_dispatch_admitted

end Tile.Section4.Round3.R5StarDispatchAdmission
