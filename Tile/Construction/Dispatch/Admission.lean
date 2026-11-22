/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Odd.CbpRegistration
import Tile.Construction.Dispatch.ReturnRegistration
import Tile.Construction.Passes.Fup.StationRegistration
import Tile.Construction.Passes.Fup.Registration
import Tile.Construction.Passes.Fan.StationRegistration
import Tile.Construction.Passes.Fan.Registration
import Tile.Construction.Passes.Fan.HeadRegistration
import Tile.Construction.Passes.Fan.GateRegistration
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Select.SeamLifts

set_option autoImplicit false

namespace Tile.Construction.Dispatch.Admission

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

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
    (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch d) :
    Tile.Construction.Select.SeamLifts.Admitted raw c (prevOf T c hc) := by
  cases hsrc : d.source with
  | cbpStation root phase column trace =>
      exact Tile.Construction.Odd.CbpRegistration.raw_cbp_station_admitted
        raw T c hc a ha rawparent d registered root phase column trace hsrc
  | cbpExtra root phase exit key =>
      exact Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_cbp_admitted
        raw T c hc a ha rawparent d registered root phase exit key (Or.inl hsrc)
  | cbpReturn root phase exit key =>
      exact Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_cbp_admitted
        raw T c hc a ha rawparent d registered root phase exit key (Or.inr hsrc)
  | fupStation root pass column =>
      exact Tile.Construction.Passes.Fup.StationRegistration.raw_fup_station_admitted
        raw T c hc a ha rawparent d registered root pass column hsrc
  | fupPrefix root pass =>
      exact Tile.Construction.Passes.Fup.Registration.raw_fup_return_total_admitted
        raw T c hc a ha rawparent d registered root pass (Or.inl hsrc)
  | fupSegment root pass segment =>
      exact Tile.Construction.Passes.Fup.Registration.raw_fup_return_total_admitted
        raw T c hc a ha rawparent d registered root pass
        (Or.inr (Or.inl ⟨segment, hsrc⟩))
  | fupHead root pass =>
      exact Tile.Construction.Passes.Fup.Registration.raw_fup_return_total_admitted
        raw T c hc a ha rawparent d registered root pass (Or.inr (Or.inr hsrc))
  | fanStation root column =>
      exact Tile.Construction.Passes.Fan.StationRegistration.raw_fan_station_admitted
        raw T c hc a ha rawparent d registered root column hsrc
  | fanReset root live =>
      exact Tile.Construction.Passes.Fan.Registration.raw_fan_reset_admitted
        raw T c hc a ha rawparent d registered root live hsrc
  | fanHead root live =>
      exact Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_admitted
        raw T c hc a ha rawparent d registered root live hsrc
  | fanGate root live bay =>
      exact Tile.Construction.Passes.Fan.GateRegistration.raw_fan_gate_admitted
        raw T c hc a ha rawparent d registered root live bay hsrc

#check @raw_dispatch_admitted
#print axioms raw_dispatch_admitted

end Tile.Construction.Dispatch.Admission
