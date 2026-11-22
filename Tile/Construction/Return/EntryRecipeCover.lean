/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingEntryCover
import Tile.Construction.Prefix.EntryRecipeCover
import Tile.Construction.Chain.EntryCover
import Tile.Construction.Probe.EntryCover
import Tile.Construction.Reset.EntryCover
import Tile.Construction.Return.RetEntryCover
import Tile.Construction.Return.CdEntryCover
import Tile.Construction.Select.EntryRecipeCover
import Tile.Construction.Select.PhaseZeroEntryRecipeCover
import Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover
import Tile.Construction.Passes.Fup.FanEntryRecipeCover

/-!
# EntryRecipeCover

At every actual stage entry, every need of the stage has an actual recipe whose writer and
auxiliaries are earlier registered sources.  The combiner splits on the registered source:

* receiver: Q6, CHAIN, PROBE, RESET, RET and CD covers (apex and claim have no stage);
* SELECT station / return: `select_family_cover`;
* dispatch: CBP phase zero (`phaseZero_family_cover`, from the selected root binding), CBP phase
  `≠ 0`, FUP and FAN family covers;
* outgoing: `Tile.Construction.Passes.Out.OutgoingEntryCover.outgoing_entry_cover`.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.EntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep

/-- **EntryRecipeCover**, unconditionally. -/
theorem entryRecipeCover (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Passes.Cbp.MaterialStep.EntryRecipeCover code
        hcode hseed := by
  intro source history raw n T c hc reg hedge hselected entry target hstage i
  have hst := hstage
  cases hs : reg.source with
  | receiver ctx role =>
    rw [hs] at hstage
    have e := entry
    rw [hs] at e
    cases role with
    | q6 column index =>
      have h : (Stage.receiver ctx .q6 : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Prefix.EntryRecipeCover.q6_family_cover T c hc reg hedge entry ctx hst
          i
    | chain index =>
      have h : (Stage.receiver ctx .chain : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Chain.EntryCover.chain_entry_cover T c hc reg hedge ctx index hs e i
    | probe row index =>
      have h : (Stage.receiver ctx (.probe row) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Probe.EntryCover.probe_entry_cover T c hc reg hedge ctx row index hs i
    | reset row index =>
      have h : (Stage.receiver ctx (.reset row) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Reset.EntryCover.reset_entry_cover T c hc reg hedge ctx row index hs i
    | ret index =>
      have h : (Stage.receiver ctx .ret : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Return.RetEntryCover.ret_entry_cover T c hc reg hedge ctx index hs i
    | cd index =>
      have h : (Stage.receiver ctx .cd : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Return.CdEntryCover.cd_entry_cover T c hc reg hedge ctx index hs i
    | apex index => simp [stage] at hstage
    | claim => simp [stage] at hstage
  | selectStation role choice =>
    rw [hs] at hstage
    have h : (Stage.select ⟨role.word, role.side, role.odd, role.frame, role.frame_eq⟩ :
      Stage code) = target := Option.some.inj hstage
    subst h
    exact Tile.Construction.Select.EntryRecipeCover.select_family_cover T c hc reg hedge entry _ hst
        i
  | selectReturn role choice =>
    rw [hs] at hstage
    have h : (Stage.select ⟨role.word, role.side, role.odd, role.frame, role.frame_eq⟩ :
      Stage code) = target := Option.some.inj hstage
    subst h
    exact Tile.Construction.Select.EntryRecipeCover.select_family_cover T c hc reg hedge entry _ hst
        i
  | dispatch role =>
    rw [hs, stage_dispatch] at hstage
    cases hsrc : role.source with
    | cbpStation root phase column trace =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg
          hselected root
          phase zero hst i
      · exact Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c
          hc reg hedge entry
          root phase zero hst i
    | cbpExtra root phase exit key =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg
          hselected root
          phase zero hst i
      · exact Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c
          hc reg hedge entry
          root phase zero hst i
    | cbpReturn root phase exit key =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact Tile.Construction.Select.PhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg
          hselected root
          phase zero hst i
      · exact Tile.Construction.Passes.Cbp.NonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c
          hc reg hedge entry
          root phase zero hst i
    | fupStation root pass column =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fupPrefix root pass =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fupSegment root pass segment =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fupHead root pass =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fup_family_cover T c hc reg hedge entry
          root pass hst i
    | fanStation root column =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
    | fanReset root live =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
    | fanHead root live =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
    | fanGate root live bay =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact Tile.Construction.Passes.Fup.FanEntryRecipeCover.fan_family_cover T c hc reg hedge entry
          root hst i
  | outgoing after =>
    rw [hs] at hstage
    have h : (Stage.outgoing after.source.context after.frame : Stage code) = target :=
      Option.some.inj hstage
    subst h
    exact Tile.Construction.Passes.Out.OutgoingEntryCover.outgoing_entry_cover T c hc reg hedge
        after hs entry i

#print axioms entryRecipeCover

end Tile.Construction.Return.EntryRecipeCover
