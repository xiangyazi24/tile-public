/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOutgoingEntryCover
import Tile.Section4.Round3.R5StarQ6EntryRecipeCover
import Tile.Section4.Round3.R5StarChainEntryCover
import Tile.Section4.Round3.R5StarProbeEntryCover
import Tile.Section4.Round3.R5StarResetEntryCover
import Tile.Section4.Round3.R5StarRetEntryCover
import Tile.Section4.Round3.R5StarCdEntryCover
import Tile.Section4.Round3.R5StarSelectEntryRecipeCover
import Tile.Section4.Round3.R5StarPhaseZeroEntryRecipeCover
import Tile.Section4.Round3.R5StarNonzeroCbpEntryRecipeCover
import Tile.Section4.Round3.R5StarFupFanEntryRecipeCover

/-!
# EntryRecipeCover

At every actual stage entry, every need of the stage has an actual recipe whose writer and
auxiliaries are earlier registered sources.  The combiner splits on the registered source:

* receiver: Q6, CHAIN, PROBE, RESET, RET and CD covers (apex and claim have no stage);
* SELECT station / return: `select_family_cover`;
* dispatch: CBP phase zero (`phaseZero_family_cover`, from the selected root binding), CBP phase
  `≠ 0`, FUP and FAN family covers;
* outgoing: `R5StarOutgoingEntryCover.outgoing_entry_cover`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarEntryRecipeCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

/-- **EntryRecipeCover**, unconditionally. -/
theorem entryRecipeCover (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : R5StarMaterialStep.EntryRecipeCover code hcode hseed := by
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
      exact R5StarQ6EntryRecipeCover.q6_family_cover T c hc reg hedge entry ctx hst i
    | chain index =>
      have h : (Stage.receiver ctx .chain : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarChainEntryCover.chain_entry_cover T c hc reg hedge ctx index hs e i
    | probe row index =>
      have h : (Stage.receiver ctx (.probe row) : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarProbeEntryCover.probe_entry_cover T c hc reg hedge ctx row index hs i
    | reset row index =>
      have h : (Stage.receiver ctx (.reset row) : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarResetEntryCover.reset_entry_cover T c hc reg hedge ctx row index hs i
    | ret index =>
      have h : (Stage.receiver ctx .ret : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarRetEntryCover.ret_entry_cover T c hc reg hedge ctx index hs i
    | cd index =>
      have h : (Stage.receiver ctx .cd : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarCdEntryCover.cd_entry_cover T c hc reg hedge ctx index hs i
    | apex index => simp [stage] at hstage
    | claim => simp [stage] at hstage
  | selectStation role choice =>
    rw [hs] at hstage
    have h : (Stage.select ⟨role.word, role.side, role.odd, role.frame, role.frame_eq⟩ :
      Stage code) = target := Option.some.inj hstage
    subst h
    exact R5StarSelectEntryRecipeCover.select_family_cover T c hc reg hedge entry _ hst i
  | selectReturn role choice =>
    rw [hs] at hstage
    have h : (Stage.select ⟨role.word, role.side, role.odd, role.frame, role.frame_eq⟩ :
      Stage code) = target := Option.some.inj hstage
    subst h
    exact R5StarSelectEntryRecipeCover.select_family_cover T c hc reg hedge entry _ hst i
  | dispatch role =>
    rw [hs, stage_dispatch] at hstage
    cases hsrc : role.source with
    | cbpStation root phase column trace =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact R5StarPhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg hselected root
          phase zero hst i
      · exact R5StarNonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c hc reg hedge entry
          root phase zero hst i
    | cbpExtra root phase exit key =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact R5StarPhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg hselected root
          phase zero hst i
      · exact R5StarNonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c hc reg hedge entry
          root phase zero hst i
    | cbpReturn root phase exit key =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.cbp phase) : Stage code) = target := Option.some.inj hstage
      subst h
      by_cases zero : phase.val = 0
      · exact R5StarPhaseZeroEntryRecipeCover.phaseZero_family_cover T c hc reg hselected root
          phase zero hst i
      · exact R5StarNonzeroCbpEntryRecipeCover.nonzero_cbp_family_cover T c hc reg hedge entry
          root phase zero hst i
    | fupStation root pass column =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fup_family_cover T c hc reg hedge entry root pass hst i
    | fupPrefix root pass =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fup_family_cover T c hc reg hedge entry root pass hst i
    | fupSegment root pass segment =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fup_family_cover T c hc reg hedge entry root pass hst i
    | fupHead root pass =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root (.fup pass) : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fup_family_cover T c hc reg hedge entry root pass hst i
    | fanStation root column =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fan_family_cover T c hc reg hedge entry root hst i
    | fanReset root live =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fan_family_cover T c hc reg hedge entry root hst i
    | fanHead root live =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fan_family_cover T c hc reg hedge entry root hst i
    | fanGate root live bay =>
      rw [hsrc] at hstage
      have h : (Stage.dispatch root .fan : Stage code) = target := Option.some.inj hstage
      subst h
      exact R5StarFupFanEntryRecipeCover.fan_family_cover T c hc reg hedge entry root hst i
  | outgoing after =>
    rw [hs] at hstage
    have h : (Stage.outgoing after.source.context after.frame : Stage code) = target :=
      Option.some.inj hstage
    subst h
    exact R5StarOutgoingEntryCover.outgoing_entry_cover T c hc reg hedge after hs entry i

#print axioms entryRecipeCover

end Tile.Section4.Round3.R5StarEntryRecipeCover
