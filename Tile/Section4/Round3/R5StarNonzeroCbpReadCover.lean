/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual nonzero CBP read SourceCover from an earlier draft: checkpoint09 coordinate repair,
source pin6a53cdd60e. The canonical module reuses eight accepted cp06 facts.
Verified by the designated CHECK: EXIT0, errors0, sorry0,10.25s;
all twenty-one printed axiom lists contain only standard axioms.
Every retained declaration preserves the original source proof body after
approved qualifiers. Actual EdgeData, completed-column genealogy and prior
writer descent retain the literal source trace, full tile and chronology.
This covers prior-phase read needs; partial-output agreement remains separate.
-/
import Tile.Section4.Round3.R5StarNonzeroCbpReturnCover
import Tile.Section4.Round3.R5StarAdm0
import Tile.Section4.Round3.R5StarPredCell
import Tile.Section4.U4.FamilySelect
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarBlockedOccupied
import Tile.Section4.Round3.R5StarBirthStep

open Tile.Section4.Round3.R5StarNonzeroCbpReturnGeometry
  (cbp_output_length cbpPhase_length cbpPhase_place cbpPhase_column_place)
open Tile.Section4.Round3.R5StarNonzeroCbpReturnCover (nonzero_cbp_completed_predecessor)



set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarNonzeroCbpReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarOutgoingSource

noncomputable section

/-- One coordinate projection in the existing even source shape. -/
theorem even_store_get (side : Fin 4) (read written : Bool) :
    (((FamilySelect.evenData side).slots read written)[34 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- One coordinate projection in the installed odd source shape, after the
actual CBPElbow.elbowSlots transformation. The desired site is retained after
the earlier elbow triple; its ordinal is two later than the even site's. -/
theorem odd_store_get (side : Fin 4) (read written : Bool) :
    (((FamilySelect.oddData side).elbow.slots read written)[36 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- Both branches use cbpData itself, rather than a prospective replacement
shape. No parity rewriting occurs beneath a dependent CbpColumn. -/
theorem cbp_store_get (side : Fin 4) (odd read written : Bool) :
    (((cbpData side odd).slots read written)[(if odd then 36 else 34) -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  cases odd with
  | false => exact even_store_get side read written
  | true => exact odd_store_get side read written

/-- Membership of the single actual store slot, with its original tile kind
and mode retained in the existential witness. -/
theorem cbp_store_mem (side : Fin 4) (odd read written : Bool) :
    ∃ slot ∈ (cbpData side odd).slots read written,
      slot.1 = pos 2 (if written then 17 else 19) 0 := by
  have h := cbp_store_get side odd read written
  cases hslot : ((cbpData side odd).slots read written)[(if odd then 36 else 34) -
      (if read then 4 else 0) - (if written then 2 else 0)]? with
  | none =>
    rw [hslot] at h
    cases h
  | some slot =>
    refine ⟨slot, List.mem_of_getElem? hslot, ?_⟩
    rw [hslot] at h
    exact Option.some.inj h

/-- Place that actual slot at the source's suffix-indexed station origin. -/
theorem cbp_store_site_mem (frame : NativeFrame) (side : Fin 4)
    (odd read written : Bool) (length column : Nat) :
    frame.place (Position.translate (cbpStationOrigin side odd length column)
        (pos 2 (if written then 17 else 19) 0)) ∈
      ((cbpData side odd).slots read written).map
        (fun slot => frame.place
          (Position.translate (cbpStationOrigin side odd length column) slot.1)) := by
  obtain ⟨slot, member, site⟩ := cbp_store_mem side odd read written
  exact List.mem_map.mpr ⟨slot, member, congrArg
    (fun q => frame.place (Position.translate (cbpStationOrigin side odd length column) q))
      site⟩

/-- The previous dispatch station's existing complete moves list contains
the framed store coordinate, for either actual phase parity. -/
theorem cbpStation_store_site_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column) :
    (root.phaseFrame phase.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity phase.val)
          (root.phaseWord phase.val).bits.length column.val)
        (pos 2 (if trace.row.bp then 17 else 19) 0)) ∈
      (Dispatch.SourcePiece.cbpStation root phase column trace).moves.map
        (fun m => (root.phaseFrame phase.val).place m.1) := by
  simpa only [Dispatch.SourcePiece.moves, List.map_map, Function.comp_def] using
    cbp_store_site_mem (root.phaseFrame phase.val) root.side
      (root.phaseParity phase.val) trace.row.b trace.row.bp
      (root.phaseWord phase.val).bits.length column.val





private theorem shift_read (written : Bool) :
    Position.translate (pos 0 17 0) (DelayStructuralPassDriver.readGuard written) =
      pos 2 (if written then 17 else 19) 0 := by
  cases written <;> funext axis <;>
    fin_cases axis <;> simp [Position.translate, pos, DelayStructuralPassDriver.readGuard]

/-- The inherited CBP output prefix has exactly the current column length. -/
theorem cbpColumn_prefix_length {side : Fin 4} {odd : Bool} {start : Nat}
    {word : List Bool} {column : Fin word.length}
    (trace : CbpColumn side odd start word column) :
    trace.writtenPrefix.length = column.val := by
  rw [trace.path.length, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt column.isLt)]

/-- A completed source column's existing output-prefix relation identifies
the bit in the final output. Chronology must establish the prefix relation. -/
theorem cbpColumn_written_of_prefix {side : Fin 4} {odd : Bool} {start : Nat}
    {word : List Bool} {column : Fin word.length}
    (trace : CbpColumn side odd start word column) (output : List Bool)
    (writtenPrefixProof : trace.writtenPrefix ++ [trace.row.bp] <+: output) :
    output[column.val]? = some trace.row.bp := by
  have plen := cbpColumn_prefix_length trace
  obtain ⟨tail, ht⟩ := writtenPrefixProof
  rw [← ht, List.getElem?_append_left (by simp [plen]),
    List.getElem?_append_right (le_of_eq plen), plen, Nat.sub_self]
  rfl

/-- The seam output gives the current phase's read bit at the completed
previous-phase column. There is no extra output-bit premise. -/
theorem cbpPhase_read_bit (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (output : exit.output = (root.phaseWord current.val).bits)
    (column : Fin (root.phaseWord previous.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity previous.val) (root.phaseStart previous.val)
      (root.phaseWord previous.val).bits column)
    (writtenPrefixProof : trace.writtenPrefix ++ [trace.row.bp] <+: exit.output) :
    (root.phaseWord current.val).bits[column.val]? = some trace.row.bp := by
  rw [← output]
  exact cbpColumn_written_of_prefix trace exit.output writtenPrefixProof

/-- The current phase's read guard is exactly the previous station's store
site, retaining the native source origin and arbitrary written bit. -/
theorem cbpPhase_read_position (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits)
    (column : Nat) (written : Bool) :
    (root.phaseFrame previous.val).place (Position.translate
        (cbpStationOrigin root.side (root.phaseParity previous.val)
          (root.phaseWord previous.val).bits.length column)
        (pos 2 (if written then 17 else 19) 0)) =
      (root.phaseFrame current.val).place (Position.translate
        (columnOrigin (root.phaseWord current.val).bits.length column)
        (DelayStructuralPassDriver.readGuard written)) := by
  rw [cbpStationOrigin_eq, cbpPhase_length root previous current exit output,
    cbpPhase_column_place root previous current step, shift_read]

/-- Exact read-site membership in the actual preceding CBP station's moves.
This geometry lemma makes no earlier-occurrence or registration assumption. -/
theorem cbpPhase_read_site_mem (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits)
    (column : Fin (root.phaseWord previous.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity previous.val) (root.phaseStart previous.val)
      (root.phaseWord previous.val).bits column) :
    (root.phaseFrame current.val).place (Position.translate
        (columnOrigin (root.phaseWord current.val).bits.length column.val)
        (DelayStructuralPassDriver.readGuard trace.row.bp)) ∈
      (Dispatch.SourcePiece.cbpStation root previous column trace).moves.map
        (fun m => (root.phaseFrame previous.val).place m.1) := by
  have member := cbpStation_store_site_mem root previous column trace
  rw [cbpPhase_read_position root previous current exit step output column.val trace.row.bp]
    at member
  exact member

/-- Recover an actual source move index for prior-writer descent. -/
theorem cbpPhase_read_move_index (root : Dispatch.Root)
    (previous current : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord previous.val) root.side
      (root.phaseParity previous.val) (root.phaseStart previous.val))
    (step : current.val = previous.val + 1)
    (output : exit.output = (root.phaseWord current.val).bits)
    (column : Fin (root.phaseWord previous.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity previous.val) (root.phaseStart previous.val)
      (root.phaseWord previous.val).bits column) :
    ∃ i : Fin (Dispatch.SourcePiece.cbpStation root previous column trace).moves.length,
      (root.phaseFrame previous.val).place
          ((Dispatch.SourcePiece.cbpStation root previous column trace).moves.get i).1 =
        (root.phaseFrame current.val).place (Position.translate
          (columnOrigin (root.phaseWord current.val).bits.length column.val)
          (DelayStructuralPassDriver.readGuard trace.row.bp)) := by
  obtain ⟨m, hm, site⟩ := List.mem_map.mp
    (cbpPhase_read_site_mem root previous current exit step output column trace)
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  exact ⟨i, (congrArg (fun m => (root.phaseFrame previous.val).place m.1) hi).trans site⟩

end

#check @even_store_get
#check @odd_store_get
#check @cbp_store_get
#check @cbp_store_mem
#check @cbp_store_site_mem
#check @cbpStation_store_site_mem
#check @cbpColumn_prefix_length
#check @cbpColumn_written_of_prefix
#check @cbpPhase_read_bit
#check @cbpPhase_read_position
#check @cbpPhase_read_site_mem
#check @cbpPhase_read_move_index
#print axioms even_store_get
#print axioms odd_store_get
#print axioms cbp_store_get
#print axioms cbp_store_mem
#print axioms cbp_store_site_mem
#print axioms cbpStation_store_site_mem
#print axioms cbpColumn_prefix_length
#print axioms cbpColumn_written_of_prefix
#print axioms cbpPhase_read_bit
#print axioms cbpPhase_read_position
#print axioms cbpPhase_read_site_mem
#print axioms cbpPhase_read_move_index

end Tile.Section4.Round3.R5StarNonzeroCbpReadGeometry



set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarNonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarBlockedOccupied R5StarOutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Pure join inversion uses an independent source index; the caller can
apply the resulting equality to its literal occurrence.source projection. -/
theorem cbp_reset_join_source {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (join : Dispatch.PieceJoin source (.cbpExtra root phase exit key)) :
    source = .cbpStation root phase exit.column exit.trace := by
  cases join
  rfl

theorem cbp_body_join_source {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (join : Dispatch.PieceJoin source (.cbpReturn root phase exit key)) :
    source = .cbpExtra root phase exit key := by
  cases join
  rfl

/-- Positive-column joins have exactly the cbpNext output-prefix equation. -/
theorem cbp_next_join_source {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (positive : 0 < column.val)
    (join : Dispatch.PieceJoin source (.cbpStation root phase column trace)) :
    ∃ (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      source = .cbpStation root phase oldColumn oldTrace ∧
      oldColumn.val + 1 = column.val ∧
      trace.writtenPrefix = oldTrace.writtenPrefix ++ [oldTrace.row.bp] := by
  cases join with
  | cbpNext oldRoot oldPhase oldColumn newColumn oldTrace newTrace step control written =>
    exact ⟨oldColumn, oldTrace, rfl, step.symm, written⟩
  | cbpPhase oldRoot previous current exit key step output c first trace => omega

/-- An extra source is entered from its exact final station or continues
serially. The source's own join carries the completed station index. -/
theorem cbp_extra_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : after.source = .cbpExtra root phase exit key)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .cbpExtra root phase exit key ∨
      (before.source = .cbpStation root phase exit.column exit.trace ∧
        before.index.val + 1 = before.source.moves.length) := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    exact Or.inr ⟨cbp_reset_join_source root phase exit key join, last⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- A return source is entered from the exact extra source or continues
serially. No output trace is reconstructed from an occupancy statement. -/
theorem cbp_return_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : after.source = .cbpReturn root phase exit key)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .cbpReturn root phase exit key ∨
      before.source = .cbpExtra root phase exit key := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    exact Or.inr (cbp_body_join_source root phase exit key join)
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The literal final station of any actual registered CBP extra source.
The full final column trace and completed native list are retained. -/
theorem cbp_extra_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
          (root.phaseParity phase.val) (root.phaseStart phase.val))
        (key : exit.key = root.phaseKey phase.val),
        final.source = .cbpExtra root phase exit key →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (station : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch station ∧
          station.source = .cbpStation root phase exit.column exit.trace ∧
          station.index.val + 1 = station.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase exit key hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases cbp_extra_predecessor root phase exit key hpiece successor with hsame | hstation
        · obtain ⟨a, ha, station, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase exit key hsame
          exact ⟨a, ha, station, lt_trans hlt hp, hreg, hsource, hlast⟩
        · exact ⟨parent, hpN, before, hp, hparent, hstation⟩

/-- Any actual CBP return has its literal completed final station strictly
earlier in the same tower, with exactly the return's exit column and trace. -/
theorem cbp_return_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
          (root.phaseParity phase.val) (root.phaseStart phase.val))
        (key : exit.key = root.phaseKey phase.val),
        final.source = .cbpReturn root phase exit key →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (station : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch station ∧
          station.source = .cbpStation root phase exit.column exit.trace ∧
          station.index.val + 1 = station.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase exit key hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases cbp_return_predecessor root phase exit key hpiece successor with hsame | hextra
        · obtain ⟨a, ha, station, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase exit key hsame
          exact ⟨a, ha, station, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨a, ha, station, hlt, hreg, hsource, hlast⟩ :=
            cbp_extra_last_station T (history.rank parent) parent hpN rfl before hparent
              root phase exit key hextra
          exact ⟨a, ha, station, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- A predecessor of a positive CBP column stays in its current column
with the same written prefix, or is the completed preceding column whose
written bit was appended by the actual cbpNext seam. -/
theorem cbp_station_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (positive : 0 < column.val)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      before.source = .cbpStation root phase oldColumn oldTrace ∧
      ((oldColumn.val = column.val ∧ oldTrace.writtenPrefix = trace.writtenPrefix) ∨
        (oldColumn.val + 1 = column.val ∧
          before.index.val + 1 = before.source.moves.length ∧
          trace.writtenPrefix = oldTrace.writtenPrefix ++ [oldTrace.row.bp])) := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact ⟨column, trace, source.trans piece, Or.inl ⟨rfl, rfl⟩⟩
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next oldRoot oldPhase oldColumn oldTrace newRoot newPhase newColumn newTrace
        parentSource childSource =>
      have childEq := piece.symm.trans childSource
      cases childEq
      obtain ⟨hroot, hphase, hcolumn, hstate, hwritten, hchoice, htaken⟩ := refinement
      subst oldRoot
      have phaseEq : oldPhase = phase := Fin.ext hphase
      subst oldPhase
      have columnEq : oldColumn = column := Fin.ext hcolumn
      subst oldColumn
      exact ⟨column, oldTrace, parentSource, Or.inl ⟨rfl, hwritten⟩⟩
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨oldColumn, oldTrace, hsource, hstep, hwritten⟩ :=
      cbp_next_join_source root phase column trace positive join
    exact ⟨oldColumn, oldTrace, hsource, Or.inr ⟨hstep, last, hwritten⟩⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- Every earlier column has a literal completed dispatch-station writer
whose output is a prefix of the current column's written prefix. Pending
row refinements use only their retained writtenPrefix field. -/
theorem cbp_column_ancestor {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (column : Fin (root.phaseWord phase.val).bits.length)
        (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
          (root.phaseWord phase.val).bits column),
        final.source = .cbpStation root phase column trace →
        ∀ wanted : Nat, wanted < column.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (station : Dispatch.Occurrence)
          (oldColumn : Fin (root.phaseWord phase.val).bits.length)
          (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
            (root.phaseWord phase.val).bits oldColumn),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch station ∧
          station.source = .cbpStation root phase oldColumn oldTrace ∧
          oldColumn.val = wanted ∧
          station.index.val + 1 = station.source.moves.length ∧
          oldTrace.writtenPrefix ++ [oldTrace.row.bp] <+: trace.writtenPrefix := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase column trace hpiece wanted hwanted
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first pending =>
        have sameColumn := congrArg (fun s : Dispatch.SourcePiece => match s with
          | .cbpStation _ _ c _ => c.val
          | _ => 0) (oldPiece.symm.trans hpiece)
        change oldColumn.val = column.val at sameColumn
        omega
      | dispatch before after successor =>
        obtain ⟨oldColumn, oldTrace, hbefore, hold⟩ :=
          cbp_station_predecessor root phase column trace hpiece (by omega) successor
        rcases hold with ⟨hcolumn, hwritten⟩ | ⟨hcolumn, hlast, hwritten⟩
        · obtain ⟨a, ha, station, aColumn, aTrace, hlt, hreg, hsource, hat, halast, hpre⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase oldColumn oldTrace hbefore wanted (by omega)
          refine ⟨a, ha, station, aColumn, aTrace, lt_trans hlt hp,
            hreg, hsource, hat, halast, ?_⟩
          rw [← hwritten]
          exact hpre
        · by_cases atOld : wanted = oldColumn.val
          · refine ⟨parent, hpN, before, oldColumn, oldTrace,
              hp, hparent, hbefore, atOld.symm, hlast, ?_⟩
            rw [hwritten]
          · obtain ⟨a, ha, station, aColumn, aTrace, hlt, hreg, hsource, hat, halast, hpre⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root phase oldColumn oldTrace hbefore wanted (by omega)
            refine ⟨a, ha, station, aColumn, aTrace, lt_trans hlt hp,
              hreg, hsource, hat, halast, ?_⟩
            rw [hwritten]
            exact hpre.trans (List.prefix_append _ _)

/-- Every output column of the actual return has a literal completed
station in the same root/phase, with its written bit in the return output. -/
theorem cbp_completed_column {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (piece : final.source = .cbpReturn root phase exit key)
    (wanted : Nat) (bound : wanted < (root.phaseWord phase.val).bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (station : Dispatch.Occurrence)
      (column : Fin (root.phaseWord phase.val).bits.length)
      (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits column),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch station ∧
      station.source = .cbpStation root phase column trace ∧
      column.val = wanted ∧
      station.index.val + 1 = station.source.moves.length ∧
      trace.writtenPrefix ++ [trace.row.bp] <+: exit.output := by
  obtain ⟨last, hlastN, station, hlastRank, hregistered, hsource, hlast⟩ :=
    cbp_return_last_station T (history.rank terminal) terminal ht rfl final registered
      root phase exit key piece
  by_cases atLast : wanted = exit.column.val
  · refine ⟨last, hlastN, station, exit.column, exit.trace,
      hlastRank, hregistered, hsource, atLast.symm, hlast, ?_⟩
    change exit.output <+: exit.output
    exact ⟨[], by simp⟩
  · have earlier : wanted < exit.column.val := by have := exit.final; omega
    obtain ⟨a, ha, oldStation, column, trace, hlt, hreg, hpiece, hat, hdone, hpre⟩ :=
      cbp_column_ancestor T (history.rank last) last hlastN rfl station hregistered
        root phase exit.column exit.trace hsource wanted earlier
    refine ⟨a, ha, oldStation, column, trace, lt_trans hlt hlastRank,
      hreg, hpiece, hat, hdone, ?_⟩
    change trace.writtenPrefix ++ [trace.row.bp] <+:
      exit.trace.writtenPrefix ++ [exit.trace.row.bp]
    exact hpre.trans (List.prefix_append _ _)

#print axioms cbp_extra_last_station
#print axioms cbp_return_last_station
#print axioms cbp_column_ancestor
#print axioms cbp_completed_column

end
end Tile.Section4.Round3.R5StarNonzeroCbpReadCover



set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarNonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarBlockedOccupied R5StarOutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- A station prior descends only inside the same root and phase. Serial
steps retain the whole source; pending steps retain their own context.
Joins/branches start with empty prior and cannot witness this case. -/
theorem cbp_station_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      before.source = .cbpStation root phase oldColumn oldTrace := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact ⟨column, trace, source.trans piece⟩
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next oldRoot oldPhase oldColumn oldTrace newRoot newPhase newColumn newTrace
        parentSource childSource =>
      have childEq := piece.symm.trans childSource
      cases childEq
      obtain ⟨hroot, hphase, hcolumn, hstate, hwritten, hchoice, htaken⟩ := refinement
      subst oldRoot
      have phaseEq : oldPhase = phase := Fin.ext hphase
      subst oldPhase
      exact ⟨oldColumn, oldTrace, parentSource⟩
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every held station-prefix cell has a literal earlier station writer
in the same dispatch root/phase. The actual physical-prefix condition of a
pending refinement is used by pinned dispatch_prior_step. -/
theorem cbp_station_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
        (column : Fin (root.phaseWord phase.val).bits.length)
        (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
          (root.phaseWord phase.val).bits column),
        final.source = .cbpStation root phase column trace →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence)
            (oldColumn : Fin (root.phaseWord phase.val).bits.length)
            (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
              (root.phaseWord phase.val).bits oldColumn),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .cbpStation root phase oldColumn oldTrace ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root phase column trace hpiece q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first pending =>
        change q ∈ (final.source.moves.take final.index.val).map
          (fun m => final.frame.place m.1) at hq
        rw [first] at hq
        exact (take_zero_map hq).elim
      | dispatch before after successor =>
        obtain ⟨oldColumn, oldTrace, hbefore⟩ :=
          cbp_station_prior_source root phase column trace hpiece q hq successor
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, aColumn, aTrace, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root phase oldColumn oldTrace hbefore q hprior
          exact ⟨a, ha, writer, aColumn, aTrace, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, oldColumn, oldTrace, hp, hparent, hbefore, hsite.symm⟩

/-- Every position on a completed actual station list has a literal
writer no later than that station, in its same root and phase. -/
theorem completed_cbp_station_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits column)
    (piece : final.source = .cbpStation root phase column trace)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence)
      (oldColumn : Fin (root.phaseWord phase.val).bits.length)
      (oldTrace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits oldColumn),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .cbpStation root phase oldColumn oldTrace ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, oldColumn, oldTrace, hlt, hreg, hsource, hsite⟩ :=
      cbp_station_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root phase column trace piece q hprior
    exact ⟨a, ha, writer, oldColumn, oldTrace, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, column, trace, le_rfl, registered, piece, hcurrent.symm⟩

#print axioms cbp_station_prior_writer
#print axioms completed_cbp_station_writer

end
end Tile.Section4.Round3.R5StarNonzeroCbpReadCover


set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarNonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every read of the actual nonzero CBP entry is covered by a literal
earlier station writer from the immediately preceding actual dispatch phase.
Completion, output bit, native slot, geometry and chronology are all derived. -/
theorem nonzero_cbp_read_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (entryColumn : Fin (root.phaseWord current.val).bits.length)
    (entryTrace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits entryColumn)
    (piece : after.source = .cbpStation root current entryColumn entryTrace)
    (nonzero : current.val ≠ 0)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0) :
    ∀ column : Fin (root.phaseWord current.val).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current))
        ⟨.read column.val ((root.phaseWord current.val).bits.get column),
          (root.phaseFrame current.val).place
            (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
              (DelayStructuralPassDriver.readGuard ((root.phaseWord current.val).bits.get column)))⟩) := by
  obtain ⟨terminal, ht, final, previous, exit, key,
      hregistered, hpiece, hlast, hstep, houtput⟩ :=
    nonzero_cbp_completed_predecessor (prevOf T c hc) reg edgeData after registered
      root current entryColumn entryTrace piece nonzero firstColumn firstIndex
  have lengthEq := R5StarNonzeroCbpReturnGeometry.cbpPhase_length root previous current exit houtput
  intro column
  have bound : column.val < (root.phaseWord previous.val).bits.length := by
    rw [← lengthEq]
    exact column.isLt
  obtain ⟨completed, hpN, station, oldColumn, trace, beforeTerminal, stationSource,
      stationPiece, sameColumn, lastSlot, outputPrefix⟩ :=
    cbp_completed_column T terminal (hc ▸ ht) final hregistered
      root previous exit key hpiece column.val bound
  have bitLookup := R5StarNonzeroCbpReadGeometry.cbpPhase_read_bit
    root previous current exit houtput oldColumn trace outputPrefix
  rw [sameColumn, List.getElem?_eq_getElem column.isLt] at bitLookup
  have bit : (root.phaseWord current.val).bits.get column = trace.row.bp :=
    Option.some.inj bitLookup
  let need : Need :=
    ⟨.read column.val ((root.phaseWord current.val).bits.get column),
      (root.phaseFrame current.val).place
        (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
          (DelayStructuralPassDriver.readGuard ((root.phaseWord current.val).bits.get column)))⟩
  have site : (root.phaseFrame current.val).place
      (Position.translate (columnOrigin (root.phaseWord current.val).bits.length oldColumn.val)
        (DelayStructuralPassDriver.readGuard trace.row.bp)) = need.position := by
    change (root.phaseFrame current.val).place
        (Position.translate (columnOrigin (root.phaseWord current.val).bits.length oldColumn.val)
          (DelayStructuralPassDriver.readGuard trace.row.bp)) =
      (root.phaseFrame current.val).place
        (Position.translate (columnOrigin (root.phaseWord current.val).bits.length column.val)
          (DelayStructuralPassDriver.readGuard ((root.phaseWord current.val).bits.get column)))
    rw [sameColumn, bit]
  have atStore := R5StarNonzeroCbpReadGeometry.cbpPhase_read_site_mem
    root previous current exit hstep houtput oldColumn trace
  have listed : need.position ∈ station.source.moves.map
      (fun m => station.frame.place m.1) := by
    change need.position ∈ station.source.moves.map
      (fun m => station.source.frame.place m.1)
    rw [stationPiece]
    exact site ▸ atStore
  obtain ⟨a, haN, writer, writerColumn, writerTrace, noLater,
      writerSource, writerPiece, writerSite⟩ :=
    completed_cbp_station_writer T completed hpN station stationSource
      root previous oldColumn trace stationPiece lastSlot need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt noLater (lt_trans beforeTerminal ht)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact writerSource
  have precedes : DispatchPrecedes root (.cbp current) writer.source := by
    rw [writerPiece]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp current)) need :=
    .dispatchPrevious root (.cbp current) need writer precedes writerSite
  change Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current)) need)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- The read-tagged members of the unchanged source needs list. -/
theorem nonzero_cbp_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (entryColumn : Fin (root.phaseWord current.val).bits.length)
    (entryTrace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits entryColumn)
    (piece : after.source = .cbpStation root current entryColumn entryTrace)
    (nonzero : current.val ≠ 0)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.cbp current)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current)) need) := by
  have covers := nonzero_cbp_read_covers T c hc reg edgeData after registered
    root current entryColumn entryTrace piece nonzero firstColumn firstIndex
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact covers column
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Every exact needs.get index tagged read is covered at the actual
nonzero CBP entry, in the target form required by EntryRecipeCover. -/
theorem nonzero_cbp_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin (root.content.n + 1))
    (entryColumn : Fin (root.phaseWord current.val).bits.length)
    (entryTrace : CbpColumn root.side (root.phaseParity current.val) (root.phaseStart current.val)
      (root.phaseWord current.val).bits entryColumn)
    (piece : after.source = .cbpStation root current entryColumn entryTrace)
    (nonzero : current.val ≠ 0)
    (firstColumn : entryColumn.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp current))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.cbp current))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp current))
      ((needs hcode hseed (.dispatch root (.cbp current))).get i)) := by
  exact nonzero_cbp_read_mem_cover T c hc reg edgeData after registered
    root current entryColumn entryTrace piece nonzero firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

#check @nonzero_cbp_read_branch
#print axioms nonzero_cbp_read_covers
#print axioms nonzero_cbp_read_mem_cover
#print axioms nonzero_cbp_read_branch

end
end Tile.Section4.Round3.R5StarNonzeroCbpReadCover
