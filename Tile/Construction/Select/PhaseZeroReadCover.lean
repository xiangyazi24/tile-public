/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived partial result verified by designated CHECK.
Source pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
This candidate constructs every actual phase-zero read SourceCover from
existing Tower and SelectedRootBindingPrior inputs. No additional producer
hypothesis, table scan, inventory census, resource-option change, or new model.
Designated CHECK: EXIT 0; 0 errors; 0 sorry; 8.67 s; allowed axioms.
-/
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.Outputs
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Invariant.SourceAncestry
import Tile.Construction.Select.Trace
import Tile.Construction.Tower.PredCell
import Tile.Construction.Passes.Cbp.Adm0
import Tile.Construction.Family.Select

set_option autoImplicit false


namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.Ancestry
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

private theorem completed_column_last_station (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (final : SelectReturnRole) (choice : EntryRef),
      (ancestry.registration child).source = .selectReturn final choice →
      ∃ (a : history.NonseedOccurrence) (r : SelectStationRole)
        (choice' : Option EntryRef),
        Anc raw a child ∧ history.rank a < history.rank child ∧
        (ancestry.registration a).source = .selectStation r choice' ∧
        r.word = final.word ∧ r.side = final.side ∧ r.odd = final.odd ∧
        r.frame = final.frame ∧ r.column.val = final.exit.column.val ∧
        r.trace.row = final.exit.trace.row ∧
        r.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
          r.trace.row.b r.trace.row.bp).length ∧
        r.trace.writtenPrefix = final.exit.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
    intro final choice hsrc
    rcases ancestry.source_edge child with hinit | ⟨parent, href, edge⟩
    · rw [hsrc] at hinit
      simp only [AuthSource.Initial] at hinit
    · have hpc : ParentOf raw parent child := href
      have hlt := parentOf_rank_lt hpc
      have hltN : history.rank parent < n := hn ▸ hlt
      rw [hsrc] at edge
      generalize hps : (ancestry.registration parent).source = ps at edge
      cases edge with
      | selectReset before after oldChoice edge =>
        obtain ⟨hw, hs, ho, hf, hcol, hrow, -, hwp, hlast, -, -⟩ := edge
        exact ⟨parent, before, _, Relation.ReflTransGen.single hpc, hltN, hps,
          hw, hs, ho, hf, hcol, hrow, hlast, hwp⟩
      | selectReturn before after oldChoice edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hcol, hrow, -, -, hwp, -⟩ := edge
        obtain ⟨a, r, choice', hanc, halt, hreg, hw', hs', ho', hf', hcol',
          hrow', hlast, hwp'⟩ := ih _ hlt parent rfl before choice hps
        exact ⟨a, r, choice', hanc.tail hpc, lt_trans halt hltN, hreg,
          hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf,
          hcol'.trans hcol, hrow'.trans hrow, hlast, hwp'.trans hwp⟩

/-- Every input/output column of an actual SELECT return has an actual
completed station ancestor. Its chosen output prefix agrees with the return;
no source-row equality across pending refinements is asserted. -/
theorem completed_column (ancestry : AuthenticatedAncestry raw)
    (terminal : history.NonseedOccurrence) (final : SelectReturnRole) (choice : EntryRef)
    (hsrc : (ancestry.registration terminal).source = .selectReturn final choice)
    (column : Nat) (hcolumn : column < final.word.bits.length) :
    ∃ (a : history.NonseedOccurrence) (r : SelectStationRole)
      (choice' : Option EntryRef),
      Anc raw a terminal ∧ history.rank a < history.rank terminal ∧
      (ancestry.registration a).source = .selectStation r choice' ∧
      r.word = final.word ∧ r.side = final.side ∧ r.odd = final.odd ∧
      r.frame = final.frame ∧ r.column.val = column ∧
      r.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
        r.trace.row.b r.trace.row.bp).length ∧
      r.trace.writtenPrefix ++ [r.trace.row.bp] <+: final.exit.output := by
  obtain ⟨last, lastRole, lastChoice, hlastAnc, hlastRank, hlastSource,
    hword, hside, hodd, hframe, hlastColumn, hrow, hlastSlot, hwritten⟩ :=
    completed_column_last_station ancestry terminal final choice hsrc
  have hbound : column ≤ lastRole.column.val := by
    have hfinal := final.exit.final
    omega
  have hlastOutput :
      lastRole.trace.writtenPrefix ++ [lastRole.trace.row.bp] = final.exit.output := by
    change lastRole.trace.writtenPrefix ++ [lastRole.trace.row.bp] =
      final.exit.trace.writtenPrefix ++ [final.exit.trace.row.bp]
    rw [hwritten, hrow]
  by_cases heq : column = lastRole.column.val
  · refine ⟨last, lastRole, lastChoice, hlastAnc, hlastRank, hlastSource,
      hword, hside, hodd, hframe, heq.symm, hlastSlot, ?_⟩
    rw [hlastOutput]
  · obtain ⟨a, role, oldChoice, hanc, hreg, hcol, hslot, hw, hs, ho, hf, hprefix⟩ :=
      Tile.Construction.Select.Trace.column_ancestor_trace ancestry last lastRole lastChoice
        hlastSource column (by omega)
    have hbase : lastRole.trace.writtenPrefix <+: final.exit.output := by
      rw [← hlastOutput]
      exact List.prefix_append _ _
    exact ⟨a, role, oldChoice, hanc.trans hlastAnc,
      lt_of_le_of_lt (anc_rank_le hanc) hlastRank, hreg,
      hw.trans hword, hs.trans hside, ho.trans hodd, hf.trans hframe,
      hcol, hslot, hprefix.trans hbase⟩

/-- Every column is supplied by a literal source of the original tower,
strictly earlier than the registered terminal return. Complete ancestry is
derived on the kept history, rather than added as an input hypothesis. -/
theorem completed_columnB {N : Nat} (T : Tower raw N)
    (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : SelectReturnRole) (choice : EntryRef)
    (hsrc : (T.1 terminal ht).source = .selectReturn final choice)
    (column : Nat) (hcolumn : column < final.word.bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (r : SelectStationRole) (choice' : Option EntryRef),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .selectStation r choice' ∧
      r.word = final.word ∧ r.side = final.side ∧ r.odd = final.odd ∧
      r.frame = final.frame ∧ r.column.val = column ∧
      r.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
        r.trace.row.b r.trace.row.bp).length ∧
      r.trace.writtenPrefix ++ [r.trace.row.bp] <+: final.exit.output := by
  have hreg : ((ancT raw N T).registration ((K raw N).occ terminal ht)).source =
      .selectReturn final choice := by
    rw [ancT_source, reg_congr raw N T ((K raw N).src_occ ht) _ ht]
    exact hsrc
  obtain ⟨a, r, choice', -, hlt, hreg', hw, hs, ho, hf, hcol, hlast, hprefix⟩ :=
    completed_column (ancT raw N T) _ final choice hreg column hcolumn
  rw [ancT_source] at hreg'
  rw [rank_src raw N a, rank_src raw N ((K raw N).occ terminal ht),
    (K raw N).src_occ ht] at hlt
  exact ⟨(K raw N).src a, (K raw N).src_keep a, r, choice', hlt, hreg',
    hw, hs, ho, hf, hcol, hlast, hprefix⟩

#print axioms completed_column
#print axioms completed_columnB

end
end Tile.Construction.Select.PhaseZeroReadCover



namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Tower.BlockedOccupied
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A prior cell of an actual SELECT station has an actual earlier
station writer with the same input word, side, parity, and frame.
Pending refinements are handled by the existing physical-prefix prior_step,
so no equality of old and final option rows is asserted. -/
theorem station_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (role : SelectStationRole) (choice : Option EntryRef),
        (T.1 p hp).source = .selectStation role choice →
        ∀ q ∈ (AuthSource.selectStation (code := code) (hcode := hcode)
            (hseed := hseed) role choice).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (r : SelectStationRole) (choice' : Option EntryRef),
            history.rank a < history.rank p ∧
            (T.1 a ha).source = .selectStation r choice' ∧
            r.word = role.word ∧ r.side = role.side ∧
            r.odd = role.odd ∧ r.frame = role.frame ∧ r.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk role choice hsrc q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed seedPosition =>
      have hinit := hseedC seedPosition href
      rw [hsrc] at hinit
      simp only [AuthSource.Initial] at hinit
    | birth m =>
      obtain ⟨parent, hpp, -, edge⟩ := hbirthC m href
      have hparent : history.rank parent < N := lt_trans hpp hp
      change AuthSourceEdge (.birth (history.rank p))
        (T.1 parent hparent).source (T.1 p hp).source at edge
      have hq' : q ∈ (T.1 p hp).source.prior := by rw [hsrc]; exact hq
      have hstep := prior_step edge hq'
      rw [hsrc] at edge
      generalize hps : (T.1 parent hparent).source = ps at edge
      cases edge with
      | receiverSelect context index after last word side parity frame column first =>
        change q ∈ (role.sourcePrefix.take role.slot.val).map Prod.fst at hq
        rw [first] at hq
        exact (take_zero_map hq).elim
      | selectStation before after oldChoice newChoice edge choiceLink =>
        obtain ⟨hw, hs, ho, hf, -⟩ := Tile.Construction.Invariant.SourceAncestry.stationEdge_facts
            edge
        rw [hps] at hstep
        rcases hstep with hprior | hsite
        · obtain ⟨a, ha, r, choice', hlt, hreg, hw', hs', ho', hf', hposition⟩ :=
            ih (history.rank parent) (hk ▸ hpp) parent hparent rfl
              before oldChoice hps q hprior
          exact ⟨a, ha, r, choice', lt_trans hlt hpp, hreg,
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hposition⟩
        · exact ⟨parent, hparent, before, oldChoice, hpp, hps,
            hw, hs, ho, hf, hsite.symm⟩

/-- Every source-list point of an actual completed station has an actual
registered writer no later than that station. The current slot is retained
as a separate case, so no unproved endpoint separation is required. -/
theorem completed_station_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hsrc : (T.1 p hp).source = .selectStation role choice)
    (last : role.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side
        role.odd).slots
      role.trace.row.b role.trace.row.bp).length)
    (q : Position 3)
    (listed : q ∈ ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b role.trace.row.bp).map (fun x => role.frame.place
        (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin role.side
            role.odd
          role.word.bits.length role.column.val) x.1))) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (r : SelectStationRole) (choice' : Option EntryRef),
      history.rank a ≤ history.rank p ∧
      (T.1 a ha).source = .selectStation r choice' ∧
      r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧
      r.frame = role.frame ∧ r.position = q := by
  have hprefix : q ∈ selPre role.side role.odd role.frame role.word.bits.length
      role.column.val role.trace.row (role.slot.val + 1) := by
    unfold selPre
    rw [last, List.take_length]
    exact listed
  rcases selPre_step role hprefix with hprior | hcurrent
  · obtain ⟨a, ha, r, choice', hlt, hreg, hw, hs, ho, hf, hsite⟩ :=
      station_prior_writer T (history.rank p) p hp rfl role choice hsrc q hprior
    exact ⟨a, ha, r, choice', hlt.le, hreg, hw, hs, ho, hf, hsite⟩
  · exact ⟨p, hp, role, choice, le_rfl, hsrc, rfl, rfl, rfl, rfl, hcurrent.symm⟩

/-- An actual completed station from the final SELECT run supplies the
precise earlier SelectorWriter interface at any of its listed sites. -/
theorem completed_station_selectorWriter {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (role : SelectStationRole) (choice : Option EntryRef)
    (hsrc : ((prevOf T c hc) p hp).source = .selectStation role choice)
    (final : SelectReturnRole)
    (hw : role.word = final.word) (hs : role.side = final.side)
    (ho : role.odd = final.odd) (hf : role.frame = final.frame)
    (last : role.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side
        role.odd).slots
      role.trace.row.b role.trace.row.bp).length)
    (q : Position 3)
    (listed : q ∈ ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b role.trace.row.bp).map (fun x => role.frame.place
        (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin role.side
            role.odd
          role.word.bits.length role.column.val) x.1))) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c),
      SelectorWriter final ((prevOf T c hc) a ha).source ∧
      ((prevOf T c hc) a ha).source.move.1 = q := by
  obtain ⟨a, haN, r, choice', hap, hreg, hw', hs', ho', hf', hsite⟩ :=
    completed_station_writer T p (hc ▸ hp) role choice hsrc last q listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hap hp
  refine ⟨a, ha, ?_, ?_⟩
  · change SelectorWriter final (T.1 a (hc ▸ ha)).source
    rw [hreg]
    exact ⟨hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf⟩
  · change (T.1 a (hc ▸ ha)).source.move.1 = q
    rw [hreg]
    exact hsite

#print axioms station_prior_writer
#print axioms completed_station_writer
#print axioms completed_station_selectorWriter

end
end Tile.Construction.Select.PhaseZeroReadCover



namespace Tile.Construction.Select.PhaseZeroReadCover
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Select.Trace

noncomputable section

/-- The SELECT output has exactly one written bit for each input column. -/
theorem select_output_length (final : SelectReturnRole) :
    final.exit.output.length = final.word.bits.length := by
  have hp : final.exit.trace.writtenPrefix.length = final.exit.column.val := by
    rw [final.exit.trace.path.length, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt final.exit.column.isLt)]
  change (final.exit.trace.writtenPrefix ++ [final.exit.trace.row.bp]).length = _
  rw [List.length_append, List.length_singleton, hp]
  exact final.exit.final

/-- Root.word_eq makes the first dispatch word the selected output word. -/
theorem phaseZero_readWord_bits (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0) :
    (root.phaseWord phase.val).bits = root.word.bits := by
  rw [zero]
  exact root.word_eq.symm

/-- A completed column's inherited written prefix fixes its output bit.
This is the exact prefix statement supplied by column_ancestor_trace. -/
theorem written_of_output_prefix (role : SelectStationRole) (final : SelectReturnRole)
    (hpre : role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output) :
    final.exit.output[role.column.val]? = some role.trace.row.bp := by
  obtain ⟨tail, ht⟩ := hpre
  rw [← ht, List.getElem?_append_left (by simp [writtenPrefix_length]),
    List.getElem?_append_right (le_of_eq (writtenPrefix_length role)),
    writtenPrefix_length, Nat.sub_self]
  rfl

/-- The actual phase-zero word reads the bit written by its completed
SELECT column, with no choice-row equality needed at the earlier store slot. -/
theorem phaseZero_read_bit (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (final : SelectReturnRole) (output : root.word.bits = final.exit.output)
    (role : SelectStationRole)
    (hpre : role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output) :
    (root.phaseWord phase.val).bits[role.column.val]? = some role.trace.row.bp := by
  rw [phaseZero_readWord_bits root phase zero, output]
  exact written_of_output_prefix role final hpre

/-- Source-frame identity at every side and parity: shifting the next
read guard by 17 gives the preceding station's written-bit store coordinate.
The common suffix-indexed origin is used directly, without guessing a pitch. -/
theorem phaseZero_read_position (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (zero : phase.val = 0)
    (final : SelectReturnRole) (output : root.word.bits = final.exit.output)
    (role : SelectStationRole) (word : role.word = final.word)
    (frame : role.frame = root.frame) :
    role.frame.place (Position.translate
        (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
        (Tile.Checker.TreeStock.pos 2 (if role.trace.row.bp then 17 else 19) 0)) =
      (root.phaseFrame phase.val).place (Position.translate
        (columnOrigin (root.phaseWord phase.val).bits.length role.column.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard role.trace.row.bp)) := by
  have hlen : (root.phaseWord phase.val).bits.length = role.word.bits.length := by
    rw [phaseZero_readWord_bits root phase zero, output, select_output_length final, word]
  rw [cbpStationOrigin_eq, hlen,
    (show root.phaseFrame phase.val = root.phaseFrame 0 from congrArg root.phaseFrame zero),
    Dispatch.Root.phaseFrame, Tile.Construction.Tower.PredCell.shift_place, frame]
  change root.frame.place (Position.translate
      (columnOrigin role.word.bits.length role.column.val)
      (Tile.Checker.TreeStock.pos 2 (if role.trace.row.bp then 17 else 19) 0)) =
    root.frame.place (Tile.Checker.TreeStock.pos 0 17 0 + Position.translate
      (columnOrigin role.word.bits.length role.column.val)
      (if role.trace.row.bp then Tile.Checker.TreeStock.pos 2 0 0
        else Tile.Checker.TreeStock.pos 2 2 0))
  congr 1
  cases role.trace.row.bp <;>
    funext axis <;>
    fin_cases axis <;>
    simp [Position.translate, Tile.Checker.TreeStock.pos,
      Matrix.vecHead, Matrix.vecTail] <;> omega

#print axioms select_output_length
#print axioms phaseZero_readWord_bits
#print axioms written_of_output_prefix
#print axioms phaseZero_read_bit
#print axioms phaseZero_read_position

end
end Tile.Construction.Select.PhaseZeroReadCover




namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource
open Tile.Checker.TreeStock (pos)

/-- The existing even SELECT source stores its written bit at this one
literal source ordinal. Only List.getElem? and the coordinate projection
reduce; transition rows, tile faces, and inventories are never traversed. -/
theorem even_store_get (side : Fin 4) (read written : Bool) :
    (((Tile.Construction.Family.Select.evenData side).slots read written)[34 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- Source membership extracted from that single actual list entry. -/
theorem even_store_mem (side : Fin 4) (read written : Bool) :
    ∃ slot ∈ (Tile.Construction.Family.Select.evenData side).slots read written,
      slot.1 = pos 2 (if written then 17 else 19) 0 := by
  have h := even_store_get side read written
  cases hslot : ((Tile.Construction.Family.Select.evenData side).slots read written)[34 -
      (if read then 4 else 0) - (if written then 2 else 0)]? with
  | none =>
    rw [hslot] at h
    cases h
  | some slot =>
    refine ⟨slot, List.mem_of_getElem? hslot, ?_⟩
    rw [hslot] at h
    exact Option.some.inj h

/-- The reached even SELECT station's source list contains its write site.
The parity fact is supplied by the existing actual-history SELECT input
theorem, rather than imposed on SourceRegistration or EntryRecipeCover. -/
theorem station_store_mem (role : SelectStationRole) (even : role.odd = false) :
    ∃ slot ∈ (cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp,
      slot.1 = pos 2 (if role.trace.row.bp then 17 else 19) 0 := by
  have hdata : cbpData role.side role.odd = Tile.Construction.Family.Select.evenData role.side := by
    simp [cbpData, even]
  rw [hdata]
  exact even_store_mem role.side role.trace.row.b role.trace.row.bp

/-- Map the literal slot through its own actual station origin and frame. -/
theorem station_store_site_mem (role : SelectStationRole) (even : role.odd = false) :
    role.frame.place (Position.translate
        (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
        (pos 2 (if role.trace.row.bp then 17 else 19) 0)) ∈
      ((cbpData role.side role.odd).slots role.trace.row.b role.trace.row.bp).map
        (fun slot => role.frame.place (Position.translate
          (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val) slot.1)) := by
  obtain ⟨slot, member, site⟩ := station_store_mem role even
  exact List.mem_map.mpr ⟨slot, member, congrArg
    (fun q => role.frame.place (Position.translate
      (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val) q)) site⟩

#print axioms even_store_get
#print axioms even_store_mem
#print axioms station_store_mem
#print axioms station_store_site_mem

end Tile.Construction.Select.PhaseZeroReadCover


namespace Tile.Construction.Select.PhaseZeroReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every actual phase-zero read need is written by a literal earlier
registered SELECT station with the required output bit and exact site.
The completed columns, even parity, and source-slot membership are derived,
not supplied as additional hypotheses of the cover. -/
theorem phaseZero_read_covers {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root) :
    ∀ column : Fin (root.phaseWord phase.val).bits.length,
      Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
        ⟨.read column.val ((root.phaseWord phase.val).bits.get column),
          (root.phaseFrame phase.val).place
            (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
              (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord phase.val).bits.get
                  column)))⟩) := by
  obtain ⟨selected, terminal, selectedRole, final, choice, hs, ht,
    selectedRef, selectedSource, terminalSource, take, word, writtenPrefixProof,
    output, body, last, owner, side, parity, frame,
    finalSide, finalParity, finalFrame⟩ := binding
  have finalOwner : final.word.sender = root.word.sender := by
    rw [← word]
    exact owner
  have finalEven : final.odd = false :=
    (Tile.Construction.Tower.Outputs.selectReturnPriorB raw N T terminal (hc ▸ ht)
      final choice terminalSource).1
  have lengthEq : (root.phaseWord phase.val).bits.length = final.word.bits.length := by
    rw [phaseZero_readWord_bits root phase zero, output, select_output_length]
  intro column
  have hcolumn : column.val < final.word.bits.length := by
    rw [← lengthEq]
    exact column.isLt
  obtain ⟨completed, hpN, role, stationChoice, beforeTerminal, stationSource,
    sameWord, sameSide, sameParity, sameFrame, sameColumn, lastSlot, outputPrefix⟩ :=
    completed_columnB T terminal (hc ▸ ht) final choice terminalSource column.val hcolumn
  have hp : history.rank completed < history.rank c := lt_trans beforeTerminal ht
  have even : role.odd = false := sameParity.trans finalEven
  have rootFrame : role.frame = root.frame := sameFrame.trans finalFrame
  have bitLookup := phaseZero_read_bit root phase zero final output role outputPrefix
  rw [sameColumn, List.getElem?_eq_getElem column.isLt] at bitLookup
  have bit : (root.phaseWord phase.val).bits.get column = role.trace.row.bp :=
    Option.some.inj bitLookup
  let q := role.frame.place (Position.translate
    (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
    (pos 2 (if role.trace.row.bp then 17 else 19) 0))
  obtain ⟨a, ha, allowed, writerSite⟩ :=
    completed_station_selectorWriter T c hc completed hp role stationChoice stationSource
      final sameWord sameSide sameParity sameFrame lastSlot q
      (station_store_site_mem role even)
  let need : Need :=
    ⟨.read column.val ((root.phaseWord phase.val).bits.get column),
      (root.phaseFrame phase.val).place
        (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord phase.val).bits.get
              column)))⟩
  have site : q = need.position := by
    change role.frame.place (Position.translate
        (cbpStationOrigin role.side role.odd role.word.bits.length role.column.val)
        (pos 2 (if role.trace.row.bp then 17 else 19) 0)) = _
    rw [phaseZero_read_position root phase zero final output role sameWord rootFrame]
    change (root.phaseFrame phase.val).place
        (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length role.column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard role.trace.row.bp)) =
      (root.phaseFrame phase.val).place
        (Position.translate (columnOrigin (root.phaseWord phase.val).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.phaseWord phase.val).bits.get
              column)))
    rw [sameColumn, bit]
  let writer := ((prevOf T c hc) a ha).source
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase)) need :=
    .selectPhaseZero root phase need zero final choice writer allowed
      output finalOwner finalSide finalParity finalFrame body last (writerSite.trans site)
  change Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need)
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro s hwriter
    change some writer = some s at hwriter
    cases hwriter
    exact ⟨a, ha, rfl⟩
  · intro s haux
    change s ∈ [AuthSource.selectReturn final choice] at haux
    have heq := List.mem_singleton.mp haux
    subst s
    exact ⟨terminal, ht, terminalSource⟩

/-- The read cases of the existing strip, with no replacement need list. -/
theorem phaseZero_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root (.cbp phase)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase)) need) := by
  have covers := phaseZero_read_covers T c hc root phase zero binding
  simp only [needs, strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact covers column
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Exact indexed read branch consumed by EntryRecipeCover. -/
theorem phaseZero_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (zero : phase.val = 0)
    (binding : SelectedRootBindingPrior (prevOf T c hc) root)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  exact phaseZero_read_mem_cover T c hc root phase zero binding _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

#print axioms phaseZero_read_covers
#print axioms phaseZero_read_mem_cover
#print axioms phaseZero_read_branch

end
end Tile.Construction.Select.PhaseZeroReadCover
