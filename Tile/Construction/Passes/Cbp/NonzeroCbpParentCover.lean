/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived actual nonzero CBP parent SourceCover branch at source pin
6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf, an earlier draft: result3654186dc.
Verified by designated CHECK: EXIT0, errors0, sorry0, standard axioms,7.28s.
Other needs and full EntryRecipeCover/SourceRegistration/relative_extension
remain open; the earlier-material helper is not installed here.
-/
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.PredCell

set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.NonzeroCbpParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- A join into column zero of a CBP phase is a whole-phase seam.
The intra-pass cbpNext constructor cannot enter column zero. -/
theorem cbp_first_join_precedes {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.cbpStation root phase column trace)) :
    DispatchPrecedes root (.cbp phase) source := by
  cases join with
  | cbpNext root phase c d before after step control written =>
    omega
  | cbpPhase root previous current exit key step output c first after =>
    exact ⟨rfl, step.symm⟩

/-- The literal graph of a first-column, first-index CBP occurrence
selects its preceding phase, not just a same-root source. -/
theorem cbp_entry_precedes {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    DispatchPrecedes root (.cbp phase) before.source := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · apply cbp_first_join_precedes root phase column trace firstColumn
    rw [piece] at join
    exact join
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- The entry's predecessor is exactly the ordinary strip parent need.
The station-origin identity is the existing source zero-column lemma. -/
theorem cbp_entry_parent_position (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    after.predecessorPosition =
      (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
  rw [dif_pos firstIndex]
  change after.source.frame.place after.source.producer = _
  rw [piece]
  change (root.phaseFrame phase.val).place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin root.side
          (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) = _
  rw [firstColumn, Tile.Construction.Tower.PredCell.cbpStationOrigin_zero]
  congr 1
  funext axis
  simp [Position.translate]

/-- A source edge into a nonzero CBP entry must come from dispatch;
SELECT's entry edge is explicitly restricted to phase zero. -/
theorem cbp_nonzero_edge_parent (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ before : Dispatch.Occurrence, source = .dispatch before ∧
      DispatchPrecedes root (.cbp phase) before.source ∧
      before.position =
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    have samePhase := congrArg (fun s : Dispatch.SourcePiece => match s with
      | .cbpStation _ current _ _ => current.val
      | _ => 0) (oldPiece.symm.trans piece)
    change oldPhase.val = phase.val at samePhase
    exact (nonzero (samePhase.symm.trans zero)).elim
  | dispatch before after successor =>
    exact ⟨before, rfl,
      cbp_entry_precedes root phase column trace piece firstColumn firstIndex successor,
      successor.position.trans
        (cbp_entry_parent_position after root phase column trace piece firstColumn firstIndex)⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- EdgeData identifies the literal earlier registered parent writer.
There is no source selection from an equal tile or position. -/
theorem cbp_nonzero_registered_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (before : Dispatch.Occurrence),
      (prev a ha).source = .dispatch before ∧
      DispatchPrecedes root (.cbp phase) before.source ∧
      before.position =
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨before, hsource, hprevious, hsite⟩ := cbp_nonzero_edge_parent
      (.birth (history.rank c)) (prev parent hp).source after root phase column trace
      piece nonzero firstColumn firstIndex edge
    exact ⟨parent, hp, before, hsource, hprevious, hsite⟩

/-- The genuine nonzero-CBP parent SourceCover, using the actual immediate
parent. dispatchPrevious requires no auxiliary source at this branch. -/
theorem cbp_nonzero_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩) := by
  obtain ⟨parent, hp, before, hsource, hprevious, hsite⟩ :=
    cbp_nonzero_registered_parent prev reg edgeData after registered
      root phase column trace piece nonzero firstColumn firstIndex
  let recipe : Recipe code hcode hseed (.dispatch root (.cbp phase))
      ⟨.parent,
        (root.phaseFrame phase.val).place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ :=
    .dispatchPrevious root (.cbp phase) _ before hprevious hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch before) = some source at hwriter
    cases hwriter
    exact ⟨parent, hp, hsource⟩
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- The parent-tagged member of the unchanged strip is its literal parent
need. This is the checkpoint01 helper with its reported simp-list repair. -/
private theorem cbp_strip_parent_eq (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame) {need : Need}
    (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (Tile.Checker.TreeStock.pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

/-- Every actual needs index tagged parent is covered at a nonzero CBP
entry, in exactly the indexed target required by EntryRecipeCover. -/
theorem cbp_nonzero_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace)
    (nonzero : phase.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.cbp phase))).length)
    (kind : ((needs hcode hseed (.dispatch root (.cbp phase))).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root (.cbp phase))
      ((needs hcode hseed (.dispatch root (.cbp phase))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      needs hcode hseed (.dispatch root (.cbp phase)) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.cbp phase))).get i ∈
      strip (root.phaseWord phase.val) (root.phaseFrame phase.val) := by
    simpa only [needs] using member
  rw [cbp_strip_parent_eq _ _ inStrip kind]
  exact cbp_nonzero_parent_cover prev reg edgeData after registered
    root phase column trace piece nonzero firstColumn firstIndex

#print axioms cbp_first_join_precedes
#print axioms cbp_entry_precedes
#print axioms cbp_entry_parent_position
#print axioms cbp_nonzero_edge_parent
#print axioms cbp_nonzero_registered_parent
#print axioms cbp_nonzero_parent_cover
#print axioms cbp_nonzero_parent_branch

end
end Tile.Construction.Passes.Cbp.NonzeroCbpParentCover
