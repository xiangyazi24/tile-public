/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual FUP/FAN indexed parent SourceCover branches from an earlier draft: result
76a863f3ed4dafac68fdd8af2b8edfc0c617a4bc, source pin6a53cdd60e.
Verified by the designated CHECK: EXIT0, errors0, sorry0,7.77s;
all ten printed axiom lists contain only standard axioms.
SourceSuccessor.position and stationOrigin_zero preserve the exact raw
parent registration and unchanged need site, including FUP pass zero.
-/
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Select.SeamReification

set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The actual FUP entry seam distinguishes the last CBP phase at pass
zero from the immediately preceding FUP pass at each later pass. -/
theorem fup_first_join_precedes {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fupStation root pass column)) :
    DispatchPrecedes root (.fup pass) source := by
  cases join with
  | cbpFup root phase last exit key output c first => exact ⟨rfl, rfl, last⟩
  | fupNext root pass c d step => omega
  | fupPass root previous current step c first => exact ⟨rfl, step.symm⟩

/-- The actual FAN entry seam is the head of FUP pass 8, not an arbitrary
same-root FUP source or a same-pass FAN station. -/
theorem fan_first_join_precedes {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fanStation root column)) :
    DispatchPrecedes root .fan source := by
  cases join with
  | fupFan root pass last c first => exact ⟨rfl, last⟩
  | fanNext root c d step => omega

theorem fup_entry_precedes {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    DispatchPrecedes root (.fup pass) before.source := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    exact fup_first_join_precedes root pass column firstColumn join
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fan_entry_precedes {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    DispatchPrecedes root .fan before.source := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    exact fan_first_join_precedes root column firstColumn join
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

/-- Existing station-origin-at-zero geometry, applied to FUP's own driver. -/
theorem fup_entry_parent_position (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    after.predecessorPosition = (root.fupFrame pass).place (pos (-1) 1 0) := by
  unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
  rw [dif_pos firstIndex]
  change after.source.frame.place after.source.producer = _
  rw [piece]
  change (root.fupFrame pass).place (Position.translate
      (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity pass))
        (root.fupWord pass).bits.length column.val) (pos (-1) 1 0)) = _
  simp [firstColumn, Tile.Construction.Select.SeamReification.stationOrigin_zero,
      Position.translate]

/-- Existing station-origin-at-zero geometry, applied to FAN's own driver. -/
theorem fan_entry_parent_position (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    after.predecessorPosition = root.fanFrame.place (pos (-1) 1 0) := by
  unfold Dispatch.Occurrence.predecessorPosition Dispatch.Occurrence.predecessorLocal
  rw [dif_pos firstIndex]
  change after.source.frame.place after.source.producer = _
  rw [piece]
  change root.fanFrame.place (Position.translate
      (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
        root.fanWord.bits.length column.val) (pos (-1) 1 0)) = _
  simp [firstColumn, Tile.Construction.Select.SeamReification.stationOrigin_zero,
      Position.translate]

/-- FUP cannot have a SELECT-to-CBP entry edge. Its actual dispatch parent
has the exact allowed previous phase and the exact parent need position. -/
theorem fup_edge_parent (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ before : Dispatch.Occurrence, source = .dispatch before ∧
      DispatchPrecedes root (.fup pass) before.source ∧
      before.position = (root.fupFrame pass).place (pos (-1) 1 0) := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    exact ⟨before, rfl,
      fup_entry_precedes root pass column piece firstColumn firstIndex successor,
      successor.position.trans
        (fup_entry_parent_position after root pass column piece firstColumn firstIndex)⟩

theorem fan_edge_parent (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ before : Dispatch.Occurrence, source = .dispatch before ∧
      DispatchPrecedes root .fan before.source ∧
      before.position = root.fanFrame.place (pos (-1) 1 0) := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    exact ⟨before, rfl,
      fan_entry_precedes root column piece firstColumn firstIndex successor,
      successor.position.trans
        (fan_entry_parent_position after root column piece firstColumn firstIndex)⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_registered_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (before : Dispatch.Occurrence),
      (prev a ha).source = .dispatch before ∧
      DispatchPrecedes root (.fup pass) before.source ∧
      before.position = (root.fupFrame pass).place (pos (-1) 1 0) := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨before, hsource, hprevious, hsite⟩ := fup_edge_parent
      (.birth (history.rank c)) (prev parent hp).source after root pass column
      piece firstColumn firstIndex edge
    exact ⟨parent, hp, before, hsource, hprevious, hsite⟩

theorem fan_registered_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
      (before : Dispatch.Occurrence),
      (prev a ha).source = .dispatch before ∧
      DispatchPrecedes root .fan before.source ∧
      before.position = root.fanFrame.place (pos (-1) 1 0) := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨before, hsource, hprevious, hsite⟩ := fan_edge_parent
      (.birth (history.rank c)) (prev parent hp).source after root column
      piece firstColumn firstIndex edge
    exact ⟨parent, hp, before, hsource, hprevious, hsite⟩

theorem fup_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover prev (.dispatch root (.fup pass))
      ⟨.parent, (root.fupFrame pass).place (pos (-1) 1 0)⟩) := by
  obtain ⟨parent, hp, before, hsource, hprevious, hsite⟩ :=
    fup_registered_parent prev reg edgeData after registered
      root pass column piece firstColumn firstIndex
  let recipe : Recipe code hcode hseed (.dispatch root (.fup pass))
      ⟨.parent, (root.fupFrame pass).place (pos (-1) 1 0)⟩ :=
    .dispatchPrevious root (.fup pass) _ before hprevious hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch before) = some source at hwriter
    cases hwriter
    exact ⟨parent, hp, hsource⟩
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem fan_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover prev (.dispatch root .fan)
      ⟨.parent, root.fanFrame.place (pos (-1) 1 0)⟩) := by
  obtain ⟨parent, hp, before, hsource, hprevious, hsite⟩ :=
    fan_registered_parent prev reg edgeData after registered
      root column piece firstColumn firstIndex
  let recipe : Recipe code hcode hseed (.dispatch root .fan)
      ⟨.parent, root.fanFrame.place (pos (-1) 1 0)⟩ :=
    .dispatchPrevious root .fan _ before hprevious hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch before) = some source at hwriter
    cases hwriter
    exact ⟨parent, hp, hsource⟩
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Unchanged generic strip inversion, reused from checkpoint04's private
list helper. This administrative adapter is not claimed as new CBP credit. -/
private theorem strip_parent_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (pos (-1) 1 0)⟩ := by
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

/-- Every exact parent-tagged FUP needs index, for all nine actual passes. -/
theorem fup_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup pass))).length)
    (kind : ((needs hcode hseed (.dispatch root (.fup pass))).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root (.fup pass))
      ((needs hcode hseed (.dispatch root (.fup pass))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.fup pass))).get i ∈
      needs hcode hseed (.dispatch root (.fup pass)) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.fup pass))).get i ∈
      strip (root.fupWord pass) (root.fupFrame pass) := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact fup_parent_cover prev reg edgeData after registered
    root pass column piece firstColumn firstIndex

/-- The exact parent-tagged FAN needs index at its actual entry. -/
theorem fan_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : ((needs hcode hseed (.dispatch root .fan)).get i).kind = .parent) :
    Nonempty (SourceCover prev (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  have member : (needs hcode hseed (.dispatch root .fan)).get i ∈
      needs hcode hseed (.dispatch root .fan) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root .fan)).get i ∈
      strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact fan_parent_cover prev reg edgeData after registered
    root column piece firstColumn firstIndex

#check @fup_parent_branch
#check @fan_parent_branch
#print axioms fup_first_join_precedes
#print axioms fan_first_join_precedes
#print axioms fup_entry_parent_position
#print axioms fan_entry_parent_position
#print axioms fup_registered_parent
#print axioms fan_registered_parent
#print axioms fup_parent_cover
#print axioms fan_parent_cover
#print axioms fup_parent_branch
#print axioms fan_parent_branch

end
end Tile.Construction.Passes.Fup.FanParentCover
