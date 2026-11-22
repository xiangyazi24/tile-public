/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual later-FUP and FAN read material from an earlier draft: checkpoint27, published
at f2b424e34c3ee3bfdda6eb40a53e6b9ce87feef7 with original source
SHA a0cf2a59c1cf576b9b9aef99b628260da3ac6d39eef85f2dc3ecb230ea83d92d.
Verified by the designated CHECK: EXIT0/errors0/sorry0,9.08s; both indexed
public types and all ten complete standard axiom lists were inspected.
All 27 original declaration statements and proofs are retained modulo the
canonical namespace, with two public type audit commands added.
The published source reuses accepted cp21/cp24 APIs and includes three
coordinate/word-projection normalization changes documented in its original
accepted-proof-hardening.diff. No new writer, completion or output premise.
-/
import Tile.Construction.Passes.Fup.FanStopCover
import Tile.Construction.Passes.Fup.FanExitCapCover
import Tile.Construction.Passes.Fup.All



set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanReadGeometry

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

/-- Both source origins recurse with the literal station shift (-32,0,0).
No origin formula, finite table, or valid-column arithmetic is assumed. -/
theorem fup_driver_origin_eq (parity : Bool) (n : Nat) :
    (Tile.Construction.Passes.Fup.All.fupDriver parity).origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0)
          ((Tile.Construction.Passes.Fup.All.fupDriver parity).origin n) =
        Position.translate (pos (-32) 0 0)
          ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

/-- The actual FUP station rebase is the unchanged strip's column origin. -/
theorem fup_stationOrigin_eq_columnOrigin (parity : Bool) (length column : Nat) :
    stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver parity) length column =
      columnOrigin length column := by
  simp only [columnOrigin, stationOrigin, fup_driver_origin_eq]

/-- The seam theorem's cell is the current strip's literal read guard,
shifted by the actual inter-generation vector. -/
theorem readGuard_shift (bit : Bool) :
    Tile.Construction.Passes.Fup.PieceGenerated.cellPos
        (Tile.Construction.Passes.Fup.SeamTables.shiftV (0, 17, 7)
          (Tile.Construction.Passes.Fup.Fup.readGuardCell bit)) =
      Position.translate (pos 0 17 7) (Tile.Construction.Passes.Delay.Driver.readGuard bit) := by
  cases bit <;> funext axis <;> fin_cases axis <;>
    simp [Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
        Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Construction.Passes.Fup.SeamTables.shiftV,
          Tile.Construction.Passes.Fup.Fup.readGuardCell,
          Tile.Construction.Passes.Delay.Driver.readGuard,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

private theorem translate_comm (a b p : Position 3) :
    Position.translate a (Position.translate b p) =
      Position.translate b (Position.translate a p) := by
  simp only [Position.translate]
  abel

/-- Membership in the full actual decoded and label-rendered previous
FUP station. Its index and raw bit are exactly those in SourcePiece.moves. -/
theorem fupStation_shifted_read_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (column : Fin (root.fupWord previous).bits.length) :
    Position.translate
        (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity previous))
          (root.fupWord previous).bits.length column.val)
        (Position.translate (pos 0 17 7)
          (Tile.Construction.Passes.Delay.Driver.readGuard
            ((root.fupWord previous).bits[column.val]'column.isLt))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map Prod.fst := by
  obtain ⟨entry, member, cell⟩ :=
    Tile.Construction.Passes.Fup.SeamTables.readGuard_placed previous (root.fupParity previous)
      ((root.fupWord previous).bits[column.val]'column.isLt)
  change _ ∈ (Dispatch.fupMoves root.side
      (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity previous))
        (root.fupWord previous).bits.length column.val)
      (Tile.Construction.Passes.Fup.Tables.stationTable previous (root.fupParity previous)
        ((root.fupWord previous).bits[column.val]'column.isLt))).map Prod.fst
  refine List.mem_map.mpr ⟨
    (Position.translate
      (stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity previous))
        (root.fupWord previous).bits.length column.val)
      (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).1,
      Dispatch.fupTile root.side (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).2),
    List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
  change Position.translate _ (Tile.Construction.Passes.Fup.PieceGenerated.cellPos entry.cell) = _
  rw [cell, readGuard_shift]

/-- Move the seam shift outside the unchanged current column origin.
Only List.get notation is normalized; no bit is replaced or inferred. -/
theorem fupStation_read_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (column : Fin (root.fupWord previous).bits.length) :
    Position.translate (pos 0 17 7)
        (Position.translate (columnOrigin (root.fupWord previous).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord previous).bits.get
              column))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map Prod.fst := by
  have member := fupStation_shifted_read_local_mem root previous column
  rw [fup_stationOrigin_eq_columnOrigin] at member
  rw [translate_comm]
  simpa only [List.get_eq_getElem] using member

/-- Exact current-FUP read membership in the actual preceding station at
the same column. All FUP raw bit lists are definitionally the same list. -/
theorem fup_read_column_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (column : Fin (root.fupWord current).bits.length) :
    (root.fupFrame current).place
        (Position.translate (columnOrigin (root.fupWord current).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard ((root.fupWord current).bits.get
              column))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fup_place_from_previous root previous current
      step]
  have member := fupStation_read_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- Exact FAN read membership in the actual FUP-eight station at the
same column. FAN's raw bits are definitionally the same previous list. -/
theorem fan_read_column_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place
        (Position.translate (columnOrigin root.fanWord.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard (root.fanWord.bits.get column))) ∈
      (Dispatch.SourcePiece.fupStation root previous column).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fan_place_from_previous root previous last]
  have member := fupStation_read_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- Every read in the unchanged current FUP strip belongs to its exact
previous same-column station. The Kind test only selects list constructors. -/
theorem fup_read_station_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (need : Need)
    (member : need ∈ strip (root.fupWord current) (root.fupFrame current))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    ∃ column : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupStation root previous column).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact ⟨column, fup_read_column_mem root previous current step column⟩
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

/-- Every read in the unchanged FAN strip belongs to its exact FUP-eight
same-column station. No FAN completion or new producer premise occurs. -/
theorem fan_read_station_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (need : Need) (member : need ∈ strip root.fanWord root.fanFrame)
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    ∃ column : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupStation root previous column).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact ⟨column, fan_read_column_mem root previous last column⟩
    · exact kind.elim
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact kind.elim

end
end Tile.Construction.Passes.Fup.FanReadGeometry



set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fupZeroSegment_join_prefix {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (zero : segment.val = 0)
    (join : Dispatch.PieceJoin source (.fupSegment root pass segment)) :
    source = .fupPrefix root pass := by
  cases join with
  | fupFirstSegment root pass segment first => rfl
  | fupSegment root pass previous current step => omega

theorem fupPrefix_join_station {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (join : Dispatch.PieceJoin source (.fupPrefix root pass)) :
    ∃ column : Fin (root.fupWord pass).bits.length,
      source = .fupStation root pass column ∧
      column.val + 1 = (root.fupWord pass).bits.length := by
  cases join with
  | fupReset root pass column last => exact ⟨column, rfl, last⟩

theorem fupStation_join_previous {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (positive : 0 < column.val)
    (join : Dispatch.PieceJoin source (.fupStation root pass column)) :
    ∃ previous : Fin (root.fupWord pass).bits.length,
      source = .fupStation root pass previous ∧ column.val = previous.val + 1 := by
  cases join with
  | cbpFup root phase last exit key output c first => omega
  | fupNext root pass previous current step => exact ⟨previous, rfl, step⟩
  | fupPass root previous current step c first => omega

theorem fupZeroSegment_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (zero : segment.val = 0)
    (piece : after.source = .fupSegment root pass segment)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupSegment root pass segment ∨
      before.source = .fupPrefix root pass ∧
      before.index.val + 1 = before.source.moves.length := by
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
    exact Or.inr ⟨fupZeroSegment_join_prefix root pass segment zero join, last⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupPrefix_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : after.source = .fupPrefix root pass)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupPrefix root pass ∨
      ∃ column : Fin (root.fupWord pass).bits.length,
        before.source = .fupStation root pass column ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val + 1 = (root.fupWord pass).bits.length := by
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
    obtain ⟨column, hsource, hcolumn⟩ := fupPrefix_join_station root pass join
    exact Or.inr ⟨column, hsource, last, hcolumn⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupStation_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (column : Fin (root.fupWord pass).bits.length) (positive : 0 < column.val)
    (piece : after.source = .fupStation root pass column)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupStation root pass column ∨
      ∃ previous : Fin (root.fupWord pass).bits.length,
        before.source = .fupStation root pass previous ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val = previous.val + 1 := by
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
    obtain ⟨previous, hsource, hstep⟩ := fupStation_join_previous root pass column positive join
    exact Or.inr ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The actual zero segment descends to its completed actual prefix.
Serial segment occurrences cannot invent or bypass the prefix seam. -/
theorem fupZeroSegment_completed_prefix {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (segment : Fin (root.fupWord pass).bits.length), segment.val = 0 →
        final.source = .fupSegment root pass segment →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupPrefix root pass ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass segment hzero hpiece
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
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupZeroSegment_predecessor root pass segment hzero hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass segment hzero same
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨hsource, hlast⟩ := previous
          exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩

/-- The actual prefix descends to the completed last forward station. -/
theorem fupPrefix_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9), final.source = .fupPrefix root pass →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence) (column : Fin (root.fupWord pass).bits.length),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupStation root pass column ∧
          before.index.val + 1 = before.source.moves.length ∧
          column.val + 1 = (root.fupWord pass).bits.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass hpiece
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
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupPrefix_predecessor root pass hpiece successor with same | previous
        · obtain ⟨a, ha, writer, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass same
          exact ⟨a, ha, writer, column, lt_trans hlt hp, hreg, hsource, hlast, hcolumn⟩
        · obtain ⟨column, hsource, hlast, hcolumn⟩ := previous
          exact ⟨parent, hpN, before, column, hp, hparent, hsource, hlast, hcolumn⟩

/-- Every strictly earlier column index has an actual completed ancestor.
Serial edges preserve the current column; column joins supply completion. -/
theorem fupStation_earlier_column {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (column target : Fin (root.fupWord pass).bits.length),
        final.source = .fupStation root pass column → target.val < column.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupStation root pass target ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass column target hpiece htarget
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
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fupStation_predecessor root pass column (by omega) hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass column target same htarget
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨previous, hsource, hlast, hstep⟩ := previous
          by_cases equal : target.val = previous.val
          · have indexEqual : target = previous := Fin.ext equal
            subst target
            exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩
          · have targetBefore : target.val < previous.val := by omega
            obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root pass previous target hsource targetBefore
            exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- Every requested previous-pass station is an actual completed source
strictly before the actual head. The route passes through segment zero,
the prefix reset, and the last station; it assumes no station presence. -/
theorem fupHead_completed_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9) (piece : final.source = .fupHead root pass)
    (target : Fin (root.fupWord pass).bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (before : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch before ∧
      before.source = .fupStation root pass target ∧
      before.index.val + 1 = before.source.moves.length := by
  have positive : 0 < (root.fupWord pass).bits.length := by
    have targetBound := target.isLt
    omega
  let zeroSegment : Fin (root.fupWord pass).bits.length := ⟨0, positive⟩
  obtain ⟨segmentEnd, hsegmentN, segmentSource, hsegmentRank, hsegmentReg,
      hsegmentPiece, hsegmentLast⟩ :=
    Tile.Construction.Passes.Fup.FanExitCapCover.fupHead_completed_segment T terminal ht final
        registered
      root pass piece zeroSegment
  obtain ⟨resetEnd, hresetN, resetSource, hresetRank, hresetReg, hresetPiece, hresetLast⟩ :=
    fupZeroSegment_completed_prefix T (history.rank segmentEnd) segmentEnd hsegmentN rfl
      segmentSource hsegmentReg root pass zeroSegment rfl hsegmentPiece
  obtain ⟨last, hlastN, lastSource, column, hlastRank, hlastReg,
      hlastPiece, hlastSlot, hlastColumn⟩ :=
    fupPrefix_last_station T (history.rank resetEnd) resetEnd hresetN rfl resetSource
      hresetReg root pass hresetPiece
  have lastBeforeHead : history.rank last < history.rank terminal :=
    lt_trans hlastRank (lt_trans hresetRank hsegmentRank)
  by_cases equal : target.val = column.val
  · have indexEqual : target = column := Fin.ext equal
    subst target
    exact ⟨last, hlastN, lastSource, lastBeforeHead, hlastReg, hlastPiece, hlastSlot⟩
  · have targetBefore : target.val < column.val := by
      have targetBound := target.isLt
      omega
    obtain ⟨a, ha, before, hlt, hreg, hsource, hslot⟩ :=
      fupStation_earlier_column T (history.rank last) last hlastN rfl lastSource hlastReg
        root pass column target hlastPiece targetBefore
    exact ⟨a, ha, before, lt_trans hlt lastBeforeHead, hreg, hsource, hslot⟩

end
end Tile.Construction.Passes.Fup.FanReadCover



set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A nonempty prior within a FUP station can only descend through a serial
edge in that exact same source. Pending refinements only target CBP stations. -/
theorem fupStation_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (station : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupStation root pass station)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Literal earlier writer in the exact registered FUP station, obtained by
strong rank descent through existing Tower EdgeData and dispatch_prior_step. -/
theorem fupStation_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (station : Fin (root.fupWord pass).bits.length),
        final.source = .fupStation root pass station →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .fupStation root pass station ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass station hpiece q hq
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
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        have hsame := fupStation_prior_source root pass station hpiece q hq successor
        have hbefore := hsame.trans hpiece
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass station hbefore q hprior
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, hp, hparent, hbefore, hsite.symm⟩

/-- Every listed cell of the actual completed station has a registered writer
in that same station no later than its terminal. No assumed presence is used
by the final entry adapters: their listed-cell proof comes from the source. -/
theorem completed_fupStation_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9)
    (station : Fin (root.fupWord pass).bits.length)
    (piece : final.source = .fupStation root pass station)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .fupStation root pass station ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, hlt, hreg, hsource, hsite⟩ :=
      fupStation_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root pass station piece q hprior
    exact ⟨a, ha, writer, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, piece, hcurrent.symm⟩

end
end Tile.Construction.Passes.Fup.FanReadCover


set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem fup_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need)
    (member : need ∈ needs hcode hseed (.dispatch root (.fup current)))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current)) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hstep⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fup_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered
      root current column piece nonzero firstColumn firstIndex
  have inStrip : need ∈ strip (root.fupWord current) (root.fupFrame current) := by
    simpa only [needs] using member
  obtain ⟨station, atStation⟩ :=
    Tile.Construction.Passes.Fup.FanReadGeometry.fup_read_station_mem
      root previous current hstep need inStrip kind
  obtain ⟨terminal, htN, final, hstationRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_station T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece station
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atStation
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupStation_writer T terminal htN final hregistered
      root previous station hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hstationRank hhead)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup current) writer.source := by
    rw [hsource]
    exact ⟨rfl, hstep.symm⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup current)) need :=
    .dispatchPrevious root (.fup current) need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

theorem fan_read_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root .fan))
    (kind : match need.kind with | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hpass⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fan_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered root column piece firstColumn firstIndex
  have inStrip : need ∈ strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  obtain ⟨station, atStation⟩ :=
    Tile.Construction.Passes.Fup.FanReadGeometry.fan_read_station_mem
      root previous hpass need inStrip kind
  obtain ⟨terminal, htN, final, hstationRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_station T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece station
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atStation
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupStation_writer T terminal htN final hregistered
      root previous station hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hstationRank hhead)
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root .fan writer.source := by
    rw [hsource]
    exact ⟨rfl, hpass⟩
  let recipe : Recipe code hcode hseed (.dispatch root .fan) need :=
    .dispatchPrevious root .fan need writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

/-- Every actual indexed later-FUP read need, unchanged. -/
theorem fup_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (current : Fin 9)
    (column : Fin (root.fupWord current).bits.length)
    (piece : after.source = .fupStation root current column)
    (nonzero : current.val ≠ 0)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup current))).length)
    (kind : match ((needs hcode hseed (.dispatch root (.fup current))).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  exact fup_read_mem_cover T c hc reg edgeData after registered
    root current column piece nonzero firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

/-- Every actual indexed FAN read need, unchanged. -/
theorem fan_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : match ((needs hcode hseed (.dispatch root .fan)).get i).kind with
      | .read _ _ => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  exact fan_read_mem_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex _ (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

#check @fup_read_branch
#check @fan_read_branch
#print axioms fupZeroSegment_completed_prefix
#print axioms fupPrefix_last_station
#print axioms fupStation_earlier_column
#print axioms fupHead_completed_station
#print axioms fupStation_prior_writer
#print axioms completed_fupStation_writer
#print axioms fup_read_mem_cover
#print axioms fan_read_mem_cover
#print axioms fup_read_branch
#print axioms fan_read_branch

end
end Tile.Construction.Passes.Fup.FanReadCover

