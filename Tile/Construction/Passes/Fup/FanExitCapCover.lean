/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Verified by the designated CHECK. Source-derived delta from an earlier draft: result
c90cd63230abb3df7e849e5f428a060e980a39b9. Reuses accepted canonical prerequisite; original embedded
copy is archived, not duplicated. -/
import Tile.Construction.Passes.Fup.FanStopCover

set_option autoImplicit false

/-
Verified by the designated CHECK
Pin: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.

The only table-membership fact consumed is the existing pinned theorem
Tile.Construction.Passes.Fup.SeamTables.exitGuard_placed. No generated table, finite
decision, inventory census, or source-control model is evaluated here.

Canonical prerequisite: imports the accepted checkpoint-21 module instead of duplicating the
aggregate FupFanStopCover.lean (SHA256
10822847939ec972735ee96204d7c2708d98e756c7dc0fa041fe0d367b352621). The frame transports reference
its Tile.Construction.Passes.Fup.HeadStopGeometry declarations. This file has no dependency on an
assumed producer or a completion certificate. The origin arithmetic follows the actual source
Driver.origin_apply definition; the reverse index is derived explicitly.
The designated CHECK verified the public types and standard axiom lists.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanExitCapGeometry

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

/-- Current forward column c is produced by reverse return segment L-1-c. -/
def reverseColumn {length : Nat} (column : Fin length) : Fin length :=
  ⟨length - 1 - column.val, by have bound := column.isLt; omega⟩

theorem reverseColumn_val {length : Nat} (column : Fin length) :
    (reverseColumn column).val = length - 1 - column.val := rfl

theorem reverseColumn_reverse {length : Nat} (column : Fin length) :
    length - 1 - (reverseColumn column).val = column.val := by
  change length - 1 - (length - 1 - column.val) = column.val
  have bound := column.isLt
  omega

/-- Source segment zero is exactly the current column's final-guard branch. -/
theorem reverseColumn_final {length : Nat} (column : Fin length) :
    decide ((reverseColumn column).val = 0) =
      decide (column.val + 1 = length) := by
  have bound := column.isLt
  by_cases last : column.val + 1 = length
  · have zero : (reverseColumn column).val = 0 := by
      change length - 1 - column.val = 0
      omega
    simp [zero, last]
  · have nonzero : (reverseColumn column).val ≠ 0 := by
      change length - 1 - column.val ≠ 0
      omega
    simp [nonzero, last]

theorem fup_length_pos (root : Dispatch.Root) (pass : Fin 9) :
    0 < (root.fupWord pass).bits.length := by
  simp [Dispatch.Root.fupWord, Dispatch.Root.rawPhaseWord]

theorem fan_length_pos (root : Dispatch.Root) :
    0 < root.fanWord.bits.length := by
  simp [Dispatch.Root.fanWord, Dispatch.Root.rawPhaseWord]

/-- The first actual return segment is defined without an external length premise. -/
def zeroSegment (root : Dispatch.Root) (previous : Fin 9) :
    Fin (root.fupWord previous).bits.length :=
  ⟨0, fup_length_pos root previous⟩

/-- Positive-pitch return origin and rebased station origin agree at column c.
The valid-column bound discharges both truncated natural subtractions. -/
theorem route_origin_eq_columnOrigin (pass : Fin 9) (parity : Bool)
    (length column : Nat) (bound : column < length) :
    (Tile.Construction.Passes.Fup.Route.routeDriver pass parity).origin column =
      columnOrigin length column := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply,
          Tile.Construction.Passes.Fup.Route.routeDriver,
      Tile.Construction.Passes.Delay.Driver.driver, Tile.Construction.Passes.Fup.PieceGenerated.pos,
          pos, Matrix.vecHead, Matrix.vecTail] <;> omega

/-- The existing seam theorem's integer triple is the literal next strip guard. -/
theorem exitGuard_shift (final : Bool) :
    Tile.Construction.Passes.Fup.PieceGenerated.cellPos
        (Tile.Construction.Passes.Fup.SeamTables.shiftV (0, 17, 7)
          (Tile.Construction.Passes.Fup.Fup.exitGuardCell final)) =
      Position.translate (pos 0 17 7) (Tile.Construction.Passes.Delay.Driver.exitGuard final) := by
  cases final <;> funext axis <;> fin_cases axis <;>
    simp [Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
        Tile.Construction.Passes.Fup.PieceGenerated.pos,
      Tile.Construction.Passes.Fup.SeamTables.shiftV,
      Tile.Construction.Passes.Fup.Fup.exitGuardCell,
          Tile.Construction.Passes.Delay.Driver.exitGuard,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

private theorem translate_comm (a b p : Position 3) :
    Position.translate a (Position.translate b p) =
      Position.translate b (Position.translate a p) := by
  simp only [Position.translate]
  abel

/-- Literal membership in the actual decoded and label-rendered source segment.
The table's Bool is the source's exact decide(segment.val = 0). -/
theorem fupSegment_shifted_exit_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (segment : Fin (root.fupWord previous).bits.length) :
    Position.translate
        ((Tile.Construction.Passes.Fup.Route.routeDriver previous (root.fupParity previous)).origin
          ((root.fupWord previous).bits.length - 1 - segment.val))
        (Position.translate (pos 0 17 7)
          (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (segment.val = 0)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous segment).moves.map Prod.fst := by
  obtain ⟨entry, member, cell⟩ :=
    Tile.Construction.Passes.Fup.SeamTables.exitGuard_placed previous (root.fupParity previous)
      (decide (segment.val = 0))
  change _ ∈ (Dispatch.fupMoves root.side
      ((Tile.Construction.Passes.Fup.Route.routeDriver previous (root.fupParity previous)).origin
        ((root.fupWord previous).bits.length - 1 - segment.val))
      (Tile.Construction.Passes.Fup.RouteTables.segTable previous (root.fupParity previous)
        (decide (segment.val = 0)))).map Prod.fst
  refine List.mem_map.mpr ⟨
    (Position.translate
      ((Tile.Construction.Passes.Fup.Route.routeDriver previous (root.fupParity previous)).origin
        ((root.fupWord previous).bits.length - 1 - segment.val))
      (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).1,
      Dispatch.fupTile root.side (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry entry).2),
    List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
  change Position.translate _ (Tile.Construction.Passes.Fup.PieceGenerated.cellPos entry.cell) = _
  rw [cell, exitGuard_shift]

/-- Reindex the previous pass's actual segment at the current forward column.
All FUP input lengths, and FAN's input length, are definitionally equal. -/
theorem fupSegment_exit_local_mem (root : Dispatch.Root) (previous : Fin 9)
    (column : Fin (root.fupWord previous).bits.length) :
    Position.translate (pos 0 17 7)
        (Position.translate (columnOrigin (root.fupWord previous).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = (root.fupWord previous).bits.length)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous (reverseColumn column)).moves.map
        Prod.fst := by
  have member := fupSegment_shifted_exit_local_mem root previous (reverseColumn column)
  rw [reverseColumn_reverse, reverseColumn_final,
    route_origin_eq_columnOrigin previous (root.fupParity previous)
      (root.fupWord previous).bits.length column.val column.isLt] at member
  rw [translate_comm]
  exact member

/-- Exact current-strip exit membership in the actual preceding FUP segment. -/
theorem fup_exit_segment_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (column : Fin (root.fupWord current).bits.length) :
    (root.fupFrame current).place
        (Position.translate (columnOrigin (root.fupWord current).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = (root.fupWord current).bits.length)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous (reverseColumn column)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fup_place_from_previous root previous current
      step]
  have member := fupSegment_exit_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- Exact FAN-strip exit membership in the actual FUP-eight segment. -/
theorem fan_exit_segment_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (column : Fin root.fanWord.bits.length) :
    root.fanFrame.place
        (Position.translate (columnOrigin root.fanWord.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = root.fanWord.bits.length)))) ∈
      (Dispatch.SourcePiece.fupSegment root previous (reverseColumn column)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  rw [Tile.Construction.Passes.Fup.HeadStopGeometry.fan_place_from_previous root previous last]
  have member := fupSegment_exit_local_mem root previous column
  have placed := List.mem_map_of_mem (f := (root.fupFrame previous).place) member
  set_option backward.isDefEq.respectTransparency false in
  simpa only [List.map_map, Function.comp_def,
    Dispatch.Root.fupWord, Dispatch.Root.fanWord] using placed

/-- The current FUP cap is the final exit guard, written by actual segment zero. -/
theorem fup_cap_segment_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1) :
    (root.fupFrame current).place
        (Position.translate
          (columnOrigin (root.fupWord current).bits.length
            ((root.fupWord current).bits.length - 1)) (pos 31 1 1)) ∈
      (Dispatch.SourcePiece.fupSegment root previous (zeroSegment root previous)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  have positive := fup_length_pos root current
  let column : Fin (root.fupWord current).bits.length :=
    ⟨(root.fupWord current).bits.length - 1, by omega⟩
  have member := fup_exit_segment_mem root previous current step column
  have segment : reverseColumn column = zeroSegment root previous := by
    apply Fin.ext
    change (root.fupWord current).bits.length - 1 -
      ((root.fupWord current).bits.length - 1) = 0
    exact Nat.sub_self _
  have final : decide (column.val + 1 = (root.fupWord current).bits.length) = true := by
    have last : column.val + 1 = (root.fupWord current).bits.length := by
      dsimp [column]
      omega
    simp [last]
  set_option backward.isDefEq.respectTransparency false in
  simp only [segment, final] at member
  exact member

/-- The FAN cap is the final exit guard, written by actual FUP-eight segment zero. -/
theorem fan_cap_segment_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8) :
    root.fanFrame.place
        (Position.translate
          (columnOrigin root.fanWord.bits.length (root.fanWord.bits.length - 1))
          (pos 31 1 1)) ∈
      (Dispatch.SourcePiece.fupSegment root previous (zeroSegment root previous)).moves.map
        (fun move => (root.fupFrame previous).place move.1) := by
  have positive := fan_length_pos root
  let column : Fin root.fanWord.bits.length :=
    ⟨root.fanWord.bits.length - 1, by omega⟩
  have member := fan_exit_segment_mem root previous last column
  have segment : reverseColumn column = zeroSegment root previous := by
    apply Fin.ext
    change root.fanWord.bits.length - 1 - (root.fanWord.bits.length - 1) = 0
    exact Nat.sub_self _
  have final : decide (column.val + 1 = root.fanWord.bits.length) = true := by
    have lastColumn : column.val + 1 = root.fanWord.bits.length := by
      dsimp [column]
      omega
    simp [lastColumn]
  set_option backward.isDefEq.respectTransparency false in
  simp only [segment, final] at member
  exact member

/-- Every exit/cap member of the unchanged FUP strip has an exact actual
segment witness. The Kind test only selects source-list constructors. -/
theorem fup_exit_cap_segment_mem (root : Dispatch.Root)
    (previous current : Fin 9) (step : current.val = previous.val + 1)
    (need : Need)
    (member : need ∈ strip (root.fupWord current) (root.fupFrame current))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    ∃ segment : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupSegment root previous segment).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact ⟨reverseColumn column, fup_exit_segment_mem root previous current step column⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨zeroSegment root previous, fup_cap_segment_mem root previous current step⟩
    · exact kind.elim
    · exact kind.elim

/-- Every exit/cap member of the unchanged FAN strip has an exact segment
witness in FUP-eight. No FAN run or new producer premise is supplied. -/
theorem fan_exit_cap_segment_mem (root : Dispatch.Root)
    (previous : Fin 9) (last : previous.val = 8)
    (need : Need) (member : need ∈ strip root.fanWord root.fanFrame)
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    ∃ segment : Fin (root.fupWord previous).bits.length,
      need.position ∈
        (Dispatch.SourcePiece.fupSegment root previous segment).moves.map
          (fun move => (root.fupFrame previous).place move.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact ⟨reverseColumn column, fan_exit_segment_mem root previous last column⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨zeroSegment root previous, fan_cap_segment_mem root previous last⟩
    · exact kind.elim
    · exact kind.elim

end
end Tile.Construction.Passes.Fup.FanExitCapGeometry

/-
Verified by the designated CHECK
Actual completed FUP segments from a registered head, using literal Tower
predecessors. Original source pin 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
No builds, Lean, or axiom-output collection.
-/

set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fupHead_join_segment {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (join : Dispatch.PieceJoin source (.fupHead root pass)) :
    ∃ segment : Fin (root.fupWord pass).bits.length,
      source = .fupSegment root pass segment ∧
      segment.val + 1 = (root.fupWord pass).bits.length := by
  cases join with
  | fupHead root pass segment last => exact ⟨segment, rfl, last⟩

theorem fupSegment_join_previous {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (positive : 0 < segment.val)
    (join : Dispatch.PieceJoin source (.fupSegment root pass segment)) :
    ∃ previous : Fin (root.fupWord pass).bits.length,
      source = .fupSegment root pass previous ∧ segment.val = previous.val + 1 := by
  cases join with
  | fupFirstSegment root pass segment first => omega
  | fupSegment root pass previous current step => exact ⟨previous, rfl, step⟩

theorem fupHead_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (piece : after.source = .fupHead root pass)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupHead root pass ∨
      ∃ segment : Fin (root.fupWord pass).bits.length,
        before.source = .fupSegment root pass segment ∧
        before.index.val + 1 = before.source.moves.length ∧
        segment.val + 1 = (root.fupWord pass).bits.length := by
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
    obtain ⟨segment, hsource, hlast⟩ := fupHead_join_segment root pass join
    exact Or.inr ⟨segment, hsource, last, hlast⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupSegment_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length) (positive : 0 < segment.val)
    (piece : after.source = .fupSegment root pass segment)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fupSegment root pass segment ∨
      ∃ previous : Fin (root.fupWord pass).bits.length,
        before.source = .fupSegment root pass previous ∧
        before.index.val + 1 = before.source.moves.length ∧
        segment.val = previous.val + 1 := by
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
    obtain ⟨previous, hsource, hstep⟩ :=
      fupSegment_join_previous root pass segment positive join
    exact Or.inr ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An actual registered head has an earlier actual completed last segment.
No completion or presence premise for that segment is assumed. -/
theorem fupHead_last_segment {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9), final.source = .fupHead root pass →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence) (segment : Fin (root.fupWord pass).bits.length),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupSegment root pass segment ∧
          before.index.val + 1 = before.source.moves.length ∧
          segment.val + 1 = (root.fupWord pass).bits.length := by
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
        rcases fupHead_predecessor root pass hpiece successor with same | previous
        · obtain ⟨a, ha, writer, segment, hlt, hreg, hsource, hlast, hsegment⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass same
          exact ⟨a, ha, writer, segment, lt_trans hlt hp, hreg, hsource, hlast, hsegment⟩
        · obtain ⟨segment, hsource, hlast, hsegment⟩ := previous
          exact ⟨parent, hpN, before, segment, hp, hparent, hsource, hlast, hsegment⟩

/-- Every strictly earlier segment index has an actual completed ancestor.
Serial edges preserve the current segment; segment joins supply completion. -/
theorem fupSegment_earlier_segment {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (segment target : Fin (root.fupWord pass).bits.length),
        final.source = .fupSegment root pass segment → target.val < segment.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fupSegment root pass target ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass segment target hpiece htarget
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
        rcases fupSegment_predecessor root pass segment (by omega) hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass segment target same htarget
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

/-- Every segment of the actual previous pass is registered and completed
strictly before its registered head. This is the geometry-facing producer. -/
theorem fupHead_completed_segment {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9) (piece : final.source = .fupHead root pass)
    (target : Fin (root.fupWord pass).bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (before : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch before ∧
      before.source = .fupSegment root pass target ∧
      before.index.val + 1 = before.source.moves.length := by
  obtain ⟨last, hlastN, lastSource, segment, hlastRank, hlastReg,
      hlastPiece, hlastSlot, hlastColumn⟩ :=
    fupHead_last_segment T (history.rank terminal) terminal ht rfl final registered
      root pass piece
  by_cases equal : target.val = segment.val
  · have indexEqual : target = segment := Fin.ext equal
    subst target
    exact ⟨last, hlastN, lastSource, hlastRank, hlastReg, hlastPiece, hlastSlot⟩
  · have targetBefore : target.val < segment.val := by
      have targetBound := target.isLt
      omega
    obtain ⟨a, ha, before, hlt, hreg, hsource, hslot⟩ :=
      fupSegment_earlier_segment T (history.rank last) last hlastN rfl lastSource hlastReg
        root pass segment target hlastPiece targetBefore
    exact ⟨a, ha, before, lt_trans hlt hlastRank, hreg, hsource, hslot⟩

end
end Tile.Construction.Passes.Fup.FanExitCapCover

/-
Verified by the designated CHECK
Literal same-FUP-segment writers. The physical-prefix descent follows the
accepted cp06 completed-return proof pattern, via the frozen cp21 head
proof, specialized here to each exact actual fupSegment source constructor. No CBP writer proof is
claimed anew. Original pin: 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
No builds, Lean, or axiom-output collection.
-/

set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanExitCapCover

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

/-- A nonempty prior within a FUP segment can only descend through a serial
edge in that exact same source. Pending refinements only target CBP stations. -/
theorem fupSegment_prior_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length)
    (piece : after.source = .fupSegment root pass segment)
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

/-- Literal earlier writer in the exact registered FUP segment, obtained by
strong rank descent through existing Tower EdgeData and dispatch_prior_step. -/
theorem fupSegment_prior_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (pass : Fin 9)
        (segment : Fin (root.fupWord pass).bits.length),
        final.source = .fupSegment root pass segment →
        ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
            (hseed := hseed) final).prior,
          ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
            (writer : Dispatch.Occurrence),
            history.rank a < history.rank terminal ∧
            (T.1 a ha).source = .dispatch writer ∧
            writer.source = .fupSegment root pass segment ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root pass segment hpiece q hq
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
        have hsame := fupSegment_prior_source root pass segment hpiece q hq successor
        have hbefore := hsame.trans hpiece
        rcases dispatch_prior_step successor hq with hprior | hsite
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hposition⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root pass segment hbefore q hprior
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hposition⟩
        · exact ⟨parent, hpN, before, hp, hparent, hbefore, hsite.symm⟩

/-- Every listed cell of the actual completed segment has a registered writer
in that same segment no later than its terminal. No assumed presence is used
by the final entry adapters: their listed-cell proof comes from the source. -/
theorem completed_fupSegment_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (pass : Fin 9)
    (segment : Fin (root.fupWord pass).bits.length)
    (piece : final.source = .fupSegment root pass segment)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = .fupSegment root pass segment ∧ writer.position = q := by
  have hprefix : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt hprefix with hprior | hcurrent
  · obtain ⟨a, ha, writer, hlt, hreg, hsource, hsite⟩ :=
      fupSegment_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root pass segment piece q hprior
    exact ⟨a, ha, writer, hlt.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, piece, hcurrent.symm⟩

end
end Tile.Construction.Passes.Fup.FanExitCapCover

/-
Verified by the designated CHECK
Later-FUP/FAN exit-and-cap assembly. This fragment follows the byte-exact
frozen cp21 prerequisite and the new geometry/segment-writer declarations.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fup.FanExitCapCover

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

theorem fup_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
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
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current)) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hstep⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fup_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered
      root current column piece nonzero firstColumn firstIndex
  have inStrip : need ∈ strip (root.fupWord current) (root.fupFrame current) := by
    simpa only [needs] using member
  obtain ⟨segment, atSegment⟩ :=
    Tile.Construction.Passes.Fup.FanExitCapGeometry.fup_exit_cap_segment_mem
      root previous current hstep need inStrip kind
  obtain ⟨terminal, htN, final, hsegmentRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_segment T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece segment
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atSegment
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupSegment_writer T terminal htN final hregistered
      root previous segment hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hsegmentRank hhead)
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

theorem fan_exit_cap_mem_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (need : Need) (member : need ∈ needs hcode hseed (.dispatch root .fan))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan) need) := by
  obtain ⟨head, hhead, headSource, previous, hheadReg, hheadPiece, hheadLast, hpass⟩ :=
    Tile.Construction.Passes.Fup.FanStopCover.fan_completed_head_predecessor
      (prevOf T c hc) reg edgeData after registered root column piece firstColumn firstIndex
  have inStrip : need ∈ strip root.fanWord root.fanFrame := by
    simpa only [needs] using member
  obtain ⟨segment, atSegment⟩ :=
    Tile.Construction.Passes.Fup.FanExitCapGeometry.fan_exit_cap_segment_mem
      root previous hpass need inStrip kind
  obtain ⟨terminal, htN, final, hsegmentRank, hregistered, hpiece, hlast⟩ :=
    fupHead_completed_segment T head (hc ▸ hhead) headSource hheadReg
      root previous hheadPiece segment
  have listed : need.position ∈ final.source.moves.map (fun m => final.frame.place m.1) := by
    change need.position ∈ final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact atSegment
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    completed_fupSegment_writer T terminal htN final hregistered
      root previous segment hpiece hlast need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt hle (lt_trans hsegmentRank hhead)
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

/-- Every actual indexed later-FUP exit/cap need, unchanged. -/
theorem fup_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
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
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup current))
      ((needs hcode hseed (.dispatch root (.fup current))).get i)) := by
  exact fup_exit_cap_mem_cover T c hc reg edgeData after registered
    root current column piece nonzero firstColumn firstIndex _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

/-- Every actual indexed FAN exit/cap need, unchanged. -/
theorem fan_exit_cap_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length)
    (piece : after.source = .fanStation root column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root .fan)).length)
    (kind : match ((needs hcode hseed (.dispatch root .fan)).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root .fan)
      ((needs hcode hseed (.dispatch root .fan)).get i)) := by
  exact fan_exit_cap_mem_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex _ (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

#print axioms fupHead_completed_segment
#print axioms fupSegment_prior_writer
#print axioms completed_fupSegment_writer
#print axioms fup_exit_cap_mem_cover
#print axioms fan_exit_cap_mem_cover
#check @fup_exit_cap_branch
#print axioms fup_exit_cap_branch
#check @fan_exit_cap_branch
#print axioms fan_exit_cap_branch

end
end Tile.Construction.Passes.Fup.FanExitCapCover
