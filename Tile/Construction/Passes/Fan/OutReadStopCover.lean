/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fan.OutgoingExitCapCover
import Tile.Construction.Passes.Delay.FinalCells
import Tile.Construction.Passes.Out.OutgoingStripCover

/-!
# FAN → OUT: the read and stop needs of a bay strip

The OUT strip of bay `k` (word `root.bayWord k fork`, frame `root.bayFrame k`) is written by
the completed FAN pass of the same root:

* read `c`: the store cell `(2, 17 | 19, bayZ k)` of FAN station `c` for the bay bit of the FAN
  output triple (bay 0 on the north-shifted store terminal, bays 1 and 2 on the excursion
  corners), `store_bay_mem`;
* stop: the head corner `(-1, 25, bayZ k + 4)`, written by the FAN head before the bay's fork.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutReadStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)

/-- Bay 0: the north-shifted end of the store terminal. -/
theorem store_zero_mem (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    pos 2 (Tile.Construction.Passes.Fan.StructuralExcursion.storedY
        (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0 ∈
      (Tile.Construction.Passes.Fan.Station.nativeStorePiece p s b).map Prod.fst := by
  have hraw : pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
      (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0 ∈
      (Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece p s b).map Prod.fst := by
    unfold Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece
    simp only [List.map_append, List.mem_append]
    right
    cases p <;> simp [Tile.Construction.Passes.Fan.StructuralStore.evenTerminal,
        Tile.Construction.Passes.Fan.StructuralStore.oddTerminal]
  obtain ⟨⟨q, t⟩, hmem, hq⟩ := List.mem_map.mp hraw
  simp only at hq
  subst hq
  rw [List.mem_map]
  refine ⟨(Tile.Construction.Passes.Fan.Station.northShift
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1)
      (pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0),
    Tile.Construction.Passes.Fan.Station.changedStoreTile p s b
      (pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0) t), ?_, ?_⟩
  · unfold Tile.Construction.Passes.Fan.Station.nativeStorePiece
    refine List.mem_flatMap.mpr ⟨_, hmem, ?_⟩
    dsimp only
    split_ifs <;> simp
  · cases (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1 <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Passes.Fan.Station.northShift,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY,
        Tile.Construction.Passes.Fan.StructuralExcursion.storedY, pos]

theorem excursion_mem (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) (q : Pt)
    (h : q ∈ Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints w) (p : Bool)
        (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool) (hw : Tile.Construction.Passes.Fan.StructuralMachine.output s b = w) :
    pos q.1 q.2.1 q.2.2 ∈ (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s
        b).map Prod.fst := by
  subst hw
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece
  rw [List.map_map, List.mem_map]
  refine ⟨i, List.mem_finRange _, ?_⟩
  simp only [Function.comp_apply, Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint]
  rw [← hi]
  rfl

/-- Bays 1 and 2: the excursion's store corners. -/
theorem store_one_mem (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ((2 : Int), Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.1, (-21 : Int)) ∈
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints w := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints
  exact Tile.Construction.Passes.Delay.FinalCells.seg_mem _ 3
      (2, Tile.Construction.Passes.Fan.StructuralExcursion.approachY w.2.1, -21)
    (2, Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.1, -21) rfl rfl _
    (Tile.Construction.Passes.Delay.FinalCells.y_mem _ _ _ _ _ (by
      cases w.2.1 <;> simp [Tile.Construction.Passes.Fan.StructuralExcursion.approachY,
          Tile.Construction.Passes.Fan.StructuralExcursion.storedY]))

theorem store_two_mem (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ((2 : Int), Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.2, (-42 : Int)) ∈
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints w := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints
  exact Tile.Construction.Passes.Delay.FinalCells.seg_mem _ 7
      (2, Tile.Construction.Passes.Fan.StructuralExcursion.approachY w.2.2, -42)
    (2, Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.2, -42) rfl rfl _
    (Tile.Construction.Passes.Delay.FinalCells.y_mem _ _ _ _ _ (by
      cases w.2.2 <;> simp [Tile.Construction.Passes.Fan.StructuralExcursion.approachY,
          Tile.Construction.Passes.Fan.StructuralExcursion.storedY]))

/-- **FAN station store cells.** Every bay's output bit is stored by the station. -/
theorem store_bay_mem (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (k : Fin 3) :
    pos 2 (Tile.Construction.Passes.Fan.StructuralExcursion.storedY
        (Tile.Construction.Passes.Fan.StructuralWord.bayBit k
            (Tile.Construction.Passes.Fan.StructuralMachine.output s b)))
            (Tile.Construction.Passes.Fan.Core.bayZ k) ∈
      (Tile.Construction.Passes.Fan.Station.stationPiece p s b).map Prod.fst := by
  unfold Tile.Construction.Passes.Fan.Station.stationPiece
      Tile.Construction.Passes.Fan.Station.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left
  fin_cases k
  · left; left; right
    simpa [Tile.Construction.Passes.Fan.StructuralWord.bayBit,
        Tile.Construction.Passes.Fan.Core.bayZ] using store_zero_mem p s b
  · left; right
    have h :=
        excursion_mem _ _ (store_one_mem (Tile.Construction.Passes.Fan.StructuralMachine.output s
        b)) p s b rfl
    simpa [Tile.Construction.Passes.Fan.StructuralWord.bayBit,
        Tile.Construction.Passes.Fan.Core.bayZ] using h
  · left; right
    have h :=
        excursion_mem _ _ (store_two_mem (Tile.Construction.Passes.Fan.StructuralMachine.output s
        b)) p s b rfl
    simpa [Tile.Construction.Passes.Fan.StructuralWord.bayBit,
        Tile.Construction.Passes.Fan.Core.bayZ] using h

/-- The FAN output at a column is the transition output at that column's state. -/
theorem fanRun_getElem (s : Tile.Construction.Passes.Fan.Core.State) (w : List Bool) (c : Nat)
    (hc : c < w.length) :
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1[c]? =
      some (Tile.Construction.Passes.Fan.StructuralMachine.output
          (Tile.Construction.Passes.Fan.StructuralWord.fanRun s (w.take c)).2 (w[c]'hc)) := by
  have e : w = w.take c ++ (w[c]'hc) :: w.drop (c + 1) := by
    conv_lhs => rw [← List.take_append_drop c w]
    rw [List.drop_eq_getElem_cons hc]
  conv_lhs => rw [e]
  rw [Tile.Construction.Passes.Fan.StructuralWord.fanRun_append]
  have hl : (Tile.Construction.Passes.Fan.StructuralWord.fanRun s (w.take c)).1.length = c := by
    rw [Tile.Construction.Passes.Fan.OutgoingCoordinates.fanRun_length, List.length_take]; omega
  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

/-- Each bay stop corner precedes that bay's fork on the FAN head. -/
def stopIndex (k : Fin 3) : Nat := if k.val = 0 then 33 else if k.val = 1 then 76 else 119

theorem stop_before_fork :
    ∀ (i : Fin (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length) (k : Fin 3),
      Tile.Construction.Passes.Fan.Route.forkBay (-1)
        (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
            (-1)) i) = some k →
      stopIndex k < i.val := by
  decide +kernel

theorem stop_point :
    ∀ k : Fin 3, (Tile.Construction.Passes.Fan.Route.headPoints (-1))[stopIndex k]? =
      some (-1, 25, Tile.Construction.Passes.Fan.Core.bayZ k + 4) := by
  decide +kernel

section Actual

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Fan.OutgoingExitCapCover
open Tile.Construction.Passes.Fan.OutgoingCoordinates

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fanReset_join_station {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (join : Dispatch.PieceJoin source (.fanReset root live)) :
    ∃ column : Fin root.fanWord.bits.length,
      source = .fanStation root column ∧ column.val + 1 = root.fanWord.bits.length := by
  cases join with
  | fanReset _ c last _ => exact ⟨c, rfl, last⟩

theorem fanStation_join_previous {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length) (positive : 0 < column.val)
    (join : Dispatch.PieceJoin source (.fanStation root column)) :
    ∃ previous : Fin root.fanWord.bits.length,
      source = .fanStation root previous ∧ column.val = previous.val + 1 := by
  cases join with
  | fupFan _ _ _ _ first => omega
  | fanNext _ previous _ step => exact ⟨previous, rfl, step⟩

theorem fanReset_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : after.source = .fanReset root live)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanReset root live ∨
      ∃ column : Fin root.fanWord.bits.length,
        before.source = .fanStation root column ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val + 1 = root.fanWord.bits.length := by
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
    obtain ⟨column, hsource, hcolumn⟩ := fanReset_join_station root live join
    exact Or.inr ⟨column, hsource, last, hcolumn⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fanStation_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length) (positive : 0 < column.val)
    (piece : after.source = .fanStation root column)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanStation root column ∨
      ∃ previous : Fin root.fanWord.bits.length,
        before.source = .fanStation root previous ∧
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
    obtain ⟨previous, hsource, hstep⟩ := fanStation_join_previous root column positive join
    exact Or.inr ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The actual reset descends to the completed last FAN station. -/
theorem fanReset_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (live : root.fanFinalState = .done),
        final.source = .fanReset root live →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence) (column : Fin root.fanWord.bits.length),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fanStation root column ∧
          before.index.val + 1 = before.source.moves.length ∧
          column.val + 1 = root.fanWord.bits.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root live hpiece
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
        rcases fanReset_predecessor root live hpiece successor with same | previous
        · obtain ⟨a, ha, writer, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent root live same
          exact ⟨a, ha, writer, column, lt_trans hlt hp, hreg, hsource, hlast, hcolumn⟩
        · obtain ⟨column, hsource, hlast, hcolumn⟩ := previous
          exact ⟨parent, hpN, before, column, hp, hparent, hsource, hlast, hcolumn⟩

/-- Every strictly earlier FAN column has an actual completed ancestor. -/
theorem fanStation_earlier_column {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (column target : Fin root.fanWord.bits.length),
        final.source = .fanStation root column → target.val < column.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fanStation root target ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root column target hpiece htarget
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
        rcases fanStation_predecessor root column (by omega) hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root column target same htarget
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨previous, hsource, hlast, hstep⟩ := previous
          by_cases equal : target.val = previous.val
          · have indexEqual : target = previous := Fin.ext equal
            subst target
            exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩
          · have targetBefore : target.val < previous.val := by omega
            obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root previous target hsource targetBefore
            exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- Every FAN column of an actual reset is an actual completed station before it. -/
theorem fanReset_completed_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : final.source = .fanReset root live) (target : Fin root.fanWord.bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (before : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch before ∧
      before.source = .fanStation root target ∧
      before.index.val + 1 = before.source.moves.length := by
  obtain ⟨a, ha, before, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
    fanReset_last_station T _ terminal ht rfl final registered root live piece
  by_cases equal : target.val = column.val
  · have e : target = column := Fin.ext equal
    subst e
    exact ⟨a, ha, before, hlt, hreg, hsource, hlast⟩
  · obtain ⟨a', ha', before', hlt', hreg', hsource', hlast'⟩ :=
      fanStation_earlier_column T _ a ha rfl before hreg root column target hsource
        (by have := target.isLt; omega)
    exact ⟨a', ha', before', lt_trans hlt' hlt, hreg', hsource', hlast'⟩

/-- The FAN recipe from an actual earlier same-root writer at the need site. -/
theorem fan_cover_of_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (after : Occurrence) (g : history.NonseedOccurrence)
    (hg : history.rank g < history.rank c) (gate : Dispatch.Occurrence)
    (gateRegistered : (prevOf T c hc g hg).source = .dispatch gate)
    (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3)
    (gateSource : gate.source = .fanGate root live bay)
    (word : after.source.context.word = root.bayWord bay gate.parent)
    (runKind : after.source.context.kind = .out root.side (!root.fanParity))
    (frame : after.frame = root.bayFrame bay)
    (need : Need) (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (writer : Dispatch.Occurrence)
    (writerReg : (prevOf T c hc a ha).source = .dispatch writer)
    (allowed : FanWriter root writer.source) (site : writer.position = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame) need) := by
  let recipe : Recipe code hcode hseed (.outgoing after.source.context after.frame) need :=
    .fanOutgoing after.source.context after.frame need gate writer root live bay
      gateSource word runKind frame allowed site
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source equal
    change some (AuthSource.dispatch writer) = some source at equal
    cases equal
    exact ⟨a, ha, writerReg⟩
  · intro source member
    change source ∈ [AuthSource.dispatch gate] at member
    simp only [List.mem_singleton] at member
    subst source
    exact ⟨g, hg, gateRegistered⟩

/-- **FAN → OUT read, stop, exit and cap.** -/
theorem fan_nonparent_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (after : Occurrence) (g : history.NonseedOccurrence)
    (hg : history.rank g < history.rank c) (gate : Dispatch.Occurrence)
    (gateRegistered : (prevOf T c hc g hg).source = .dispatch gate)
    (successor : Dispatch.OutgoingSuccessor gate after)
    (need : Need)
    (member : need ∈ needs hcode hseed (.outgoing after.source.context after.frame))
    (notParent : need.kind ≠ .parent) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame) need) := by
  obtain ⟨root, live, bay, gateSource, word, runKind, frame⟩ :=
    fan_outgoing_join_data successor
  have hgN : history.rank g < N := hc ▸ hg
  have gateReg : (T.1 g hgN).source = .dispatch gate := gateRegistered
  obtain ⟨h, hh, head, headBefore, headReg, headSource, parentRef, i, hi, fork⟩ :=
    actual_fanGate_head T g hgN gate gateReg root live bay gateSource
  obtain ⟨r, hr, reset, resetBefore, resetReg, resetSource, last⟩ :=
    actual_fanHead_completed_reset T (history.rank h) h hh rfl head headReg
      root live headSource
  have inStrip : need ∈ strip (root.bayWord bay gate.parent) (root.bayFrame bay) := by
    have original : need ∈ strip after.source.context.word after.frame := by
      simpa only [needs] using member
    rw [word, frame] at original
    exact original
  have cover := fan_cover_of_writer T c hc after g hg gate gateRegistered root live bay
    gateSource word runKind frame need
  rcases Tile.Construction.Passes.Out.OutgoingStripCover.strip_cases _ _ inStrip with
    ⟨column, hneed | hneed⟩ | hneed | hneed | hneed
  · -- read: the store cell of the completed FAN station of that column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc' : cv < root.fanWord.bits.length := by
      rw [← hcv, ← bayWord_length root bay gate.parent]; exact column.isLt
    obtain ⟨s, hs, station, stationBefore, stationReg, stationSource, stationLast⟩ :=
      fanReset_completed_station T r hr reset resetReg root live resetSource ⟨cv, hc'⟩
    have hbit : (root.bayWord bay gate.parent).bits.get column =
        Tile.Construction.Passes.Fan.StructuralWord.bayBit bay
            (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
          (root.fanWord.bits[cv]'hc')) := by
      have e := fanRun_getElem Tile.Construction.Passes.Fan.StructuralWord.fanInit root.fanWord.bits
          cv hc'
      have e2 : ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
          root.fanWord.bits).1)[column.val]? =
              some (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
          (root.fanWord.bits[cv]'hc')) := by rw [hcv]; exact e
      have e3 : ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
          root.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit
              bay))[column.val]? =
          some (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay
              (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
            (root.fanWord.bits[cv]'hc'))) := by
        rw [List.getElem?_map, e2]; rfl
      simp only [List.get_eq_getElem, Dispatch.Root.bayWord, WordVersion.write]
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans e3)
    obtain ⟨m0, hm0, hm0eq⟩ := List.mem_map.mp (store_bay_mem root.fanParity (root.fanStateAt cv)
      (root.fanWord.bits[cv]'hc') bay)
    have listed : need.position ∈ station.source.moves.map (fun m => station.frame.place m.1) := by
      change need.position ∈ station.source.moves.map (fun m => station.source.frame.place m.1)
      rw [stationSource]
      refine List.mem_map.mpr ⟨(Position.translate (stationOrigin
        (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity) root.fanWord.bits.length cv)
            m0.1,
        Dispatch.fanTile root.side m0.2), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨m0, hm0, rfl⟩
      · rw [hneed]
        change root.fanFrame.place _ = (root.fanFrame.shift
            (pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))).place _
        rw [Tile.Construction.Tower.PredCell.shift_place, hbit, hm0eq, hcv, bayWord_length,
          Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl hc', columnOrigin_eq _ _ hc']
        congr 1
        cases (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay
            (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
          (root.fanWord.bits[cv]'hc'))) <;> funext axis <;> fin_cases axis <;>
          simp [Position.translate, pos, Tile.Construction.Passes.Fan.StructuralExcursion.storedY,
            Tile.Construction.Passes.Delay.Driver.readGuard] <;> omega
    have allowed : FanWriter root station.source := by rw [stationSource]; rfl
    obtain ⟨a, haN, writer, noLater, writerReg, writerSource, writerSite⟩ :=
      completed_fan_writer T s hs station stationReg root allowed stationLast need.position listed
    have ha : history.rank a < history.rank c :=
      lt_of_le_of_lt noLater (lt_trans stationBefore (lt_trans resetBefore
          (lt_trans headBefore hg)))
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · -- exit: the completed reset
    have kind : match need.kind with | .exit _ _ | .cap => True | _ => False := by
      rw [hneed]; trivial
    have resetMember :=
        Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_exit_cap_reset_member root live bay
      gate.parent need inStrip kind
    have listed : need.position ∈ reset.source.moves.map (fun m => reset.frame.place m.1) := by
      change need.position ∈ reset.source.moves.map (fun m => reset.source.frame.place m.1)
      rw [resetSource]
      exact resetMember
    have allowed : FanWriter root reset.source := by rw [resetSource]; rfl
    obtain ⟨a, haN, writer, noLater, writerReg, writerSource, writerSite⟩ :=
      completed_fan_writer T r hr reset resetReg root allowed last need.position listed
    have ha : history.rank a < history.rank c :=
      lt_of_le_of_lt noLater (lt_trans resetBefore (lt_trans headBefore hg))
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · -- cap: the completed reset
    have kind : match need.kind with | .exit _ _ | .cap => True | _ => False := by
      rw [hneed]; trivial
    have resetMember :=
        Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_exit_cap_reset_member root live bay
      gate.parent need inStrip kind
    have listed : need.position ∈ reset.source.moves.map (fun m => reset.frame.place m.1) := by
      change need.position ∈ reset.source.moves.map (fun m => reset.source.frame.place m.1)
      rw [resetSource]
      exact resetMember
    have allowed : FanWriter root reset.source := by rw [resetSource]; rfl
    obtain ⟨a, haN, writer, noLater, writerReg, writerSource, writerSite⟩ :=
      completed_fan_writer T r hr reset resetReg root allowed last need.position listed
    have ha : history.rank a < history.rank c :=
      lt_of_le_of_lt noLater (lt_trans resetBefore (lt_trans headBefore hg))
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · -- stop: the head corner before the bay's fork
    have hlt := stop_before_fork i bay fork
    have hpt := stop_point bay
    have hl2 : stopIndex bay < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length := by
      have := i.isLt; omega
    have hpt' : (Tile.Construction.Passes.Fan.Route.headPoints (-1))[stopIndex bay]'hl2 =
        (-1, 25, Tile.Construction.Passes.Fan.Core.bayZ bay + 4) := by
      rw [List.getElem?_eq_getElem hl2] at hpt
      exact Option.some.inj hpt
    have hL : head.source.moves = Dispatch.fanHead root.side root.fanParity := by
      rw [headSource]; rfl
    have prior : need.position ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
        (hseed := hseed) head).prior := by
      change need.position ∈ (head.source.moves.take head.index.val).map
        (fun m => head.frame.place m.1)
      generalize hk : head.index.val = k
      rw [hi] at hk
      subst hk
      rw [hL]
      have hj : stopIndex bay <
          ((Dispatch.fanHead root.side root.fanParity).take i.val).length := by
        simp only [Dispatch.fanHead, List.length_take, List.length_map, List.length_finRange]
        omega
      refine List.mem_map.mpr ⟨_, List.getElem_mem hj, ?_⟩
      rw [hneed]
      change head.source.frame.place _ = _
      rw [headSource, bay_stop_coordinate]
      change root.fanFrame.place _ = root.fanFrame.place _
      congr 1
      simp only [List.getElem_take, Dispatch.fanHead, List.getElem_map, List.getElem_finRange,
        Tile.Construction.Passes.Fan.Route.point, Fin.getElem_fin]
      first
        | (rw [hpt']; rfl)
        | (simp only [Fin.val_cast] ; rw [hpt']; rfl)
        | (simp [hpt'])
        | fail "G"
    have allowed : FanWriter root head.source := by rw [headSource]; rfl
    obtain ⟨a, haN, writer, earlier, writerReg, writerSource, writerSite⟩ :=
      fan_prior_writer T (history.rank h) h hh rfl head headReg root allowed need.position prior
    have ha : history.rank a < history.rank c := lt_trans earlier (lt_trans headBefore hg)
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · exact (notParent (by rw [hneed])).elim

end Actual

#print axioms store_zero_mem
#print axioms excursion_mem
#print axioms store_one_mem
#print axioms store_two_mem
#print axioms store_bay_mem
#print axioms fanRun_getElem
#print axioms stop_before_fork
#print axioms stop_point
#print axioms fanReset_last_station
#print axioms fanStation_earlier_column
#print axioms fanReset_completed_station
#print axioms fan_cover_of_writer
#print axioms fan_nonparent_cover

end Tile.Construction.Passes.Fan.OutReadStopCover
