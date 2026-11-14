/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual FAN-to-OUT exit/cap material from an earlier draft: checkpoint31, original source
c8714121b7f525de8edd1a97c87135ba2128825c8021f8fe0bff0e92facb69e1
published at f9c6641089e8c57b5620a5bc6104104895517c8a.
Verified by the designated CHECK: EXIT0/errors0/sorry0,8.67s; both original
public types and all29 complete allowed axiom lists inspected.
All34 original statement headers are retained. Two pure helpers reuse
accepted APIs; two dependent source/index elaborations are repaired.
The exact ordinary-outgoing predecessor disjunct remains unresolved;
this covers actual FAN-generated OUT exit/cap needs only, with their
original index and actual whole-source writer and gate receipts.
-/
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarBirthStep
import Tile.Section4.Round3.R5StarBlockedOccupied
import Tile.Section4.Round3.R5StarPredCell
import Tile.Section4.Round3.R5StarOutgoingEnvelope
import Tile.Section4.Round3.R5StarPhaseZeroReturnCover



set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFanOutgoingExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos)
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingSource R5StarBlockedOccupied

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The exact root, live proof, bay, word, run kind and frame come from
the actual Dispatch.OutgoingJoin. No arbitrary bay can be substituted. -/
theorem fan_outgoing_join_data {gate : Dispatch.Occurrence} {after : Occurrence}
    (edge : Dispatch.OutgoingSuccessor gate after) :
    ∃ (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3),
      gate.source = .fanGate root live bay ∧
      after.source.context.word = root.bayWord bay gate.parent ∧
      after.source.context.kind = .out root.side (!root.fanParity) ∧
      after.frame = root.bayFrame bay := by
  have join := edge.graph
  unfold Dispatch.OutgoingJoin at join
  split at join
  next root live bay word side odd column trace parentSource childSource =>
    obtain ⟨wordEq, sideEq, oddEq, _, _, frameEq, _, _⟩ := join
    refine ⟨root, live, bay, parentSource, ?_, ?_, frameEq⟩
    · rw [childSource]
      exact wordEq
    · rw [childSource]
      change RunKind.out side odd = _
      rw [sideEq, oddEq]
  · exact join.elim

/-- The fanGate list is a singleton, so there is no serial gate ancestry. -/
theorem fanGate_index_zero (gate : Dispatch.Occurrence) (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3)
    (piece : gate.source = .fanGate root live bay) : gate.index.val = 0 := by
  have length : gate.source.moves.length = 1 := by
    rw [piece]
    rfl
  have bound := gate.index.isLt
  omega

/-- A literal FAN gate has exactly the corresponding interior trunk fork
as source predecessor. This does not say that the entire head completed. -/
theorem fanGate_predecessor {before gate : Dispatch.Occurrence}
    (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3)
    (piece : gate.source = .fanGate root live bay)
    (edge : Dispatch.SourceSuccessor before gate) :
    before.source = .fanHead root live ∧
      ∃ i : Fin (FanStructuralRoute.headPoints (-1)).length,
        before.index.val = i.val ∧
        FanStructuralRoute.forkBay (-1)
          (FanStructuralRoute.point (FanStructuralRoute.headPoints (-1)) i) = some bay := by
  have first := fanGate_index_zero gate root live bay piece
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first', choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    have noJoin : ∀ source : Dispatch.SourcePiece,
        ¬ Dispatch.PieceJoin source (.fanGate root live bay) := by
      intro source impossible
      cases impossible
    exact (noJoin before.source join).elim
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive actualBay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
      obtain ⟨sameRoot, _, i, index, fork⟩ := branch
      subst old
      exact ⟨parentSource, i, index, fork⟩
    · exact branch.elim

/-- The only whole-piece source seam into a FAN head is its own reset. -/
theorem fanHead_join_reset {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (join : Dispatch.PieceJoin source (.fanHead root live)) :
    source = .fanReset root live := by
  cases join
  rfl

/-- A FAN head occurrence is either serial within the same head, or has
the completed same-root reset as predecessor. -/
theorem fanHead_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : after.source = .fanHead root live)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanHead root live ∨
      before.source = .fanReset root live ∧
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
    exact Or.inr ⟨fanHead_join_reset root live join, last⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Current EdgeData yields its literal earlier source edge. The right
alternative is the FAN-to-OUT case; the left remains out of this scope. -/
theorem outgoing_actual_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Occurrence) (registered : reg.source = .outgoing after) :
    (∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
        (before : Occurrence),
      (prev a ha).source = .outgoing before ∧ SourceSuccessor before after) ∨
    (∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
        (gate : Dispatch.Occurrence),
      (prev a ha).source = .dispatch gate ∧ Dispatch.OutgoingSuccessor gate after) := by
  cases href : (raw.parent c).atom.ref with
  | seed p =>
    have initial := edgeData.2.1 p href
    rw [registered] at initial
    exact (initial : False).elim
  | birth rank =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    generalize hparent : (prev parent hp).source = parentSource at edge
    cases edge with
    | outgoing before after successor =>
      exact Or.inl ⟨parent, hp, before, hparent, successor⟩
    | dispatchOutgoing gate after successor =>
      exact Or.inr ⟨parent, hp, gate, hparent, successor⟩

/-- A registered literal fanGate has an actual earlier registered head
fork. Gate.parent is that very fork's reference, not a chosen bay token. -/
theorem actual_fanGate_head {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence)
    (ht : history.rank terminal < N) (gate : Dispatch.Occurrence)
    (registered : (T.1 terminal ht).source = .dispatch gate)
    (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3)
    (piece : gate.source = .fanGate root live bay) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (head : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch head ∧
      head.source = .fanHead root live ∧ gate.parent = head.ref ∧
      ∃ i : Fin (FanStructuralRoute.headPoints (-1)).length,
        head.index.val = i.val ∧
        FanStructuralRoute.forkBay (-1)
          (FanStructuralRoute.point (FanStructuralRoute.headPoints (-1)) i) = some bay := by
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
  cases href : (raw.parent terminal).atom.ref with
  | seed p =>
    have initial := hseedC p href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, _, edge⟩ := hbirthC rank href
    have hpN : history.rank parent < N := lt_trans hp ht
    change AuthSourceEdge (.birth (history.rank terminal))
      (T.1 parent hpN).source (T.1 terminal ht).source at edge
    rw [registered] at edge
    generalize hparent : (T.1 parent hpN).source = parentSource at edge
    cases edge with
    | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
        body last word sender job version anchor side parity frame zero columnZero first pending =>
      rw [piece] at oldPiece
      cases oldPiece
    | dispatch before after successor =>
      obtain ⟨source, fork⟩ := fanGate_predecessor root live bay piece successor
      exact ⟨parent, hpN, before, hp, hparent, source, successor.parent_eq, fork⟩

/-- Even an interior head fork descends to its completed reset. Strong
rank descent follows actual tower parents; head completion is not used. -/
theorem actual_fanHead_completed_reset {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (head : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch head →
      ∀ (root : Dispatch.Root) (live : root.fanFinalState = .done),
        head.source = .fanHead root live →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (reset : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch reset ∧
          reset.source = .fanReset root live ∧
          reset.index.val + 1 = reset.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk head registered root live piece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed p =>
      have initial := hseedC p href
      rw [registered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, _, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [registered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first pending =>
        rw [piece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fanHead_predecessor root live piece successor with same | previous
        · obtain ⟨a, ha, reset, earlier, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent root live same
          exact ⟨a, ha, reset, lt_trans earlier hp, hreg, hsource, hlast⟩
        · obtain ⟨hsource, hlast⟩ := previous
          exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩

/-- The actual FAN alternative of current outgoing EdgeData supplies both
the interior head fork and a completed reset, all with literal registrations.
The ordinary outgoing alternative is retained without claiming its material. -/
theorem outgoing_actual_fan_ancestry {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (registered : reg.source = .outgoing after) :
    (∃ (a : history.NonseedOccurrence) (ha : history.rank a < N) (before : Occurrence),
      (T.1 a ha).source = .outgoing before ∧ SourceSuccessor before after) ∨
    (∃ (g : history.NonseedOccurrence) (hg : history.rank g < N)
        (gate : Dispatch.Occurrence) (root : Dispatch.Root)
        (live : root.fanFinalState = .done) (bay : Fin 3)
        (h : history.NonseedOccurrence) (hh : history.rank h < N)
        (head : Dispatch.Occurrence)
        (r : history.NonseedOccurrence) (hr : history.rank r < N)
        (reset : Dispatch.Occurrence),
      (T.1 g hg).source = .dispatch gate ∧
      (T.1 h hh).source = .dispatch head ∧
      (T.1 r hr).source = .dispatch reset ∧
      history.rank r < history.rank h ∧ history.rank h < history.rank g ∧
      gate.source = .fanGate root live bay ∧
      head.source = .fanHead root live ∧ reset.source = .fanReset root live ∧
      gate.parent = head.ref ∧
      after.source.context.word = root.bayWord bay head.ref ∧
      after.source.context.kind = .out root.side (!root.fanParity) ∧
      after.frame = root.bayFrame bay ∧
      reset.index.val + 1 = reset.source.moves.length ∧
      ∃ i : Fin (FanStructuralRoute.headPoints (-1)).length,
        head.index.val = i.val ∧
        FanStructuralRoute.forkBay (-1)
          (FanStructuralRoute.point (FanStructuralRoute.headPoints (-1)) i) = some bay) := by
  rcases outgoing_actual_parent (prevOf T c hc) reg edgeData after registered with
    ⟨a, ha, before, hreg, successor⟩ | ⟨g, hg, gate, hgate, successor⟩
  · exact Or.inl ⟨a, hc ▸ ha, before, hreg, successor⟩
  · have hgN : history.rank g < N := hc ▸ hg
    change (T.1 g hgN).source = .dispatch gate at hgate
    obtain ⟨root, live, bay, gateSource, word, kind, frame⟩ :=
      fan_outgoing_join_data successor
    obtain ⟨h, hh, head, headBefore, headReg, headSource, parentRef, fork⟩ :=
      actual_fanGate_head T g hgN gate hgate root live bay gateSource
    obtain ⟨r, hr, reset, resetBefore, resetReg, resetSource, last⟩ :=
      actual_fanHead_completed_reset T (history.rank h) h hh rfl head headReg
        root live headSource
    have anchoredWord : after.source.context.word = root.bayWord bay head.ref := by
      rw [parentRef] at word
      exact word
    exact Or.inr ⟨g, hgN, gate, root, live, bay, h, hh, head, r, hr, reset,
      hgate, headReg, resetReg, resetBefore, headBefore, gateSource, headSource,
      resetSource, parentRef, anchoredWord, kind, frame, last, fork⟩

/-- Physical prefix descent preserves the exact source of any FAN writer.
The statement uses the original FanWriter, not a new writer model. -/
theorem fan_prior_same_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (allowed : FanWriter root after.source)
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
      rw [childSource] at allowed
      exact (allowed : False).elim
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Every literal prior cell has an actual earlier writer in the exact
same FAN source. This is a prefix producer, not final strip coverage. -/
theorem fan_prior_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root), FanWriter root final.source →
      ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
        (hseed := hseed) final).prior,
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
        (writer : Dispatch.Occurrence),
        history.rank a < history.rank terminal ∧
        (T.1 a ha).source = .dispatch writer ∧
        writer.source = final.source ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final registered root allowed q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed p =>
      have initial := hseedC p href
      rw [registered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, _, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [registered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first pending =>
        rw [oldPiece] at allowed
        exact (allowed : False).elim
      | dispatch before after successor =>
        have same := fan_prior_same_source root allowed q hq successor
        have beforeAllowed : FanWriter root before.source := same.symm ▸ allowed
        rcases dispatch_prior_step successor hq with prior | site
        · obtain ⟨a, ha, writer, earlier, hreg, hsource, hsite⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root beforeAllowed q prior
          exact ⟨a, ha, writer, lt_trans earlier hp, hreg, hsource.trans same, hsite⟩
        · exact ⟨parent, hpN, before, hp, hparent, same, site.symm⟩

/-- At a completed literal FAN source, every listed source cell has an
actual same-source writer no later than the terminal registration. -/
theorem completed_fan_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (allowed : FanWriter root final.source)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = final.source ∧ writer.position = q := by
  have prefixMember : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt prefixMember with prior | current
  · obtain ⟨a, ha, writer, earlier, hreg, hsource, hsite⟩ :=
      fan_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root allowed q prior
    exact ⟨a, ha, writer, earlier.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, rfl, current.symm⟩

end

end Tile.Section4.Round3.R5StarFanOutgoingExitCapCover




set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFanOutgoingCoordinates

open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos)
open R5StarOutgoingSource

/-- The literal FAN transducer writes one output triple per input bit. -/
theorem fanRun_length (state : FanStructuralCore.State) (bits : List Bool) :
    (FanStructuralWord.fanRun state bits).1.length = bits.length :=
  R5StarOutgoingEnvelope.fanRun_length state bits

/-- Bay projection changes the bits and anchor but preserves the actual length. -/
theorem bayWord_length (root : Dispatch.Root) (bay : Fin 3) (fork : EntryRef) :
    (root.bayWord bay fork).bits.length = root.fanWord.bits.length := by
  simp only [Dispatch.Root.bayWord, WordVersion.write, List.length_map, fanRun_length]

theorem fanWord_nonempty (root : Dispatch.Root) : 0 < root.fanWord.bits.length := by
  simp [Dispatch.Root.fanWord, Dispatch.Root.rawPhaseWord]

/-- Source-origin arithmetic at a valid forward column. -/
theorem columnOrigin_eq (length column : Nat) (bound : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 :=
  R5StarSelectReturnGuardGeometry.columnOrigin_eq length column bound

/-- The stop is the bay's head-route corner, before its corresponding fork. -/
theorem bay_stop_coordinate (root : Dispatch.Root) (bay : Fin 3) :
    (root.bayFrame bay).place (pos (-1) 8 4) =
      root.fanFrame.place (pos (-1) 25 (FanStructuralCore.bayZ bay + 4)) := by
  change (root.fanFrame.shift (pos 0 17 (FanStructuralCore.bayZ bay))).place _ = _
  rw [R5StarPredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

/-- Final exit/cap coordinate in the original fanFrame. The value is one
of the first lower segment's three explicit destination guard corners. -/
theorem bay_cap_coordinate (root : Dispatch.Root) (bay : Fin 3) (fork : EntryRef) :
    (root.bayFrame bay).place
        (Position.translate
          (columnOrigin (root.bayWord bay fork).bits.length
            ((root.bayWord bay fork).bits.length - 1)) (pos 31 1 1)) =
      root.fanFrame.place
        (pos (32 * ((root.fanWord.bits.length - 1 : Nat) : Int) + 31)
          18 (FanStructuralCore.bayZ bay + 1)) := by
  rw [bayWord_length]
  have positive := fanWord_nonempty root
  rw [columnOrigin_eq _ _ (by omega)]
  change (root.fanFrame.shift (pos 0 17 (FanStructuralCore.bayZ bay))).place _ = _
  rw [R5StarPredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

/-- Every nonfinal exit is an explicit destination guard corner in the
corresponding nonfirst lower segment of the same actual reset. -/
theorem bay_nonfinal_exit_coordinate (root : Dispatch.Root) (bay : Fin 3)
    (fork : EntryRef) (column : Fin (root.bayWord bay fork).bits.length)
    (nonfinal : column.val + 1 ≠ (root.bayWord bay fork).bits.length) :
    (root.bayFrame bay).place
        (Position.translate
          (columnOrigin (root.bayWord bay fork).bits.length column.val)
          (DelayStructuralPassDriver.exitGuard
            (decide (column.val + 1 = (root.bayWord bay fork).bits.length)))) =
      root.fanFrame.place
        (pos (32 * (column.val : Int) + 31) 19 (FanStructuralCore.bayZ bay)) := by
  rw [columnOrigin_eq _ _ column.isLt]
  have flag : decide (column.val + 1 = (root.bayWord bay fork).bits.length) = false := by
    simp [nonfinal]
  rw [flag]
  change (root.bayFrame bay).place
    (Position.translate (pos (32 * (column.val : Int)) 0 0) (pos 31 2 0)) = _
  change (root.fanFrame.shift (pos 0 17 (FanStructuralCore.bayZ bay))).place _ = _
  rw [R5StarPredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

end Tile.Section4.Round3.R5StarFanOutgoingCoordinates



set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry

open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm)
open R5StarOutgoingSource R5StarAdm0.SourceMaterial
open R5StarFanOutgoingCoordinates
open FanStructuralCore FanStructuralGuide FanStructuralRoute

private theorem mem_of_drop_one {α : Type} {q : α} (xs : List α)
    (member : q ∈ xs.drop 1) : q ∈ xs := by
  cases xs with
  | nil => exact member
  | cons a xs => exact List.mem_cons_of_mem a member

/-- Adding source corners preserves membership strictly after the first
polyline point. No axis segment or interpolated route is evaluated. -/
private theorem polyline_drop_prefix (before : List Pt) (a : Pt) (rest : List Pt)
    (q : Pt) (member : q ∈ (polyline (a :: rest)).drop 1) :
    q ∈ (polyline (before ++ a :: rest)).drop 1 := by
  induction before with
  | nil => exact member
  | cons p before ih =>
    cases before with
    | nil =>
      change q ∈ axisSegment p a ++ (polyline (a :: rest)).drop 1
      exact List.mem_append_right _ ih
    | cons b bs =>
      change q ∈ axisSegment p b ++
        (polyline (b :: (bs ++ a :: rest))).drop 1
      exact List.mem_append_right _ ih

private theorem polyline_segment_member (before : List Pt) (a b : Pt)
    (after : List Pt) (q : Pt) (member : q ∈ axisSegment a b) :
    q ∈ polyline (before ++ a :: b :: after) := by
  have localMember : q ∈ (polyline (a :: b :: after)).drop 1 := by
    change q ∈ axisSegment a b ++ (polyline (b :: after)).drop 1
    exact List.mem_append_left _ member
  exact mem_of_drop_one _ (polyline_drop_prefix before a (b :: after) q localMember)

private theorem horizontal_endpoint_member (x y z : Int) :
    (x, y, z) ∈ axisSegment (x - 1, y, z) (x, y, z) := by
  have difference : x - (x - 1) = 1 := by omega
  simp [axisSegment, difference]

/-- Each guard is the endpoint of a one-step horizontal edge in the
original corner grammar. The projections inspect only corner ordinals:
bay 0 uses 5, bay 1 uses 9/10, bay 2 uses 13/15 (middle/first).
They do not inspect the interpolated lowerPoints or any stock. -/
theorem lower_guard_corner_edge (first : Bool) (bay : Fin 3) (x : Int) :
    ∃ before after : List Pt,
      lowerCorners first x = before ++
        (x - 1, (if first then 18 else 19),
          bayZ bay + (if first then 1 else 0)) ::
        (x, (if first then 18 else 19),
          bayZ bay + (if first then 1 else 0)) :: after := by
  fin_cases bay
  · cases first
    · exact ⟨(lowerCorners false x).take 5, (lowerCorners false x).drop 7, rfl⟩
    · exact ⟨(lowerCorners true x).take 5, (lowerCorners true x).drop 7, rfl⟩
  · cases first
    · exact ⟨(lowerCorners false x).take 9, (lowerCorners false x).drop 11, rfl⟩
    · exact ⟨(lowerCorners true x).take 10, (lowerCorners true x).drop 12, rfl⟩
  · cases first
    · exact ⟨(lowerCorners false x).take 13, (lowerCorners false x).drop 15, rfl⟩
    · exact ⟨(lowerCorners true x).take 15, (lowerCorners true x).drop 17, rfl⟩

theorem lower_guard_point_member (first : Bool) (bay : Fin 3) (x : Int) :
    (x, (if first then 18 else 19), bayZ bay + (if first then 1 else 0)) ∈
      lowerPoints first x := by
  obtain ⟨before, after, decomposition⟩ := lower_guard_corner_edge first bay x
  unfold lowerPoints
  rw [decomposition]
  exact polyline_segment_member before _ _ after _
    (horizontal_endpoint_member x _ _)

/-- Membership is lifted through the actual source serialPiece, retaining
its complete tile, rather than choosing a tile by a physical site. -/
theorem lower_guard_move_member (parity first : Bool) (bay : Fin 3) (x : Int) :
    ∃ tile : PhysicalTile 3 Label,
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile) ∈
        lowerPiece parity first x := by
  obtain ⟨i, pointEq⟩ := List.mem_iff_get.mp (lower_guard_point_member first bay x)
  change point (lowerPoints first x) i =
    (x, (if first then 18 else 19), bayZ bay + (if first then 1 else 0)) at pointEq
  refine ⟨serialTile (lowerPoints first x) (x,8,5)
    (.route parity (.lowerStart first)) (fun k => .route parity (.lowerEdge first k))
    (some (xm, .west parity .entrance)) i, ?_⟩
  unfold lowerPiece serialPiece
  refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
  dsimp only
  rw [pointEq]

/-- The actual reset contains the guard at the requested forward column.
Reverse-range membership selects that same column; the finality flag is
the original decide(i+1=length), not a manufactured segment annotation. -/
theorem fanReset_guard_local_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3)
    (column : Fin root.fanWord.bits.length) :
    pos (32 * (column.val : Int) + 31)
        (if decide (column.val + 1 = root.fanWord.bits.length) then 18 else 19)
        (bayZ bay + (if decide (column.val + 1 = root.fanWord.bits.length) then 1 else 0)) ∈
      (Dispatch.SourcePiece.fanReset root live).moves.map Prod.fst := by
  let first := decide (column.val + 1 = root.fanWord.bits.length)
  let x := routeColumn (column.val + 1)
  obtain ⟨tile, lowerMember⟩ := lower_guard_move_member root.fanParity first bay x
  have segmentMember :
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile) ∈
        segmentPiece root.fanParity first (column.val + 1) := by
    exact List.mem_append_left _
      (List.mem_append_left _ lowerMember)
  have rangeMember : column.val ∈ (List.range root.fanWord.bits.length).reverse := by
    simpa only [List.mem_reverse, List.mem_range] using column.isLt
  have rawMember :
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile) ∈
        FanStructuralRoute.tailPiece root.fanParity
            (32 * ((root.fanWord.bits.length - 1 : Nat) : Int) + 31) ++
          [(pos (32 * ((root.fanWord.bits.length - 1 : Nat) : Int) + 31) 8 5,
            FanStructuralRoute.tailForkTile root.fanParity)] ++
          ((List.range root.fanWord.bits.length).reverse.flatMap fun i =>
            segmentPiece root.fanParity (decide (i + 1 = root.fanWord.bits.length)) (i + 1)) := by
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨column.val, rangeMember, segmentMember⟩)
  have xeq : x = 32 * (column.val : Int) + 31 := by
    dsimp only [x, routeColumn]
    push_cast
    omega
  change _ ∈ (Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length).map Prod.fst
  unfold Dispatch.fanReset
  refine List.mem_map.mpr ⟨
    (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)),
      Dispatch.fanTile root.side tile),
    List.mem_map.mpr ⟨
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile),
      rawMember, rfl⟩, ?_⟩
  dsimp only [Prod.fst]
  rw [xeq]

theorem bay_exit_coordinate (root : Dispatch.Root) (bay : Fin 3) (fork : EntryRef)
    (column : Fin (root.bayWord bay fork).bits.length) :
    (root.bayFrame bay).place
        (Position.translate (columnOrigin (root.bayWord bay fork).bits.length column.val)
          (DelayStructuralPassDriver.exitGuard
            (decide (column.val + 1 = (root.bayWord bay fork).bits.length)))) =
      root.fanFrame.place
        (pos (32 * (column.val : Int) + 31)
          (if decide (column.val + 1 = (root.bayWord bay fork).bits.length) then 18 else 19)
          (bayZ bay +
            (if decide (column.val + 1 = (root.bayWord bay fork).bits.length) then 1 else 0))) := by
  rw [columnOrigin_eq _ _ column.isLt]
  change (root.fanFrame.shift (pos 0 17 (bayZ bay))).place _ = _
  rw [R5StarPredCell.shift_place]
  congr 1
  cases flag : decide (column.val + 1 = (root.bayWord bay fork).bits.length) <;>
    funext axis <;> fin_cases axis <;>
    simp [DelayStructuralPassDriver.exitGuard, flag, Position.translate,
      pos, Matrix.vecHead, Matrix.vecTail]

theorem bay_exit_reset_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3) (fork : EntryRef)
    (column : Fin (root.bayWord bay fork).bits.length) :
    (root.bayFrame bay).place
        (Position.translate (columnOrigin (root.bayWord bay fork).bits.length column.val)
          (DelayStructuralPassDriver.exitGuard
            (decide (column.val + 1 = (root.bayWord bay fork).bits.length)))) ∈
      (Dispatch.SourcePiece.fanReset root live).moves.map
        (fun m => root.fanFrame.place m.1) := by
  let fanColumn : Fin root.fanWord.bits.length :=
    ⟨column.val, by simpa only [bayWord_length] using column.isLt⟩
  have member := fanReset_guard_local_member root live bay fanColumn
  have placed := List.mem_map_of_mem (f := root.fanFrame.place) member
  rw [bay_exit_coordinate]
  simpa only [fanColumn, bayWord_length, List.map_map, Function.comp_def] using placed

theorem bay_cap_reset_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3) (fork : EntryRef) :
    (root.bayFrame bay).place
        (Position.translate
          (columnOrigin (root.bayWord bay fork).bits.length
            ((root.bayWord bay fork).bits.length - 1)) (pos 31 1 1)) ∈
      (Dispatch.SourcePiece.fanReset root live).moves.map
        (fun m => root.fanFrame.place m.1) := by
  have positive : 0 < (root.bayWord bay fork).bits.length := by
    rw [bayWord_length]
    exact fanWord_nonempty root
  let column : Fin (root.bayWord bay fork).bits.length :=
    ⟨(root.bayWord bay fork).bits.length - 1, by omega⟩
  have final : decide (column.val + 1 = (root.bayWord bay fork).bits.length) = true := by
    have last : column.val + 1 = (root.bayWord bay fork).bits.length := by
      change (root.bayWord bay fork).bits.length - 1 + 1 = _
      omega
    simp [last]
  have member := bay_exit_reset_member root live bay fork column
  simpa only [final, DelayStructuralPassDriver.exitGuard, ↓reduceIte] using member

/-- Exact unchanged strip positions, with no writer or membership premise
added to the eventual actual-entry cover. -/
theorem bay_exit_cap_reset_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3) (fork : EntryRef)
    (need : Need) (member : need ∈ strip (root.bayWord bay fork) (root.bayFrame bay))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    need.position ∈ (Dispatch.SourcePiece.fanReset root live).moves.map
      (fun m => root.fanFrame.place m.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact bay_exit_reset_member root live bay fork column
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact bay_cap_reset_member root live bay fork
    · exact kind.elim
    · exact kind.elim

end Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry



set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFanOutgoingExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingSource
open R5StarFanOutgoingExitCapGeometry

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
variable {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Assembly for the literal dispatchOutgoing alternative obtained from
current EdgeData. The source edge, rather than a free root/bay/word/frame
premise, determines every recipe parameter. -/
private theorem fan_exit_cap_cover_of_actual_gate {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (after : Occurrence) (g : history.NonseedOccurrence)
    (hg : history.rank g < history.rank c) (gate : Dispatch.Occurrence)
    (gateRegistered : (prevOf T c hc g hg).source = .dispatch gate)
    (successor : Dispatch.OutgoingSuccessor gate after)
    (need : Need)
    (member : need ∈ needs hcode hseed (.outgoing after.source.context after.frame))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame) need) := by
  obtain ⟨root, live, bay, gateSource, word, runKind, frame⟩ :=
    fan_outgoing_join_data successor
  have hgN : history.rank g < N := hc ▸ hg
  have gateReg : (T.1 g hgN).source = .dispatch gate := gateRegistered
  obtain ⟨h, hh, head, headBefore, headReg, headSource, parentRef, fork⟩ :=
    actual_fanGate_head T g hgN gate gateReg root live bay gateSource
  obtain ⟨r, hr, reset, resetBefore, resetReg, resetSource, last⟩ :=
    actual_fanHead_completed_reset T (history.rank h) h hh rfl head headReg
      root live headSource
  have inStrip : need ∈ strip (root.bayWord bay gate.parent) (root.bayFrame bay) := by
    have original : need ∈ strip after.source.context.word after.frame := by
      simpa only [needs] using member
    rw [word, frame] at original
    exact original
  have resetMember := bay_exit_cap_reset_member root live bay gate.parent need inStrip kind
  have listed : need.position ∈ reset.source.moves.map (fun m => reset.frame.place m.1) := by
    change need.position ∈ reset.source.moves.map (fun m => reset.source.frame.place m.1)
    rw [resetSource]
    exact resetMember
  have resetAllowed : FanWriter root reset.source := by
    rw [resetSource]
    rfl
  obtain ⟨a, haN, writer, noLater, writerReg, writerSource, writerSite⟩ :=
    completed_fan_writer T r hr reset resetReg root resetAllowed last need.position listed
  have ha : history.rank a < history.rank c :=
    lt_of_le_of_lt noLater (lt_trans resetBefore (lt_trans headBefore hg))
  have writerSeen : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact writerReg
  have gateSeen : SeenBefore (prevOf T c hc) (.dispatch gate) :=
    ⟨g, hg, gateRegistered⟩
  have allowed : FanWriter root writer.source := by
    rw [writerSource, resetSource]
    rfl
  let recipe : Recipe code hcode hseed (.outgoing after.source.context after.frame) need :=
    .fanOutgoing after.source.context after.frame need gate writer root live bay
      gateSource word runKind frame allowed writerSite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source equal
    change some (AuthSource.dispatch writer) = some source at equal
    cases equal
    exact writerSeen
  · intro source member
    change source ∈ [AuthSource.dispatch gate] at member
    simp only [List.mem_singleton] at member
    subst source
    exact gateSeen

/-- Current EdgeData's FAN alternative has an actual exit/cap SourceCover.
Only the genuine ordinary outgoing predecessor alternative is deferred.
No writer, geometry, completion, output or target producer premise appears. -/
theorem outgoing_exit_cap_mem_cover_or_ordinary {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (registered : reg.source = .outgoing after)
    (need : Need)
    (member : need ∈ needs hcode hseed (.outgoing after.source.context after.frame))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    (∃ before : Occurrence,
      SeenBefore (prevOf T c hc) (.outgoing before) ∧ SourceSuccessor before after) ∨
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame) need) := by
  rcases outgoing_actual_parent (prevOf T c hc) reg edgeData after registered with
    ⟨a, ha, before, hreg, successor⟩ | ⟨g, hg, gate, hreg, successor⟩
  · exact Or.inl ⟨before, ⟨a, ha, hreg⟩, successor⟩
  · exact Or.inr
      (fan_exit_cap_cover_of_actual_gate T c hc after g hg gate hreg successor need member kind)

/-- Exact-index version for the unchanged needs list of the actual outgoing
stage. The unresolved disjunct is exactly the ordinary outgoing source case. -/
theorem outgoing_exit_cap_branch_or_ordinary {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (registered : reg.source = .outgoing after)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length)
    (kind : match ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind with
      | .exit _ _ | .cap => True | _ => False) :
    (∃ before : Occurrence,
      SeenBefore (prevOf T c hc) (.outgoing before) ∧ SourceSuccessor before after) ∨
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  exact outgoing_exit_cap_mem_cover_or_ordinary T c hc reg edgeData after registered _
    (List.mem_iff_get.mpr ⟨i, rfl⟩) kind

end
end Tile.Section4.Round3.R5StarFanOutgoingExitCapCover


#check @Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.outgoing_exit_cap_mem_cover_or_ordinary
#check @Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.outgoing_exit_cap_branch_or_ordinary
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.fan_outgoing_join_data
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.fanGate_index_zero
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.fanGate_predecessor
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.fanHead_join_reset
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.fanHead_predecessor
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.outgoing_actual_parent
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.actual_fanGate_head
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.actual_fanHead_completed_reset
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.outgoing_actual_fan_ancestry
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.fan_prior_same_source
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.fan_prior_writer
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.completed_fan_writer
#print axioms Tile.Section4.Round3.R5StarFanOutgoingCoordinates.fanRun_length
#print axioms Tile.Section4.Round3.R5StarFanOutgoingCoordinates.bayWord_length
#print axioms Tile.Section4.Round3.R5StarFanOutgoingCoordinates.fanWord_nonempty
#print axioms Tile.Section4.Round3.R5StarFanOutgoingCoordinates.columnOrigin_eq
#print axioms Tile.Section4.Round3.R5StarFanOutgoingCoordinates.bay_stop_coordinate
#print axioms Tile.Section4.Round3.R5StarFanOutgoingCoordinates.bay_cap_coordinate
#print axioms Tile.Section4.Round3.R5StarFanOutgoingCoordinates.bay_nonfinal_exit_coordinate
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.lower_guard_corner_edge
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.lower_guard_point_member
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.lower_guard_move_member
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.fanReset_guard_local_member
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.bay_exit_coordinate
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.bay_exit_reset_member
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.bay_cap_reset_member
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapGeometry.bay_exit_cap_reset_member
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.outgoing_exit_cap_mem_cover_or_ordinary
#print axioms Tile.Section4.Round3.R5StarFanOutgoingExitCapCover.outgoing_exit_cap_branch_or_ordinary
