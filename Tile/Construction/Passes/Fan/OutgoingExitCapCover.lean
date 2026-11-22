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
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.BirthStep
import Tile.Construction.Tower.BlockedOccupied
import Tile.Construction.Tower.PredCell
import Tile.Construction.Passes.Out.OutgoingEnvelope
import Tile.Construction.Select.PhaseZeroReturnCover



set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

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
      ∃ i : Fin (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length,
        before.index.val = i.val ∧
        Tile.Construction.Passes.Fan.Route.forkBay (-1)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
              (-1)) i) = some bay := by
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

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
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
      ∃ i : Fin (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length,
        head.index.val = i.val ∧
        Tile.Construction.Passes.Fan.Route.forkBay (-1)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
              (-1)) i) = some bay := by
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
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [piece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fanHead_predecessor root live piece successor with same | previous
        · obtain ⟨a, ha, reset, earlier, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent root live same
          exact ⟨a, ha, reset, lt_trans earlier hp, hreg, hsource, hlast⟩
        · obtain ⟨hsource, hlast⟩ := previous
          exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩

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
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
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

end Tile.Construction.Passes.Fan.OutgoingExitCapCover




set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingCoordinates

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource

/-- The literal FAN transducer writes one output triple per input bit. -/
theorem fanRun_length (state : Tile.Construction.Passes.Fan.Core.State) (bits : List Bool) :
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun state bits).1.length = bits.length :=
  Tile.Construction.Passes.Out.OutgoingEnvelope.fanRun_length state bits

/-- Bay projection changes the bits and anchor but preserves the actual length. -/
theorem bayWord_length (root : Dispatch.Root) (bay : Fin 3) (fork : EntryRef) :
    (root.bayWord bay fork).bits.length = root.fanWord.bits.length := by
  simp only [Dispatch.Root.bayWord, WordVersion.write, List.length_map, fanRun_length]

theorem fanWord_nonempty (root : Dispatch.Root) : 0 < root.fanWord.bits.length := by
  simp [Dispatch.Root.fanWord, Dispatch.Root.rawPhaseWord]

/-- Source-origin arithmetic at a valid forward column. -/
theorem columnOrigin_eq (length column : Nat) (bound : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 :=
  Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq length column bound

/-- The stop is the bay's head-route corner, before its corresponding fork. -/
theorem bay_stop_coordinate (root : Dispatch.Root) (bay : Fin 3) :
    (root.bayFrame bay).place (pos (-1) 8 4) =
      root.fanFrame.place (pos (-1) 25 (Tile.Construction.Passes.Fan.Core.bayZ bay + 4)) := by
  change (root.fanFrame.shift (pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))).place _ = _
  rw [Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

end Tile.Construction.Passes.Fan.OutgoingCoordinates



set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.OutgoingExitCapGeometry

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm)
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Fan.OutgoingCoordinates
open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route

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

/-- The finality flag of column `c` of a word of length `L`. -/
private abbrev lastColumn (L c : Nat) : Bool := decide (c + 1 = L)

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
  let first := lastColumn root.fanWord.bits.length column.val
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
        Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity
            (32 * ((root.fanWord.bits.length - 1 : Nat) : Int) + 31) ++
          [(pos (32 * ((root.fanWord.bits.length - 1 : Nat) : Int) + 31) 8 5,
            Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)] ++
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
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = (root.bayWord bay fork).bits.length)))) =
      root.fanFrame.place
        (pos (32 * (column.val : Int) + 31)
          (if decide (column.val + 1 = (root.bayWord bay fork).bits.length) then 18 else 19)
          (bayZ bay +
            (if decide (column.val + 1 = (root.bayWord bay fork).bits.length) then 1 else 0))) := by
  rw [columnOrigin_eq _ _ column.isLt]
  change (root.fanFrame.shift (pos 0 17 (bayZ bay))).place _ = _
  rw [Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  cases flag : decide (column.val + 1 = (root.bayWord bay fork).bits.length) <;>
    funext axis <;> fin_cases axis <;>
    simp [Tile.Construction.Passes.Delay.Driver.exitGuard, flag, Position.translate,
      pos, Matrix.vecHead, Matrix.vecTail]

theorem bay_exit_reset_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3) (fork : EntryRef)
    (column : Fin (root.bayWord bay fork).bits.length) :
    (root.bayFrame bay).place
        (Position.translate (columnOrigin (root.bayWord bay fork).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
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
  simpa only [final, Tile.Construction.Passes.Delay.Driver.exitGuard, ↓reduceIte] using member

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

end Tile.Construction.Passes.Fan.OutgoingExitCapGeometry



set_option autoImplicit false


#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.fan_outgoing_join_data
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.fanGate_index_zero
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.fanGate_predecessor
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.fanHead_join_reset
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.fanHead_predecessor
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.outgoing_actual_parent
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.actual_fanGate_head
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.actual_fanHead_completed_reset
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.fan_prior_same_source
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.fan_prior_writer
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapCover.completed_fan_writer
#print axioms Tile.Construction.Passes.Fan.OutgoingCoordinates.fanRun_length
#print axioms Tile.Construction.Passes.Fan.OutgoingCoordinates.bayWord_length
#print axioms Tile.Construction.Passes.Fan.OutgoingCoordinates.fanWord_nonempty
#print axioms Tile.Construction.Passes.Fan.OutgoingCoordinates.columnOrigin_eq
#print axioms Tile.Construction.Passes.Fan.OutgoingCoordinates.bay_stop_coordinate
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.lower_guard_corner_edge
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.lower_guard_point_member
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.lower_guard_move_member
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.fanReset_guard_local_member
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_exit_coordinate
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_exit_reset_member
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_cap_reset_member
#print axioms Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_exit_cap_reset_member
