/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Verified by the designated CHECK; source-derived scoped result.
Actual FUP pass-zero stop SourceCover from existing Tower/EdgeData.
Original sources: xiangyazi24/tile@6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Accepted canonical dependency: R5StarNonzeroCbpReturnCover at
1d575109d8cea9abf3294b600d5a83e4895e6a8c (exact snapshot receipt alongside).
The designated CHECK passed with public types and standard axiom output verified.
-/
import Tile.Section4.Round3.R5StarNonzeroCbpReturnCover

/-
Verified by the designated CHECK; source-derived scoped result.

The four private helpers head_stop_get, body_stop_move_mem, body_stop_mem,
and returnMoves_cells are the stop-only support from the accepted cp06
R5StarNonzeroCbpReturnCover.lean at commit
1d575109d8cea9abf3294b600d5a83e4895e6a8c. They are repeated here because the
original helpers are private; this does not claim new common-return geometry.
The new argument transports the actual FUP.0 frame from the last CBP frame.

No target writer, registration, output length, completion, SourceCover, or
producer premise is assumed. The public membership theorem refers to the
unchanged actual Dispatch.SourcePiece.cbpReturn list. No Lean invocation,
build, generated-table evaluation, or axiom-output collection was performed.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFupZeroStopGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarOutgoingSource
open R5OutBtermLiftJ

noncomputable section

/-- Exact source head-path slot, copied from accepted cp06. This reduces
the fixed source polyline and its role index, not a generated stock table. -/
private theorem head_stop_get :
    headPiece[33]? = some (((0, 25, 4) : Pt), RT.role (.head 33)) := by
  rfl

private theorem body_stop_move_mem (m : Nat) :
    toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33)) ∈ bodyM m := by
  have h := List.mem_map_of_mem (f := toMove (sh 0))
    (List.mem_of_getElem? head_stop_get)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))

private theorem body_stop_mem (m : Nat) :
    pos (-1) 25 4 ∈ (bodyM m).map Prod.fst := by
  have hm := List.mem_map_of_mem (f := Prod.fst) (body_stop_move_mem m)
  have hp : (toMove (sh 0) (((0, 25, 4) : Pt), RT.role (.head 33))).1 =
      pos (-1) 25 4 := by
    funext axis
    fin_cases axis <;> simp [toMove, P, sh, pos, Matrix.vecHead, Matrix.vecTail]
  rw [hp] at hm
  exact hm

private theorem returnMoves_cells {word : WordVersion} {side : Fin 4}
    {odd : Bool} {start : Nat} (exit : Dispatch.CbpExit word side odd start) :
    exit.returnMoves.map Prod.fst = (bodyM (word.bits.length - 1)).map Prod.fst := by
  simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

/-- The actual FUP.0 frame is one local y-step of 17 beyond the final CBP
frame. Only the existing cbpFup seam's last-phase field is needed. -/
theorem fupZero_place_from_last_cbp (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1)) (lastPhase : phase.val = root.content.n)
    (p : Position 3) :
    (root.fupFrame 0).place p =
      (root.phaseFrame phase.val).place (Position.translate (pos 0 17 0) p) := by
  have zeroOffset : PassDriverFupStage.ofsAt 0 0 = 0 := by
    rfl
  have firstFrame : (root.fupFrame 0).place p = root.fupFirstFrame.place p := by
    change (root.fupFirstFrame.shift (PassDriverFupStage.ofsAt 0 0)).place p = _
    rw [zeroOffset, R5StarPredCell.shift_place, zero_add]
  rw [firstFrame]
  simp only [Dispatch.Root.fupFirstFrame, Dispatch.Root.phaseFrame,
    R5StarPredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;>
    simp [lastPhase, Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem shift_stop :
    Position.translate (pos 0 17 0) (pos (-1) 8 4) = pos (-1) 25 4 := by
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

/-- Literal membership in the existing CBP return, together with separation
from the return's terminal cell. Tile spelling changes no cell positions. -/
theorem fupZero_stop_return_sites (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n) :
    (root.fupFrame 0).place (pos (-1) 8 4) ∈
        exit.returnMoves.map (fun m => (root.phaseFrame phase.val).place m.1) ∧
      (root.fupFrame 0).place (pos (-1) 8 4) ≠
        (root.phaseFrame phase.val).place (pos (-1) 18 0) := by
  have localMember : pos (-1) 25 4 ∈ exit.returnMoves.map Prod.fst := by
    rw [returnMoves_cells]
    exact body_stop_mem _
  have site : (root.fupFrame 0).place (pos (-1) 8 4) =
      (root.phaseFrame phase.val).place (pos (-1) 25 4) := by
    rw [fupZero_place_from_last_cbp root phase lastPhase, shift_stop]
  rw [site]
  constructor
  · obtain ⟨m, hm, point⟩ := List.mem_map.mp localMember
    exact List.mem_map.mpr
      ⟨m, hm, congrArg (root.phaseFrame phase.val).place point⟩
  · intro equal
    have injective : Function.Injective (root.phaseFrame phase.val).place :=
      (Position.translate_injective _).comp (QuarterTurn.rotatePosition_injective _)
    have localEqual := injective equal
    have hz := congrFun localEqual 2
    simp [pos, Matrix.vecHead, Matrix.vecTail] at hz

/-- The exact actual-source interface used by FUP.0 completed-return descent.
The key is already carried by cbpFup; it is not an extra writer assumption. -/
theorem fupZero_stop_return_mem (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
    (lastPhase : phase.val = root.content.n) :
    (root.fupFrame 0).place (pos (-1) 8 4) ∈
      (Dispatch.SourcePiece.cbpReturn root phase exit key).moves.map
        (fun m => (root.phaseFrame phase.val).place m.1) := by
  exact (fupZero_stop_return_sites root phase exit lastPhase).1

/-- The stop is not the terminal return occurrence. This is useful when
one needs a strict return prefix instead of the completed-return theorem. -/
theorem fupZero_stop_ne_terminal (root : Dispatch.Root)
    (phase : Fin (root.content.n + 1))
    (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (lastPhase : phase.val = root.content.n) :
    (root.fupFrame 0).place (pos (-1) 8 4) ≠
      (root.phaseFrame phase.val).place (pos (-1) 18 0) :=
  (fupZero_stop_return_sites root phase exit lastPhase).2

end
end Tile.Section4.Round3.R5StarFupZeroStopGeometry

/-
Verified by the designated CHECK; source-derived scoped result.
Source-only FUP pass-zero stop producer. This fragment follows the geometry
in the standalone aggregate; import the aggregate, not this fragment.
Original source pin: 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Accepted cp06 dependency: 1d575109d8cea9abf3294b600d5a83e4895e6a8c.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFupZeroStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarOutgoingSource

noncomputable section
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Actual FUP pass zero retains the final CBP phase, completed exit, key,
and seam output. Later-pass and same-pass joins cannot enter this shape. -/
theorem fupZero_first_join_return {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (firstColumn : column.val = 0)
    (join : Dispatch.PieceJoin source (.fupStation root 0 column)) :
    ∃ (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      source = .cbpReturn root phase exit key ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  cases join with
  | cbpFup root phase last exit key output c first =>
    exact ⟨phase, exit, key, rfl, last, output⟩
  | fupNext root pass c d step => omega
  | fupPass root previous current step c first => omega

theorem fupZero_entry_completed_return {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : Dispatch.SourceSuccessor before after) :
    ∃ (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      before.source = .cbpReturn root phase exit key ∧
      before.index.val + 1 = before.source.moves.length ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    obtain ⟨phase, exit, key, hsource, hphase, houtput⟩ :=
      fupZero_first_join_return root column firstColumn join
    exact ⟨phase, exit, key, hsource, last, hphase, houtput⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old live new live' bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fupZero_edge_completed_return (ref : EntryRef)
    (source : AuthSource code hcode hseed) (after : Dispatch.Occurrence)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (edge : AuthSourceEdge ref source (.dispatch after)) :
    ∃ (before : Dispatch.Occurrence) (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      source = .dispatch before ∧ before.source = .cbpReturn root phase exit key ∧
      before.index.val + 1 = before.source.moves.length ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  cases edge with
  | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
      body last word sender job version anchor side parity frame zero columnZero first pending =>
    rw [piece] at oldPiece
    cases oldPiece
  | dispatch before after successor =>
    obtain ⟨phase, exit, key, hsource, hlast, hphase, houtput⟩ :=
      fupZero_entry_completed_return root column piece firstColumn firstIndex successor
    exact ⟨before, phase, exit, key, rfl, hsource, hlast, hphase, houtput⟩

variable {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The completed final-CBP return is obtained from this entry's actual
EdgeData. It is a literal prior registration, not a presumed source. -/
theorem fupZero_completed_predecessor {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    ∃ (terminal : history.NonseedOccurrence) (ht : history.rank terminal < history.rank c)
      (final : Dispatch.Occurrence) (phase : Fin (root.content.n + 1))
      (exit : Dispatch.CbpExit (root.phaseWord phase.val) root.side
        (root.phaseParity phase.val) (root.phaseStart phase.val))
      (key : exit.key = root.phaseKey phase.val),
      (prev terminal ht).source = .dispatch final ∧
      final.source = .cbpReturn root phase exit key ∧
      final.index.val + 1 = final.source.moves.length ∧
      phase.val = root.content.n ∧ exit.output = (root.fupWord 0).bits := by
  cases href : (raw.parent c).atom.ref with
  | seed seedPosition =>
    have initial := edgeData.2.1 seedPosition href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, hrank, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    obtain ⟨final, phase, exit, key, hreg, hsource, hlast, hphase, houtput⟩ :=
      fupZero_edge_completed_return (.birth (history.rank c))
        (prev parent hp).source after root column piece firstColumn firstIndex edge
    exact ⟨parent, hp, final, phase, exit, key, hreg, hsource, hlast, hphase, houtput⟩

/-- The actual FUP-zero stop writer is in the completed final-CBP return.
Reuse the accepted canonical cp06 writer descent without copying it. -/
theorem fupZero_stop_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ⟨.stop, (root.fupFrame 0).place (pos (-1) 8 4)⟩) := by
  obtain ⟨terminal, ht, final, phase, exit, key,
      hregistered, hpiece, hlast, hphase, houtput⟩ :=
    fupZero_completed_predecessor (prevOf T c hc) reg edgeData after registered
      root column piece firstColumn firstIndex
  have listed : (root.fupFrame 0).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.frame.place m.1) := by
    change (root.fupFrame 0).place (pos (-1) 8 4) ∈
      final.source.moves.map (fun m => final.source.frame.place m.1)
    rw [hpiece]
    exact R5StarFupZeroStopGeometry.fupZero_stop_return_mem root phase exit key hphase
  obtain ⟨a, haN, writer, hle, hreg, hsource, hsite⟩ :=
    R5StarNonzeroCbpReturnCover.completed_dispatch_return_writer
      T terminal (hc ▸ ht) final hregistered root phase exit key hpiece hlast
      ((root.fupFrame 0).place (pos (-1) 8 4)) listed
  have ha : history.rank a < history.rank c := lt_of_le_of_lt hle ht
  have earlier : SeenBefore (prevOf T c hc) (.dispatch writer) := by
    refine ⟨a, ha, ?_⟩
    change (T.1 a (hc ▸ ha)).source = .dispatch writer
    exact hreg
  have precedes : DispatchPrecedes root (.fup 0) writer.source := by
    rw [hsource]
    exact ⟨rfl, rfl, hphase⟩
  let recipe : Recipe code hcode hseed (.dispatch root (.fup 0))
      ⟨.stop, (root.fupFrame 0).place (pos (-1) 8 4)⟩ :=
    .dispatchPrevious root (.fup 0) _ writer precedes hsite
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source hwriter
    change some (AuthSource.dispatch writer) = some source at hwriter
    cases hwriter
    exact earlier
  · intro source haux
    change source ∈ ([] : List (AuthSource code hcode hseed)) at haux
    cases haux

private theorem strip_stop_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .stop) :
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · rfl
    · cases kind

/-- The exact indexed stop branch of the existing FUP-zero needs. -/
theorem fupZero_stop_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Dispatch.Occurrence) (registered : reg.source = .dispatch after)
    (root : Dispatch.Root) (column : Fin (root.fupWord 0).bits.length)
    (piece : after.source = .fupStation root 0 column)
    (firstColumn : column.val = 0) (firstIndex : after.index.val = 0)
    (i : Fin (needs hcode hseed (.dispatch root (.fup 0))).length)
    (kind : ((needs hcode hseed (.dispatch root (.fup 0))).get i).kind = .stop) :
    Nonempty (SourceCover (prevOf T c hc) (.dispatch root (.fup 0))
      ((needs hcode hseed (.dispatch root (.fup 0))).get i)) := by
  have member : (needs hcode hseed (.dispatch root (.fup 0))).get i ∈
      needs hcode hseed (.dispatch root (.fup 0)) := List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.dispatch root (.fup 0))).get i ∈
      strip (root.fupWord 0) (root.fupFrame 0) := by
    simpa only [needs] using member
  rw [strip_stop_eq _ _ inStrip kind]
  exact fupZero_stop_cover T c hc reg edgeData after registered
    root column piece firstColumn firstIndex

#print axioms fupZero_first_join_return
#print axioms fupZero_entry_completed_return
#print axioms fupZero_completed_predecessor
#check @fupZero_stop_cover
#print axioms fupZero_stop_cover
#check @fupZero_stop_branch
#print axioms fupZero_stop_branch

end
end Tile.Section4.Round3.R5StarFupZeroStopCover
