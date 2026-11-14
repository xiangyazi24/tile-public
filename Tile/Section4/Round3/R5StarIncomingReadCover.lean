/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual incoming Q6 original-read material, verified by the designated CHECK
(19.39 s; all 12 printed axiom lists contain only the three standard axioms).
Adapted from an earlier draft: checkpoint 30, result 4b92c5058d774c71338611137a75b54edf46bca3;
original source pin f757d53e4c787d694fdf439ad221675cd296576e.
Uses the accepted scoped TDN handoff-entry API, exact actual registered
station ancestry, and the literal native key/source-list geometry.
No assumed writer receipt, source cover, global HandoffEntry, or new model.
-/
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarTdnHandoffEntry
import Tile.Section4.Round3.R5StarReceiverInput
import Tile.Section4.Round3.R5StarFupLinks
import Tile.Section4.Round3.R5StarPredSeams

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdnIndexedWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

private theorem not_pending_tdn {before after : Occurrence}
    {pass : Fin 12} {parity : Bool}
    (kind : after.source.context.kind = .tdn pass parity) :
    ¬ PendingRefinement before after := by
  intro pending
  rcases R5StarReceiverInput.tdn_piece kind with ⟨word, column, piece⟩ | ⟨word, piece⟩ <;>
    cases previous : before.source <;> simp [PendingRefinement, previous, piece] at pending

private theorem not_dispatch_tdn {before : Dispatch.Occurrence} {after : Occurrence}
    {pass : Fin 12} {parity : Bool}
    (kind : after.source.context.kind = .tdn pass parity) :
    ¬ Dispatch.OutgoingJoin before after := by
  intro joined
  rcases R5StarReceiverInput.tdn_piece kind with ⟨word, column, piece⟩ | ⟨word, piece⟩ <;>
    cases previous : before.source <;> simp [Dispatch.OutgoingJoin, previous, piece] at joined

/-- A TDN route cannot be entered by a handoff: the accepted scoped API
forces IsEntry, which is false for the route source. -/
theorem route_predecessor {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {before after : Occurrence}
    (edge : SourceSuccessor before after)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : after.source = .tdnRoute word pass parity) :
    (before.source = .tdnRoute word pass parity ∧ before.frame = after.frame) ∨
    ∃ column : Fin word.bits.length,
      before.source = .tdnStation word pass parity column ∧
      before.frame = after.frame ∧ column.val + 1 = word.bits.length ∧
      before.index.val + 1 = (before.source.moves before.frame.turn).length := by
  have kind : after.source.context.kind = .tdn pass parity := by rw [piece] <;> rfl
  rcases edge.graph with ⟨source, frame, next, choice⟩ |
      ⟨frame, next, pending, choice⟩ | ⟨join, frame, last, first, choice⟩ |
      ⟨target, last, first, choice⟩
  · exact Or.inl ⟨source.trans piece, frame⟩
  · exact (not_pending_tdn kind pending).elim
  · rw [piece] at join
    have shape : ∃ column : Fin word.bits.length,
        before.source = .tdnStation word pass parity column ∧
          column.val + 1 = word.bits.length := by
      generalize previous : before.source = source at join
      cases join with
      | tdnReset _ _ _ column final => exact ⟨column, rfl, final⟩
    obtain ⟨column, previous, final⟩ := shape
    exact Or.inr ⟨column, previous, frame, final, last⟩
  · have entry := R5StarTdnHandoffEntry.tdn_handoff_entry
      (code := code) (hcode := hcode) (hseed := hseed)
      before after edge target last first kind
    have impossible : False := by simpa only [IsEntry, piece] using entry
    exact impossible.elim

/-- A TDN station's actual incoming edge is serial, comes from the final
index of the preceding column, or is the true zero-column/index entry. -/
theorem station_predecessor {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {before after : Occurrence}
    (edge : SourceSuccessor before after)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length)
    (piece : after.source = .tdnStation word pass parity column) :
    (before.source = after.source ∧ before.frame = after.frame ∧
      after.index.val = before.index.val + 1) ∨
    (∃ previousColumn : Fin word.bits.length,
      before.source = .tdnStation word pass parity previousColumn ∧
      before.frame = after.frame ∧ column.val = previousColumn.val + 1 ∧
      before.index.val + 1 = (before.source.moves before.frame.turn).length ∧
      after.index.val = 0) ∨
    (column.val = 0 ∧ after.index.val = 0) := by
  have kind : after.source.context.kind = .tdn pass parity := by rw [piece] <;> rfl
  rcases edge.graph with ⟨source, frame, next, choice⟩ |
      ⟨frame, next, pending, choice⟩ | ⟨join, frame, last, first, choice⟩ |
      ⟨target, last, first, choice⟩
  · exact Or.inl ⟨source, frame, next⟩
  · exact (not_pending_tdn kind pending).elim
  · rw [piece] at join
    have shape : ∃ previousColumn : Fin word.bits.length,
        before.source = .tdnStation word pass parity previousColumn ∧
          column.val = previousColumn.val + 1 := by
      generalize previous : before.source = source at join
      cases join with
      | tdnNext _ _ _ previousColumn _ next => exact ⟨previousColumn, rfl, next⟩
    obtain ⟨previousColumn, previous, next⟩ := shape
    exact Or.inr (Or.inl ⟨previousColumn, previous, frame, next, last, first⟩)
  · have entry := R5StarTdnHandoffEntry.tdn_handoff_entry
      (code := code) (hcode := hcode) (hseed := hseed)
      before after edge target last first kind
    exact Or.inr (Or.inr (by simpa only [IsEntry, piece] using entry))

/-- Every actual registered TDN route has a strictly earlier completed
last station of its own word/pass/parity/frame. -/
theorem completed_station_ancestor {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (route : Occurrence), (T.1 p hp).source = .outgoing route →
      ∀ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      route.source = .tdnRoute word pass parity →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
        (station : Occurrence) (column : Fin word.bits.length),
        (T.1 a (lt_trans ha hp)).source = .outgoing station ∧
        station.source = .tdnStation word pass parity column ∧
        station.frame = route.frame ∧ column.val + 1 = word.bits.length ∧
        station.index.val + 1 = (station.source.moves station.frame.turn).length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk route registered word pass parity piece
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (not_dispatch_tdn (by rw [piece] <;> rfl) successor.graph).elim
      | outgoing previous _ successor =>
        rcases route_predecessor (code := code) (hcode := hcode) (hseed := hseed)
            successor word pass parity piece with ⟨same, frame⟩ |
            ⟨column, same, frame, final, last⟩
        · obtain ⟨a, ha, station, column, hs, hw, hf, final, last⟩ :=
            ih (history.rank parent) (hk ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent word pass parity same
          exact ⟨a, lt_trans ha earlier, station, column, hs, hw, hf.trans frame, final, last⟩
        · exact ⟨parent, earlier, previous, column, hparent, same, frame, final, last⟩

/-- Exact source-column/index order yields actual registrations, retaining
whole source pieces and native frames rather than only equal positions. -/
theorem station_index_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k →
      ∀ (station : Occurrence), (T.1 p hp).source = .outgoing station →
      ∀ (word : WordVersion) (pass : Fin 12) (parity : Bool)
        (column : Fin word.bits.length) (frame : NativeFrame),
      station.source = .tdnStation word pass parity column → station.frame = frame →
      ∀ (targetColumn : Fin word.bits.length)
        (targetIndex : Fin ((SourcePiece.tdnStation word pass parity targetColumn).moves frame.turn).length),
      (targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val ≤ station.index.val)) →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
        (writer : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
        writer.source = .tdnStation word pass parity targetColumn ∧
        writer.frame = frame ∧ writer.index.val = targetIndex.val := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk station registered word pass parity column frame piece placed
      targetColumn targetIndex bound
    by_cases same : targetColumn.val = column.val ∧ targetIndex.val = station.index.val
    · have columns : targetColumn = column := Fin.ext same.1
      subst targetColumn
      exact ⟨p, le_rfl, station, registered, piece, placed, same.2.symm⟩
    have strict : targetColumn.val < column.val ∨
        (targetColumn.val = column.val ∧ targetIndex.val < station.index.val) := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (not_dispatch_tdn (by rw [piece] <;> rfl) successor.graph).elim
      | outgoing previous _ successor =>
        rcases station_predecessor (code := code) (hcode := hcode) (hseed := hseed)
            successor word pass parity column piece with ⟨samePiece, sameFrame, next⟩ |
            ⟨previousColumn, previousPiece, previousFrame, nextColumn, last, first⟩ | zero
        · have previousBound : targetColumn.val < column.val ∨
              (targetColumn.val = column.val ∧ targetIndex.val ≤ previous.index.val) := by omega
          obtain ⟨a, ha, writer, hs, hw, hf, hi⟩ :=
            ih (history.rank parent) (hk ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent word pass parity column frame (samePiece.trans piece)
              (sameFrame.trans placed) targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt earlier), writer, hs, hw, hf, hi⟩
        · have priorFrame : previous.frame = frame := previousFrame.trans placed
          have previousBound : targetColumn.val < previousColumn.val ∨
              (targetColumn.val = previousColumn.val ∧ targetIndex.val ≤ previous.index.val) := by
            by_cases less : targetColumn.val < previousColumn.val
            · exact Or.inl less
            · have columns : targetColumn = previousColumn := Fin.ext (by omega)
              subst targetColumn
              have lengths : (previous.source.moves previous.frame.turn).length =
                  ((SourcePiece.tdnStation word pass parity previousColumn).moves frame.turn).length := by
                rw [previousPiece, priorFrame]
              have finalIndex := last.trans lengths
              exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
          obtain ⟨a, ha, writer, hs, hw, hf, hi⟩ :=
            ih (history.rank parent) (hk ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent word pass parity previousColumn frame previousPiece priorFrame
              targetColumn targetIndex previousBound
          exact ⟨a, le_trans ha (le_of_lt earlier), writer, hs, hw, hf, hi⟩
        · rcases strict with less | ⟨sameColumn, less⟩ <;> omega

/-- Every requested TDN station source index is strictly earlier than an
actual route occurrence of that same completed pass. -/
theorem station_writer_before_route {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (route : Occurrence) (registered : (T.1 p hp).source = .outgoing route)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : route.source = .tdnRoute word pass parity)
    (targetColumn : Fin word.bits.length)
    (targetIndex : Fin ((SourcePiece.tdnStation word pass parity targetColumn).moves route.frame.turn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (writer : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing writer ∧
      writer.source = .tdnStation word pass parity targetColumn ∧
      writer.frame = route.frame ∧ writer.index.val = targetIndex.val := by
  obtain ⟨terminal, earlier, station, column, hs, hw, hf, final, last⟩ :=
    completed_station_ancestor T _ p hp rfl route registered word pass parity piece
  have bound : targetColumn.val < column.val ∨
      (targetColumn.val = column.val ∧ targetIndex.val ≤ station.index.val) := by
    by_cases less : targetColumn.val < column.val
    · exact Or.inl less
    · have columns : targetColumn = column := Fin.ext (by have h := targetColumn.isLt; omega)
      subst targetColumn
      have lengths : (station.source.moves station.frame.turn).length =
          ((SourcePiece.tdnStation word pass parity column).moves route.frame.turn).length := by
        rw [hw, hf]
      have finalIndex := last.trans lengths
      exact Or.inr ⟨rfl, by have h := targetIndex.isLt; omega⟩
  obtain ⟨a, ha, writer, source, same, frame, index⟩ :=
    station_index_writer T _ terminal (lt_trans earlier hp) rfl station hs
      word pass parity column route.frame hw hf targetColumn targetIndex bound
  exact ⟨a, lt_of_le_of_lt ha earlier, writer, source, same, frame, index⟩

/-- Exact retained source/index/frame determines the complete framed move,
so this projection uses source genealogy rather than position injectivity. -/
theorem station_writer_position (writer : Occurrence) (word : WordVersion)
    (pass : Fin 12) (parity : Bool) (column : Fin word.bits.length) (frame : NativeFrame)
    (index : Fin ((SourcePiece.tdnStation word pass parity column).moves frame.turn).length)
    (piece : writer.source = .tdnStation word pass parity column)
    (placed : writer.frame = frame) (slot : writer.index.val = index.val) :
    writer.position = frame.place
      (((SourcePiece.tdnStation word pass parity column).moves frame.turn).get index).1 := by
  unfold Occurrence.position Occurrence.localMove
  simp only [piece, placed, slot, List.get_eq_getElem]

#print axioms route_predecessor
#print axioms station_predecessor
#print axioms completed_station_ancestor
#print axioms station_index_writer
#print axioms station_writer_before_route
#print axioms station_writer_position

end Tile.Section4.Round3.R5StarTdnIndexedWriters


namespace Tile.Section4.Round3.R5StarIncomingReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial
open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The original delivered bit, without the Q6 normalization output. -/
def readLocal (context : ReceiverContext code) (column : Fin context.original.bits.length) :
    Position 3 :=
  PassDriverChain.cp (column.val : Int)
    (ProbeRowReset.posCell (Q6serGen.readGuard (context.original.bits.get column)))

def readSite (context : ReceiverContext code) (column : Fin context.original.bits.length) :
    Position 3 := context.place (readLocal context column)

/-- Receiver needs use the literal cut tag, not SELECT's read tag. -/
def readNeed (context : ReceiverContext code) (column : Fin context.original.bits.length) :
    Need := ⟨.cut, readSite context column⟩

theorem bitAt_original (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    Tdn12Q6serJoin.bitAt context.fields column.val = context.original.bits.get column := by
  unfold Tdn12Q6serJoin.bitAt
  rw [← context.word_eq, List.getElem?_eq_getElem column.isLt] <;> rfl

/-- Exact classification of the unchanged inputReadCells arm. -/
theorem input_read_iff (context : ReceiverContext code) (point : Position 3) :
    point ∈ Tdn12Q6serJoin.inputReadCells context.C context.M context.fields ↔
      ∃ column : Fin context.original.bits.length, point = readLocal context column := by
  change point ∈ Tdn12Q6serJoin.inputReadCells (receiverC code.tiles.length)
    (receiverM code.tiles.length) context.fields ↔ _
  unfold Tdn12Q6serJoin.inputReadCells
  constructor
  · intro member
    obtain ⟨j, bound, rfl⟩ := Finset.mem_image.mp member
    have hj : j < context.original.bits.length := by
      rw [context.word_eq]
      exact Finset.mem_range.mp bound
    refine ⟨⟨j, hj⟩, ?_⟩
    unfold readLocal
    rw [bitAt_original context ⟨j, hj⟩]
  · rintro ⟨column, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨column.val, ?_, ?_⟩
    · apply Finset.mem_range.mpr
      rw [← context.word_eq]
      exact column.isLt
    · unfold readLocal
      rw [bitAt_original context column]

/-- Every original-column read is literally present in receiverNeeds. -/
theorem readNeed_mem (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    readNeed context column ∈ receiverNeeds hcode hseed context .q6 := by
  unfold receiverNeeds
  apply List.mem_map.mpr
  refine ⟨readLocal context column, ?_, rfl⟩
  apply Finset.mem_toList.mpr
  have member := (input_read_iff context (readLocal context column)).mpr ⟨column, rfl⟩
  simp only [Tdn12Q6serJoin.entryOcc, Finset.mem_union]
  tauto

/-- Classify a requested read-cut position through the exact original word. -/
theorem read_cut_classification (context : ReceiverContext code) (need : Need)
    (point : Position 3)
    (read : point ∈ Tdn12Q6serJoin.inputReadCells context.C context.M context.fields)
    (site : need.position = context.place point) :
    ∃ column : Fin context.original.bits.length, need.position = readSite context column := by
  obtain ⟨column, same⟩ := (input_read_iff context point).mp read
  exact ⟨column, site.trans (congrArg context.place same)⟩

/-! Literal complete source moves; no occurrence is assumed registered. -/

/-- The exact source spelling of the structural station key at its actual pass. -/
def stationKey (pass : Fin 12) (parity bit : Bool) : PhysicalTile 3 String :=
  R5Lift1J.relabel R5TdnStructJ.spellG
    (R5Lift1J.relabel (R5TdnStructJ.tag pass parity bit) (R5TdnStructJ.keyL parity))

/-- At TDN.12 this is the already defined whole native key tile. -/
theorem stationKey_last (parity bit : Bool) :
    stationKey R5NativeKeyParams.lastPass parity bit = R5NativeKeyParams.keySource parity bit := by
  simp only [stationKey, R5Lift1J.relabel_relabel,
    R5TdnStructJ.spellG_comp_tag, R5TdnStructJ.keyL_spell]

/-- Existing native template membership, transported by template_source only. -/
theorem source_key_mem (pass : Fin 12) (parity bit : Bool) :
    (R5NativeKeyParams.keySourceCell bit, stationKey pass parity bit) ∈
      R5TdnStructJ.srcStation pass parity bit := by
  have member := R5TdnStructJ.key_mem_template (R5Lift1J.relabel R5TdnStructJ.spellG)
    pass parity 0 bit
  rw [R5TdnStructJ.template_source] at member
  simpa [stationKey, translateMove, Position.translate] using member

/-- The native key, using the source column, spelling, and outer tile frame. -/
def stationReadMove (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) : StringMove :=
  (Position.translate (columnOrigin word.bits.length column.val)
      (R5NativeKeyParams.keySourceCell (word.bits.get column)),
    plainTile turn (stationKey pass parity (word.bits.get column)))

theorem stationReadMove_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    stationReadMove word pass parity column turn ∈
      (SourcePiece.tdnStation word pass parity column).moves turn := by
  unfold SourcePiece.moves shiftMoves stationReadMove
  apply List.mem_map.mpr
  refine ⟨(Position.translate (columnOrigin word.bits.length column.val)
      (R5NativeKeyParams.keySourceCell (word.bits.get column)),
    stationKey pass parity (word.bits.get column)), ?_, rfl⟩
  exact List.mem_map.mpr ⟨_, source_key_mem pass parity (word.bits.get column), rfl⟩

/-- A genuine source-list ordinal, retaining equality of the complete move. -/
theorem stationReadMove_index (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    ∃ index : Fin ((SourcePiece.tdnStation word pass parity column).moves turn).length,
      ((SourcePiece.tdnStation word pass parity column).moves turn).get index =
        stationReadMove word pass parity column turn :=
  List.mem_iff_get.mp (stationReadMove_mem word pass parity column turn)

/-! Only the actual handoff word and frame are used in the transport. -/

theorem incoming_bits_frame (context : ReceiverContext code) (gate : Occurrence)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame)) :
    context.original.bits = word.bits ∧
      context.firstFrame = gate.frame.shift (pos 0 17 (-7)) := by
  obtain ⟨other, otherPass, otherParity, otherPiece, bits⟩ := R5StarReceiverInput.handoff_q6 target
  have same : word = other := (SourcePiece.tdnRoute.inj (piece.symm.trans otherPiece)).1
  obtain ⟨_, _, _, _, frame⟩ := R5StarPredSeams.handoff_q6_frame target
  exact ⟨bits.trans (congrArg WordVersion.bits same.symm), frame⟩

/-- The actual Q6 target fixes TDN.12 and the predecessor's even parity. -/
theorem incoming_last_pass (context : ReceiverContext code) (gate : Occurrence)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame)) :
    pass = R5NativeKeyParams.lastPass ∧ parity = false := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp at target
  · rename_i final
    simp only [Option.some.injEq, HandoffTarget.q6.injEq] at target
    refine ⟨Fin.ext ?_, ?_⟩
    · change pass.val = 11
      have bound := pass.isLt
      omega
    · cases parity with
      | false => rfl
      | true => exact Bool.noConfusion target.2.1

/-- The handoff shift is exactly the native station-key height and shear. -/
theorem read_cell_shift (length column : Nat) (bound : column < length) (bit : Bool) :
    pos 0 17 (-7) + PassDriverChain.cp (column : Int)
      (ProbeRowReset.posCell (Q6serGen.readGuard bit)) =
      Position.translate (columnOrigin length column) (R5NativeKeyParams.keySourceCell bit) := by
  rw [R5StarFupLinks.columnOrigin_eq bound]
  cases bit <;> funext axis <;> fin_cases axis <;>
    simp [R5NativeKeyParams.keySourceCell, PassDriverChain.cp, PassDriverChain.cellPos,
      PassDriverChain.addCell, PassDriverChain.col, ProbeRowReset.posCell,
      Q6serGen.readGuard, Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- Preserve the given handoff's actual word/pass/parity, the corresponding original
column and bit, and an exact source-list index of its whole native key move. -/
theorem incoming_read_station_index (context : ReceiverContext code) (gate : Occurrence)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (column : Fin context.original.bits.length) :
    ∃ sourceColumn : Fin word.bits.length,
      sourceColumn.val = column.val ∧
      word.bits.get sourceColumn = context.original.bits.get column ∧
      ∃ index : Fin ((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).length,
        ((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).get index =
          stationReadMove word pass parity sourceColumn gate.frame.turn ∧
        gate.frame.place
          (((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).get index).1 =
          readSite context column := by
  obtain ⟨bits, frame⟩ := incoming_bits_frame context gate word pass parity piece target
  let sourceColumn : Fin word.bits.length := ⟨column.val, by rw [← bits]; exact column.isLt⟩
  have sameBit : word.bits.get sourceColumn = context.original.bits.get column :=
    (R5StarPredCell.get_congr_list bits column sourceColumn rfl).symm
  obtain ⟨index, sameMove⟩ := stationReadMove_index word pass parity sourceColumn gate.frame.turn
  refine ⟨sourceColumn, rfl, sameBit, index, sameMove, ?_⟩
  rw [sameMove]
  unfold stationReadMove readSite readLocal
  rw [← R5StarPredSeams.firstFrame_place, frame, R5StarPredSeams.frame_shift_place]
  change gate.frame.place (Position.translate (columnOrigin word.bits.length sourceColumn.val)
    (R5NativeKeyParams.keySourceCell (word.bits.get sourceColumn))) = _
  rw [sameBit]
  exact congrArg gate.frame.place
    (read_cell_shift word.bits.length sourceColumn.val sourceColumn.isLt
      (context.original.bits.get column)).symm

/-- Existential form convenient for the actual outgoingReceiver edge assembly. -/
theorem incoming_read_source (context : ReceiverContext code) (gate : Occurrence)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (column : Fin context.original.bits.length) :
    ∃ (word : WordVersion) (pass : Fin 12) (parity : Bool),
      gate.source = .tdnRoute word pass parity ∧
      ∃ (sourceColumn : Fin word.bits.length)
        (index : Fin ((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).length),
        gate.frame.place
          (((SourcePiece.tdnStation word pass parity sourceColumn).moves gate.frame.turn).get index).1 =
          readSite context column := by
  obtain ⟨word, pass, parity, piece, _⟩ := R5StarPredSeams.handoff_q6_frame target
  obtain ⟨sourceColumn, _, _, index, _, site⟩ :=
    incoming_read_station_index context gate word pass parity piece target column
  exact ⟨word, pass, parity, piece, sourceColumn, index, site⟩

end
end Tile.Section4.Round3.R5StarIncomingReadGeometry


namespace Tile.Section4.Round3.R5StarIncomingReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarOutgoingSource
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarTdnIndexedWriters R5StarIncomingReadGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A literal station source index is realized by an actual earlier
registration before the retained completed gate; both recipe receipts
come from that same tower. No writer receipt is assumed. -/
theorem incoming_station_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (context : ReceiverContext code) (gate : Occurrence)
    (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (target : gate.source.handoff gate.frame = some (.q6 context.original true context.firstFrame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (gateRef : context.gate = gate.ref)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (column : Fin word.bits.length)
    (index : Fin ((SourcePiece.tdnStation word pass parity column).moves gate.frame.turn).length)
    (need : Need)
    (site : gate.frame.place
        (((SourcePiece.tdnStation word pass parity column).moves gate.frame.turn).get index).1 =
      need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  obtain ⟨a, ha, writer, hs, hw, hf, hi⟩ :=
    station_writer_before_route T p (hc ▸ hp) gate registered word pass parity piece column index
  have earlier : history.rank a < history.rank c := lt_trans ha hp
  have sameContext : writer.source.context = gate.source.context := by
    rw [hw, piece] <;> rfl
  have writerSite : writer.position = need.position :=
    (station_writer_position writer word pass parity column gate.frame index hw hf hi).trans site
  refine ⟨{
    recipe := .incoming context .q6 need True.intro gate writer target last gateRef
      sameContext hf writerSite
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source equal
    have same : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj equal
    exact ⟨a, earlier, hs.trans same⟩
  · intro source member
    simp only [Recipe.auxiliary, List.mem_singleton] at member
    subst source
    exact ⟨p, hp, registered⟩

/-- The real outgoingReceiver edge supplies both the earlier gate and
its completed-pass station writer for any original input read column. -/
theorem incoming_read_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (readColumn : Fin context.original.bits.length) (need : Need)
    (site : need.position = readSite context readColumn) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6) need) := by
  have first : column.val = 0 ∧ index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  obtain ⟨p, hp, _, predecessor⟩ := edgeData.2.2 m parent
  rw [registered] at predecessor
  generalize beforeSource : (prevOf T c hc p hp).source = source at predecessor
  cases predecessor with
  | receiver _ before _ successor =>
    cases successor with
    | q6 col old current next => omega
    | q6Column oldColumn currentColumn old current next last zero => omega
  | outgoingReceiver gate _ _ _ target last gateRef zeroColumn zero =>
    obtain ⟨word, pass, parity, piece, sourceColumn, sourceIndex, sourceSite⟩ :=
      incoming_read_source context gate target readColumn
    exact incoming_station_cover T c hc p hp context gate beforeSource target last gateRef
      word pass parity piece sourceColumn sourceIndex need (sourceSite.trans site.symm)

/-- The literal original-column read cut has an actual incoming receipt. -/
theorem incoming_read_need_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (readColumn : Fin context.original.bits.length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      (readNeed context readColumn)) :=
  incoming_read_cover T c hc reg edgeData context column index registered entry
    m parent readColumn _ rfl

/-- The caller's exact unchanged need index, on the original read-site branch. -/
theorem incoming_read_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (readColumn : Fin context.original.bits.length)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position =
      readSite context readColumn) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) :=
  incoming_read_cover T c hc reg edgeData context column index registered entry
    m parent readColumn _ site

/-- The exact original inputReadCells arm can be used without choosing
an arbitrary column or asserting an output bit. -/
theorem incoming_read_cut_branch {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (i : Fin (needs hcode hseed (.receiver context .q6)).length)
    (point : Position 3)
    (read : point ∈ Tdn12Q6serJoin.inputReadCells context.C context.M context.fields)
    (site : ((needs hcode hseed (.receiver context .q6)).get i).position = context.place point) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
      ((needs hcode hseed (.receiver context .q6)).get i)) := by
  obtain ⟨readColumn, same⟩ := read_cut_classification context _ point read site
  exact incoming_read_branch T c hc reg edgeData context column index registered entry
    m parent i readColumn same

/-- Every literal original read column is an inhabited unchanged need
with its actual source recipe; the requested-index branch remains separate. -/
theorem incoming_read_exists {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c)
    (edgeData : EdgeData (raw := raw) (prevOf T c hc) reg)
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (registered : reg.source = .receiver context (.q6 column index))
    (entry : IsEntry reg.source)
    (m : Nat) (parent : (raw.parent c).atom.ref = .birth m)
    (readColumn : Fin context.original.bits.length) :
    ∃ i : Fin (needs hcode hseed (.receiver context .q6)).length,
      (needs hcode hseed (.receiver context .q6)).get i = readNeed context readColumn ∧
      Nonempty (SourceCover (prevOf T c hc) (.receiver context .q6)
        ((needs hcode hseed (.receiver context .q6)).get i)) := by
  have member : readNeed context readColumn ∈ needs hcode hseed (.receiver context .q6) := by
    simpa only [needs] using readNeed_mem (hcode := hcode) (hseed := hseed) context readColumn
  obtain ⟨i, same⟩ := List.mem_iff_get.mp member
  refine ⟨i, same, ?_⟩
  rw [same]
  exact incoming_read_need_cover T c hc reg edgeData context column index registered entry
    m parent readColumn

#check incoming_read_branch
#check incoming_read_cut_branch
#print axioms incoming_station_cover
#print axioms incoming_read_cover
#print axioms incoming_read_need_cover
#print axioms incoming_read_branch
#print axioms incoming_read_cut_branch
#print axioms incoming_read_exists

end Tile.Section4.Round3.R5StarIncomingReadCover
