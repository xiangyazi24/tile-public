/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarPredCell
import Tile.Section4.Round3.R5StarChainRender
import Tile.Section4.Round3.R5StarIntakeChain
import Tile.Section4.Round3.PassDriverChainData

/-!
# Original CHAIN indices and strict source prefixes

Every global index is decomposed in the original piece list, retaining its
full move and exact ordinal. Prefix statements apply to that same index.
These are the indexing adapters needed by the CHAIN fork-blocker proof.
-/

set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarChainForkGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarSource R5StarAdm0 R5StarAdm0.SourceMaterial
open P5TDrivers (pmS routeS)

abbrev Piece := Q6serGen.CKind × Int
abbrev PMove := PhysicalMove 3 String

/-- Appending the actual source pieces appends their actual full moves. -/
theorem routeS_append (side : Fin 4) (front rest : List Piece) :
    routeS side (front ++ rest) = routeS side front ++ routeS side rest := by
  induction front with
  | nil => rfl
  | cons piece front ih =>
    simp only [List.cons_append, routeS, ih, List.append_assoc]

/-- An arbitrary actual flattened index retains its source-piece ordinal
and complete move, rather than being identified by physical position. -/
theorem route_index (side : Fin 4) (pieces : List Piece)
    (index : Fin (routeS side pieces).length) :
    ∃ (before : List Piece) (piece : Piece) (after : List Piece)
      (slot : Fin (pmS side piece).length),
      pieces = before ++ piece :: after ∧
      index.val = (routeS side before).length + slot.val ∧
      (routeS side pieces).get index = (pmS side piece).get slot := by
  induction pieces with
  | nil =>
    have impossible := index.isLt
    change index.val < 0 at impossible
    omega
  | cons piece rest ih =>
    by_cases inside : index.val < (pmS side piece).length
    · let slot : Fin (pmS side piece).length := ⟨index.val, inside⟩
      refine ⟨[], piece, rest, slot, rfl, ?_, ?_⟩
      · simp only [routeS, List.length_nil, Nat.zero_add]
        rfl
      · have atOption : (routeS side (piece :: rest))[index.val]? =
          some ((pmS side piece).get slot) := by
          change (pmS side piece ++ routeS side rest)[index.val]? = _
          rw [List.getElem?_append_left inside, List.getElem?_eq_getElem inside]
          rfl
        exact Option.some.inj ((List.getElem?_eq_getElem index.isLt).symm.trans atOption)
    · have afterHead : (pmS side piece).length ≤ index.val := by omega
      let tailIndex : Fin (routeS side rest).length :=
        ⟨index.val - (pmS side piece).length, by
          have length : (routeS side (piece :: rest)).length =
              (pmS side piece).length + (routeS side rest).length :=
            List.length_append
          have bound := Nat.lt_of_lt_of_eq index.isLt length
          omega⟩
      obtain ⟨before, current, after, slot, piecesEq, ordinal, node⟩ := ih tailIndex
      refine ⟨piece :: before, current, after, slot, ?_, ?_, ?_⟩
      · exact congrArg (List.cons piece) piecesEq
      · have offset : index.val = (pmS side piece).length + tailIndex.val := by
          dsimp [tailIndex]
          omega
        simp only [routeS, List.length_append]
        rw [offset, ordinal]
        omega
      · have atOption : (routeS side (piece :: rest))[index.val]? =
            some ((routeS side rest).get tailIndex) := by
          change (pmS side piece ++ routeS side rest)[index.val]? = _
          rw [List.getElem?_append_right afterHead]
          change (routeS side rest)[tailIndex.val]? = _
          exact List.getElem?_eq_getElem tailIndex.isLt
        exact (Option.some.inj
          ((List.getElem?_eq_getElem index.isLt).symm.trans atOption)).trans node

variable {code : CanonicalTargetCode 2}

/-- The pre-existing receiver CHAIN map, with both move components intact. -/
theorem chain_moves_eq (context : ReceiverContext code) :
    context.chainMoves =
      (routeS context.side (receiverChainPieces context)).map
        (fun move => (context.place move.1, move.2)) := by
  unfold ReceiverContext.chainMoves receiverChainPieces P5TDrivers.walkMovesS
  rfl

/-- Every given actual CHAIN index has the original full piece-writer
metadata. There is no assumed classifier or global-ordinal equation. -/
theorem chain_index_piece (context : ReceiverContext code)
    (index : Fin context.chainMoves.length) :
    ∃ kind column ordinal, chainPieceWriter context kind column ordinal index := by
  let rawIndex : Fin (routeS context.side (receiverChainPieces context)).length :=
    ⟨index.val, by
      have length : context.chainMoves.length =
          (routeS context.side (receiverChainPieces context)).length :=
        (congrArg List.length (chain_moves_eq context)).trans (List.length_map _)
      exact Nat.lt_of_lt_of_eq index.isLt length⟩
  obtain ⟨before, piece, after, slot, piecesEq, ordinal, rawNode⟩ :=
    route_index context.side (receiverChainPieces context) rawIndex
  have atOption : context.chainMoves[index.val]? =
      some (context.place ((routeS context.side (receiverChainPieces context)).get rawIndex).1,
        ((routeS context.side (receiverChainPieces context)).get rawIndex).2) := by
    have sourceEq := congrArg (fun moves : List PMove => moves[index.val]?)
      (chain_moves_eq context)
    refine sourceEq.trans ?_
    rw [List.getElem?_map, List.getElem?_eq_getElem rawIndex.isLt]
    rfl
  have node := Option.some.inj ((List.getElem?_eq_getElem index.isLt).symm.trans atOption)
  rw [rawNode] at node
  refine ⟨piece.1, piece.2, slot.val, before, after, piecesEq, ordinal,
    (pmS context.side piece).get slot, ?_, node⟩
  exact List.getElem?_eq_getElem slot.isLt

/-- A move in an earlier actual source piece lies in the strict prefix of
the GIVEN current index. The exact ordinal is retained, not discarded. -/
theorem earlier_piece_prior (context : ReceiverContext code)
    (index : Fin context.chainMoves.length)
    (front middle back : List Piece) (early current : Piece)
    (piecesEq : receiverChainPieces context =
      (front ++ early :: middle) ++ current :: back)
    (slot : Fin (pmS context.side current).length)
    (ordinal : index.val =
      (routeS context.side (front ++ early :: middle)).length + slot.val)
    (move : PMove) (member : move ∈ pmS context.side early) :
    context.place move.1 ∈ (context.chainMoves.take index.val).map Prod.fst := by
  have earlier : move ∈ routeS context.side (front ++ early :: middle) := by
    rw [routeS_append]
    change move ∈ routeS context.side front ++
      (pmS context.side early ++ routeS context.side middle)
    exact List.mem_append_right _ (List.mem_append_left _ member)
  have bound : (routeS context.side (front ++ early :: middle)).length ≤ index.val := by
    rw [ordinal]
    omega
  have prior : move ∈ (routeS context.side (receiverChainPieces context)).take index.val := by
    rw [piecesEq, routeS_append, List.take_append, List.take_of_length_le bound]
    exact List.mem_append_left _ earlier
  have mappedPrior : context.place move.1 ∈
      (((routeS context.side (receiverChainPieces context)).map
        (fun move => (context.place move.1, move.2))).take index.val).map Prod.fst := by
    rw [← List.map_take, List.map_map]
    exact List.mem_map.mpr ⟨move, prior, rfl⟩
  exact Eq.mpr (congrArg (fun moves : List PMove =>
    context.place move.1 ∈ (moves.take index.val).map Prod.fst)
    (chain_moves_eq context)) mappedPrior

/-- The original strict source prefix is already part of this same role's
blocked set; no independent occupancy or material assumption is used. -/
theorem prior_mem_Blk {hcode : code.Valid} {hseed : code.seed.length = 1}
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (point : Position 3)
    (prior : point ∈ (context.chainMoves.take index.val).map Prod.fst) :
    point ∈ (AuthSource.receiver context (.chain index) : AuthSource code hcode hseed).Blk := by
  simp only [AuthSource.Blk, AuthSource.prior,
    R5StarPredCell.receiverPrior, R5StarPredCell.cellsBefore,
    List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr prior)


/-- The installed piece schedule has no repeated source piece. -/
theorem chain_pieces_nodup (context : ReceiverContext code) :
    (receiverChainPieces context).Nodup := by
  have full := PassDriverChain.nodup_full context.C context.M
  have eqFull : PassDriverChain.full context.C context.M =
      receiverChainPieces context ++ [(.X,(context.C : Int)-context.M)] := by
    simp only [PassDriverChain.full, receiverChainPieces, List.cons_append,
      List.append_assoc]
  rw [eqFull] at full
  exact (List.nodup_append.mp full).1

/-- A source piece in a nodup schedule determines its original prefix. -/
theorem piece_prefix_unique {α : Type} (left right : List α) (piece : α)
    (tail tail' : List α) (unique : (left ++ piece :: tail).Nodup)
    (same : left ++ piece :: tail = right ++ piece :: tail') : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons head rest =>
      have eqHead : piece = head := (List.cons.inj same).1
      have eqTail : tail = rest ++ piece :: tail' := (List.cons.inj same).2
      have absent := (List.nodup_cons.mp unique).1
      apply False.elim
      apply absent
      rw [eqTail]
      exact List.mem_append_right _ List.mem_cons_self
  | cons head left ih =>
    cases right with
    | nil =>
      have eqHead : head = piece := (List.cons.inj same).1
      have absent := (List.nodup_cons.mp unique).1
      apply False.elim
      apply absent
      rw [eqHead]
      exact List.mem_append_right _ List.mem_cons_self
    | cons head' right =>
      have eqHead := (List.cons.inj same).1
      have eqTail := (List.cons.inj same).2
      exact congrArg₂ List.cons eqHead
        (ih right (List.nodup_cons.mp unique).2 eqTail)

/-- Existing writer metadata fixes the actual current index. The schedule
uniqueness reconciles it with the earlier-piece decomposition internally. -/
theorem writer_earlier_piece_prior (context : ReceiverContext code)
    (index : Fin context.chainMoves.length) (kind : Q6serGen.CKind)
    (column : Int) (ordinal : Nat)
    (writer : chainPieceWriter context kind column ordinal index)
    (front middle back : List Piece) (early : Piece)
    (piecesEq : receiverChainPieces context =
      (front ++ early :: middle) ++ (kind,column) :: back)
    (move : PMove) (member : move ∈ pmS context.side early) :
    context.place move.1 ∈ (context.chainMoves.take index.val).map Prod.fst := by
  obtain ⟨before, after, original, offset, sourceMove, sourceAt, _⟩ := writer
  have prefixEq : before = front ++ early :: middle :=
    piece_prefix_unique before (front ++ early :: middle) (kind,column) after back
      (original ▸ chain_pieces_nodup context) (original.symm.trans piecesEq)
  have inside : ordinal < (pmS context.side (kind,column)).length := by
    by_contra outside
    have empty := List.getElem?_eq_none (Nat.le_of_not_gt outside)
    rw [empty] at sourceAt
    cases sourceAt
  apply earlier_piece_prior context index front middle back early (kind,column)
    piecesEq ⟨ordinal,inside⟩ _ move member
  simpa only [prefixEq] using offset

open PassDriverChain

/-- Zip retains every original source position; roles and cells have the
same checked length, so no source cell disappears from the actual script. -/
private theorem zip_positions (side : Fin 4) (column : Int) :
    ∀ (cells : List Cell) (roles : List G1P5ChainStock.Role),
      cells.length = roles.length →
      (List.zipWith (fun cell role =>
        (cellPos (addCell (col column) cell),
          P5TDrivers.renderS side (G1P5ChainStock.faces role)))
          cells roles).map Prod.fst =
      cells.map (fun cell => cellPos (addCell (col column) cell))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | cell :: cells, role :: roles, h => by
    have ht : cells.length = roles.length := by
      simpa only [List.length_cons, Nat.succ.injEq] using h
    simp only [List.zipWith_cons_cons, List.map_cons]
    exact congrArg (List.cons (cellPos (addCell (col column) cell)))
      (zip_positions side column cells roles ht)

/-- Original full move at any original template cell. -/
theorem piece_cell (context : ReceiverContext code) (kind : Q6serGen.CKind)
    (column : Int) (notExit : kind ≠ .X) (cell : Cell)
    (member : cell ∈ cellsK kind) :
    ∃ move ∈ pmS context.side (kind,column),
      move.1 = cellPos (addCell (col column) cell) := by
  have lengths : (Q6serGen.chainTmpl kind).length =
      (G1P5ChainStock.roles kind).length := by
    have source := G1P5ChainStock.chain_source kind notExit
    simpa only [List.length_map] using congrArg List.length source
  have positions : (pmS context.side (kind,column)).map Prod.fst =
      (cellsK kind).map (fun cell => cellPos (addCell (col column) cell)) := by
    unfold pmS cellsK
    exact zip_positions context.side column _ _
      (by simpa only [List.length_map] using lengths)
  have actual : cellPos (addCell (col column) cell) ∈
      (pmS context.side (kind,column)).map Prod.fst := by
    rw [positions]
    exact List.mem_map_of_mem member
  exact List.mem_map.mp actual

private theorem mtail_ends (n : Nat) :
    ∃ before : List Piece, mtail n = before ++ [(.M,0),(.HE,1)] := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨before,eq⟩ := ih
    exact ⟨(.M,((n+1:Nat):Int)) :: before,
      by simp only [mtail,eq,List.cons_append]⟩

private theorem mtail_pick : ∀ (n k : Nat), k ≤ n →
    ∃ before after : List Piece, mtail n = before ++ (.M,(k:Int)) :: after := by
  intro n
  induction n with
  | zero =>
    intro k bound
    have eq : k = 0 := by omega
    subst k
    exact ⟨[],[(.HE,1)],rfl⟩
  | succ n ih =>
    intro k bound
    by_cases top : k = n+1
    · subst k
      exact ⟨[],mtail n,rfl⟩
    · obtain ⟨before,after,eq⟩ := ih k (by omega)
      exact ⟨(.M,((n+1:Nat):Int)) :: before,after,
        by simp only [mtail,eq,List.cons_append]⟩

private theorem qtail_pick : ∀ (i n : Nat) (column : Int), i ≤ n →
    ∃ before after : List Piece,
      qtail column n = before ++ (.Q,column+(i:Int)) :: after := by
  intro i
  induction i with
  | zero =>
    intro n column _
    cases n with
    | zero => exact ⟨[],[(.TC,column-1)], by simp only [qtail, Nat.cast_zero, add_zero, List.nil_append]⟩
    | succ n => exact ⟨[],qtail (column+1) n, by simp only [qtail, Nat.cast_zero, add_zero, List.nil_append]⟩
  | succ i ih =>
    intro n column bound
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨before,after,eq⟩ := ih n (column+1) (by omega)
      refine ⟨(.Q,column)::before,after,?_⟩
      simp only [qtail,eq,List.cons_append]
      have columnEq : (column+1)+(i:Int) = column+((i+1:Nat):Int) := by omega
      rw [columnEq]

/-- HE's losing fork neighbor is occupied by the earlier original M@0
reader, at the GIVEN parent index and any actual ordinal in this HE piece. -/
theorem he_reader_prior (context : ReceiverContext code)
    (index : Fin context.chainMoves.length) (ordinal : Nat)
    (writer : chainPieceWriter context .HE 1 ordinal index) :
    context.place (cellPos (addCell (col 0) (31,19,-1))) ∈
      (context.chainMoves.take index.val).map Prod.fst := by
  obtain ⟨before,eq⟩ := mtail_ends context.C
  have schedule : receiverChainPieces context =
      (((.P,(context.C:Int)+2)::(.F,(context.C:Int)+1)::before) ++ (.M,0)::[]) ++
      (.HE,1) :: (qtail 2 context.C ++ wtail context.C context.M) := by
    simp only [receiverChainPieces,eq,List.cons_append,List.append_assoc,List.nil_append]
  obtain ⟨move,member,point⟩ := piece_cell context .M 0 (by decide) _ mem_M_reader
  rw [← point]
  exact writer_earlier_piece_prior context index .HE 1 ordinal writer _ [] _ (.M,0)
    schedule move member

/-- Every middle Q's losing xm neighbor is its earlier M reader; the
supplied original global index is retained through the proof. -/
theorem middle_q_reader_prior (context : ReceiverContext code)
    (index : Fin context.chainMoves.length) (ordinal j : Nat)
    (low : 2 ≤ j) (high : j ≤ context.C+1)
    (writer : chainPieceWriter context .Q (j:Int) ordinal index) :
    context.place (cellPos (addCell (col ((j-1:Nat):Int)) (31,19,-1))) ∈
      (context.chainMoves.take index.val).map Prod.fst := by
  obtain ⟨mpre,msuf,meq⟩ := mtail_pick context.C (j-1) (by omega)
  obtain ⟨qpre,qsuf,qeq⟩ := qtail_pick (j-2) context.C 2 (by omega)
  have column : (2:Int)+((j-2:Nat):Int) = (j:Int) := by omega
  rw [column] at qeq
  have schedule : receiverChainPieces context =
      (((.P,(context.C:Int)+2)::(.F,(context.C:Int)+1)::mpre) ++
        (.M,((j-1:Nat):Int)) :: (msuf++qpre)) ++
      (.Q,(j:Int)) :: (qsuf ++ wtail context.C context.M) := by
    simp only [receiverChainPieces,meq,qeq,List.cons_append,List.append_assoc]
  obtain ⟨move,member,point⟩ := piece_cell context .M ((j-1:Nat):Int)
    (by decide) _ mem_M_reader
  rw [← point]
  exact writer_earlier_piece_prior context index .Q (j:Int) ordinal writer _ _ _
    (.M,((j-1:Nat):Int)) schedule move member

/-- The final Q's losing ym neighbor is the earlier original F stop,
not a future return. Its actual global parent index is unchanged. -/
theorem final_q_stop_prior (context : ReceiverContext code)
    (index : Fin context.chainMoves.length) (ordinal : Nat)
    (writer : chainPieceWriter context .Q ((context.C:Int)+2) ordinal index) :
    context.place (cellPos (addCell (col ((context.C:Int)+1)) (32,18,-1))) ∈
      (context.chainMoves.take index.val).map Prod.fst := by
  obtain ⟨qpre,qsuf,qeq⟩ := qtail_pick context.C context.C 2 (by omega)
  have column : (2:Int)+(context.C:Int) = (context.C:Int)+2 := by omega
  rw [column] at qeq
  have schedule : receiverChainPieces context =
      ([((.P : Q6serGen.CKind),(context.C:Int)+2)] ++
        (.F,(context.C:Int)+1) :: (mtail context.C ++ qpre)) ++
      (.Q,(context.C:Int)+2) :: (qsuf ++ wtail context.C context.M) := by
    simp only [receiverChainPieces,qeq,List.cons_append,List.append_assoc,List.nil_append]
  obtain ⟨move,member,point⟩ := piece_cell context .F ((context.C:Int)+1)
    (by decide) _ mem_F_stop
  rw [← point]
  exact writer_earlier_piece_prior context index .Q ((context.C:Int)+2) ordinal writer
    _ _ _ (.F,(context.C:Int)+1) schedule move member

#check @chain_index_piece
#print axioms writer_earlier_piece_prior
#print axioms he_reader_prior
#print axioms middle_q_reader_prior
#print axioms final_q_stop_prior
#check @he_reader_prior
#check @middle_q_reader_prior
#check @final_q_stop_prior
#check @route_index
#print axioms route_index
#check @chain_index_piece
#print axioms chain_index_piece
#check @earlier_piece_prior
#print axioms earlier_piece_prior
#check @prior_mem_Blk
#print axioms prior_mem_Blk

end Tile.Section4.Round3.R5StarChainForkGeometry
