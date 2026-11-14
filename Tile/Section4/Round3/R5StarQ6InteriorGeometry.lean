/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
an earlier draft: cp34 source-derived Q6 geometry.
Original source pin: 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Verified by the designated CHECK: EXIT0, errors0, sorry0, allowed axioms,
18.81s. Original statement targets and full source nodes are retained.
This is a SourceRegistration branch producer; total SourceRegistration remains open.
-/
import Tile.Section4.Round3.R5StarQ6StationContact
import Tile.Section4.Round3.R5StarPredSeams

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6InteriorGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Checker.TreeStock (pos zm)
open R5StarSource R5StarOutgoingSource R5StarPredCell
open R5StarAdm0 R5StarAdm0.SourceMaterial
open R5StarQ6StationRoute R5StarQ6StationContact
open OwnedFrame (turnJ)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-! The exact receiver list, with both halves of every move retained. -/

theorem q6_moves_eq (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    context.q6Moves column =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).map (fun move =>
          (context.place (Position.translate
            (stationOrigin PassDriverQ6ser.q6serDriver context.original.bits.length column.val)
            move.1), frameTile context.turn move.2)) := by
  unfold ReceiverContext.q6Moves
  simp only [q6SourcePiece, if_true, List.map_map, Function.comp_def]
  rfl

theorem q6_length (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    (context.q6Moves column).length =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
  rw [q6_moves_eq, List.length_map]

theorem q6_get (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    (context.q6Moves column).get index =
      (context.place (Position.translate
        (stationOrigin PassDriverQ6ser.q6serDriver context.original.bits.length column.val)
        ((route (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column))[index.val]'
            (by rw [← q6_length]; exact index.isLt)).1),
       frameTile context.turn
        ((route (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column))[index.val]'
            (by rw [← q6_length]; exact index.isLt)).2) := by
  have typedBound : index.val <
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact index.isLt
  rw [List.get_eq_getElem, List.getElem_eq_iff]
  simp only [q6_moves_eq, List.getElem?_map,
    List.getElem?_eq_getElem typedBound, Option.map_some]

/-- The source's suffix-indexed origin, evaluated from Driver.origin.
No forward pitch is an input to the proof. -/
theorem q6_origin (length column : Nat) (bound : column < length) :
    stationOrigin PassDriverQ6ser.q6serDriver length column =
      pos (32 * (column : Int)) 0 0 := by
  have subtract : ((length - 1 - column : Nat) : Int) =
      ((length - 1 : Nat) : Int) - (column : Int) := by omega
  funext axis
  fin_cases axis <;>
    simp [stationOrigin, Position.translate, PassDriver.Driver.origin_apply,
      PassDriverQ6ser.q6serDriver, pos, subtract] <;> ring

/-- The installed tile turn is the direction map of the same affine frame. -/
theorem frame_nbr (frame : NativeFrame) (point : Position 3) (direction : Direction 3) :
    nbr (frame.place point) (turnJ frame.turn direction) =
      frame.place (nbr point direction) := by
  change (QuarterTurn.rotateDirection (QT.rhoPow frame.turn.val) direction).step +
      (frame.origin + QuarterTurn.rotatePosition (QT.rhoPow frame.turn.val) point) =
    frame.origin + QuarterTurn.rotatePosition (QT.rhoPow frame.turn.val)
      (direction.step + point)
  rw [QuarterTurn.rotateDirection_step, QuarterTurn.rotatePosition_add]
  abel

theorem place_nbr (context : ReceiverContext code) (point : Position 3)
    (direction : Direction 3) :
    nbr (context.place point) (turnJ context.turn direction) =
      context.place (nbr point direction) := by
  have result := frame_nbr context.firstFrame point direction
  have turn : context.firstFrame.turn = context.turn := rfl
  rw [turn, R5StarPredSeams.firstFrame_place, R5StarPredSeams.firstFrame_place] at result
  exact result

theorem place_shift_nbr (context : ReceiverContext code) (offset point : Position 3)
    (direction : Direction 3) :
    nbr (context.place (Position.translate offset point)) (turnJ context.turn direction) =
      context.place (Position.translate offset (nbr point direction)) := by
  rw [place_nbr]
  apply congrArg context.place
  change direction.step + (offset + point) = offset + (direction.step + point)
  abel

/-! The input neighbour is the existing source predecessor cell. -/

theorem q6_input_pred (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    nbr ((context.q6Moves column).get index).1
        (turnJ context.turn (inDir (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column) index.val)) =
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).predCell := by
  obtain ⟨k, bound⟩ := index
  have typedBound : k < (route (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact bound
  rw [q6_get]
  dsimp only [Prod.fst]
  rw [place_shift_nbr]
  change context.place (Position.translate
      (stationOrigin PassDriverQ6ser.q6serDriver context.original.bits.length column.val)
      (nbr ((route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column))[k]).1
        (inDir (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column) k))) =
    receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column ⟨k, bound⟩)
  cases k with
  | succ k =>
      rw [nbr_in _ _ k typedBound, receiverPred, dif_pos (Nat.zero_lt_succ k), q6_get]
      rfl
  | zero =>
      rw [route_zero]
      have localInput : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by
        funext axis
        fin_cases axis <;> rfl
      change context.place (Position.translate
          (stationOrigin PassDriverQ6ser.q6serDriver context.original.bits.length column.val)
          (nbr (pos (-1) 1 1) zm)) = _
      rw [localInput, receiverPred, dif_neg (Nat.lt_irrefl 0)]
      by_cases positive : 0 < column.val
      · rw [dif_pos positive]
        let previous : Fin context.original.bits.length :=
          ⟨column.val - 1, by have := column.isLt; omega⟩
        have lengthPositive : 0 < (context.q6Moves previous).length := by
          rw [q6_length]
          have := len_gt (q6StateBefore context.original.bits previous.val)
            (context.original.bits.get previous)
          omega
        let last : Fin (context.q6Moves previous).length :=
          ⟨(context.q6Moves previous).length - 1, by omega⟩
        change _ = lastCell context.gatePosition (context.q6Moves previous)
        rw [lastCell_of_last last (by dsimp [last]; omega), q6_get]
        have lastTyped : last.val + 1 =
            (route (q6StateBefore context.original.bits previous.val)
              (context.original.bits.get previous)).length := by
          rw [← q6_length]
          dsimp [last]
          omega
        rw [route_last _ _ last.val _ lastTyped]
        dsimp only [Prod.fst]
        apply congrArg context.place
        rw [q6_origin _ _ column.isLt, q6_origin _ _ previous.isLt]
        have previousVal : (previous.val : Int) = (column.val : Int) - 1 := by
          dsimp [previous]
          omega
        funext axis
        fin_cases axis <;> simp [Position.translate, pos, previousVal] <;> ring
      · rw [dif_neg positive]
        have zero : column.val = 0 := by omega
        rw [q6_origin _ _ column.isLt, zero]
        change context.place (Position.translate (pos (32 * (0 : Int)) 0 0)
          (pos (-1) 1 0)) = context.place (pos (-1) 1 0)
        congr 1
        funext axis
        fin_cases axis <;> rfl

theorem q6_input_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    nbr ((context.q6Moves column).get index).1
        (turnJ context.turn (inDir (q6StateBefore context.original.bits column.val)
          (context.original.bits.get column) index.val)) ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  rw [q6_input_pred]
  exact predCell_mem_Blk _

/-! EN's untaken branch is the literal original input read guard. -/

theorem en_other_neighbor (state : Q6StructuralState.State) (bit : Bool)
    (bound : 4 < (route state bit).length) :
    nbr ((route state bit)[4]).1 (enOther bit) = Q6serGen.readGuard bit := by
  rw [route_four]
  cases bit <;> funext axis <;> fin_cases axis <;> rfl

theorem original_read_mem (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    Position.translate
        (stationOrigin PassDriverQ6ser.q6serDriver context.original.bits.length column.val)
        (Q6serGen.readGuard (context.original.bits.get column)) ∈
      Tdn12Q6serJoin.entryOcc context.C context.M context.fields := by
  have sameBit : Tdn12Q6serJoin.bitAt context.fields column.val =
      context.original.bits.get column := by
    unfold Tdn12Q6serJoin.bitAt
    rw [← context.word_eq, List.getElem?_eq_getElem column.isLt]
    rfl
  have listed : PassDriverChain.cp (column.val : Int)
      (ProbeRowReset.posCell (Q6serGen.readGuard (context.original.bits.get column))) ∈
      Tdn12Q6serJoin.inputReadCells context.C context.M context.fields := by
    unfold Tdn12Q6serJoin.inputReadCells
    apply Finset.mem_image.mpr
    refine ⟨column.val, ?_, ?_⟩
    · apply Finset.mem_range.mpr
      exact Nat.lt_of_lt_of_eq column.isLt (congrArg List.length context.word_eq)
    · exact congrArg (fun bit => PassDriverChain.cp (column.val : Int)
        (ProbeRowReset.posCell (Q6serGen.readGuard bit))) sameBit
  have samePosition : Position.translate
      (stationOrigin PassDriverQ6ser.q6serDriver context.original.bits.length column.val)
      (Q6serGen.readGuard (context.original.bits.get column)) =
      PassDriverChain.cp (column.val : Int)
        (ProbeRowReset.posCell (Q6serGen.readGuard (context.original.bits.get column))) := by
    rw [q6_origin _ _ column.isLt]
    cases context.original.bits.get column <;> funext axis <;> fin_cases axis <;>
      simp [Position.translate, Q6serGen.readGuard, PassDriverChain.cp,
        PassDriverChain.cellPos, PassDriverChain.addCell, PassDriverChain.col,
        ProbeRowReset.posCell, pos]
  rw [samePosition]
  simp only [Tdn12Q6serJoin.entryOcc, Finset.mem_union]
  tauto

theorem q6_entry_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) (point : Position 3)
    (member : point ∈ Tdn12Q6serJoin.entryOcc context.C context.M context.fields) :
    context.place point ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  change context.place point ∈
    (needs hcode hseed (.receiver context .q6)).map Need.position
  unfold needs
  have need : (⟨.cut, context.place point⟩ : Need) ∈
      receiverNeeds hcode hseed context .q6 := by
    unfold receiverNeeds
    exact List.mem_map.mpr ⟨point, Finset.mem_toList.mpr member, rfl⟩
  exact List.mem_map.mpr ⟨_, need, rfl⟩

theorem q6_wrong_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) (atEN : index.val = 4) :
    nbr ((context.q6Moves column).get index).1
        (turnJ context.turn (enOther (context.original.bits.get column))) ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  rw [q6_get]
  dsimp only [Prod.fst]
  have bound : index.val < (route (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact index.isLt
  have neighbor : nbr ((route (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column))[index.val]).1
      (enOther (context.original.bits.get column)) =
      Q6serGen.readGuard (context.original.bits.get column) := by
    simpa only [atEN] using en_other_neighbor
      (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column) (by omega)
  rw [place_shift_nbr, neighbor]
  exact q6_entry_mem_blocked context column index _ (original_read_mem context column)

end
end Tile.Section4.Round3.R5StarQ6InteriorGeometry

/- Audit commands used by the designated CHECK. -/
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_moves_eq
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_moves_eq
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_length
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_length
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_get
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_get
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_origin
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_origin
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.frame_nbr
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.frame_nbr
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.place_nbr
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.place_nbr
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.place_shift_nbr
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.place_shift_nbr
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_input_pred
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_input_pred
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_input_mem_blocked
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_input_mem_blocked
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.en_other_neighbor
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.en_other_neighbor
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.original_read_mem
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.original_read_mem
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_entry_mem_blocked
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_entry_mem_blocked
#check Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_wrong_mem_blocked
#print axioms Tile.Section4.Round3.R5StarQ6InteriorGeometry.q6_wrong_mem_blocked

