/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
an earlier draft: cp37 source-derived actual terminal Q6 column birth registration.
Original source pin: 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Verified by the designated CHECK: EXIT0, errors0, sorry0, allowed axioms,
20.01s. Original statement targets and full source nodes are retained.
This is a SourceRegistration branch producer; total SourceRegistration remains open.
-/
import Tile.Construction.Prefix.InteriorGeometry
import Tile.Construction.Prefix.ActualBirthFrontier
import Tile.Construction.Invariant.ParentPresent
import Tile.Construction.Select.SeamLifts

set_option autoImplicit false

namespace Tile.Construction.Prefix.ColumnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos yp zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Prefix.StationRoute Tile.Construction.Prefix.StationContact
open Tile.Construction.Prefix.InteriorGeometry
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Spelling
open Tile.Construction.Passes.Out.OutgoingSource (stationOrigin)
open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem q6_length_pos (context : ReceiverContext code)
    (column : Fin context.original.bits.length) :
    0 < (context.q6Moves column).length := by
  rw [q6_length]
  have bound := len_gt (q6StateBefore context.original.bits column.val)
    (context.original.bits.get column)
  omega

/-- The next state is computed from the same original prefix and literal bit. -/
theorem stateBefore_succ (word : List Bool) (column : Fin word.length) :
    q6StateBefore word (column.val + 1) =
      (step (q6StateBefore word column.val) (word.get column)).2 := by
  unfold q6StateBefore
  rw [List.take_add_one, List.getElem?_eq_getElem column.isLt,
    Option.toList_some, q6Run_append] <;> rfl

/-- Exact old terminal node, including its whole installed tile. -/
theorem q6_terminal_node (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (terminal : index.val + 1 = (context.q6Moves column).length) :
    (context.q6Moves column).get index =
      (context.place (Position.translate
        (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
            context.original.bits.length column.val)
        (pos 31 1 0)),
       frameTile context.turn (forkTile true
         (q6StateBefore context.original.bits column.val) (context.original.bits.get column))) := by
  have typedBound : index.val <
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact index.isLt
  have typedLast : index.val + 1 =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact terminal
  rw [q6_get, route_last _ _ index.val typedBound typedLast]

/-- The original nonfinal exit guard, before applying the same receiver frame. -/
theorem original_nonfinal_exit_mem (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (nonfinal : column.val + 1 < context.original.bits.length) :
    Position.translate
        (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
            context.original.bits.length column.val)
        (pos 31 2 0) ∈
      Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc context.C context.M
          context.fields := by
  have listed : Tile.Construction.Chain.Chain.cp (column.val : Int)
      (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
          false)) ∈
      Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.nonfinalExitGuards context.C context.M
          context.fields := by
    unfold Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.nonfinalExitGuards
    apply Finset.mem_image.mpr
    refine ⟨column.val, ?_, rfl⟩
    apply Finset.mem_range.mpr
    have bound : column.val + 1 < context.fields.word.length :=
      Nat.lt_of_lt_of_eq nonfinal (congrArg List.length context.word_eq)
    exact (show column.val < context.fields.word.length - 1 from by omega)
  have samePosition : Position.translate
      (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver context.original.bits.length
          column.val)
      (pos 31 2 0) = Tile.Construction.Chain.Chain.cp (column.val : Int)
        (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
            false)) := by
    rw [q6_origin _ _ column.isLt]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Construction.Prefix.PrefixReader.exitGuard,
          Tile.Construction.Chain.Chain.cp,
        Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
            Tile.Construction.Chain.Chain.col,
        Tile.Construction.Probe.RowReset.posCell, pos]
  rw [samePosition]
  simp only [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc, Finset.mem_union]
  tauto

theorem q6_terminal_yp_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (nonfinal : column.val + 1 < context.original.bits.length) :
    nbr ((context.q6Moves column).get index).1 (turnJ context.turn yp) ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  rw [q6_terminal_node context column index terminal]
  dsimp only [Prod.fst]
  rw [place_shift_nbr]
  have localExit : nbr (pos 31 1 0) yp = pos 31 2 0 := by
    funext axis
    fin_cases axis <;> rfl
  rw [localExit]
  exact q6_entry_mem_blocked context column index _
    (original_nonfinal_exit_mem context column nonfinal)

/-- The precise existing U5 fork equation lifted to the actual whole stock.
This is the same old/new split and typed-label exclusion used by fork_contact. -/
theorem fork_star_zp (turn : Fin 4) (state : State) (bit : Bool) (k : Nat)
    (bound : k < (route state bit).length)
    (terminal : k + 1 = (route state bit).length)
    (tile : PhysicalTile 3 String)
    (member : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (contact : tile (turnJ turn zp).opposite =
      frameTile turn (forkTile true state bit) (turnJ turn zp)) :
    tile = frameTile turn (readerTile true (step state bit).2 false .lu) := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff tile).mp member with
      ⟨old, _⟩ | added
  · exact fork_U5_zp turn state bit k bound terminal tile old contact
  · exfalso
    have label : frameTile turn (forkTile true state bit) (turnJ turn zp) =
        some (Tile.Construction.Frames.Frozen.label turn
          (labelSpell (.north (.lo true (step state bit).2 3)))) := by
      rw [frameTile_face] <;> rfl
    exact N_no_label _ turn _ (fork_mem_U5 turn state bit k bound terminal)
      _ label tile added _ (contact.trans label)

/-- The next original column starts at the fork's zp neighbour. Its full
odd LU tile is independent of its read bit, while its state is not replaced. -/
theorem q6_fork_next_node (context : ReceiverContext code)
    (column next : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (first : Fin (context.q6Moves next).length)
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (nextColumn : next.val = column.val + 1) (firstIndex : first.val = 0) :
    (context.q6Moves next).get first =
      (nbr ((context.q6Moves column).get index).1 (turnJ context.turn zp),
       frameTile context.turn (readerTile true
         (step (q6StateBefore context.original.bits column.val)
           (context.original.bits.get column)).2 false .lu)) := by
  rcases first with ⟨firstValue, firstBound⟩
  change firstValue = 0 at firstIndex
  subst firstValue
  have nextNode := q6_get context next ⟨0, firstBound⟩
  rw [route_zero] at nextNode
  rw [nextNode, q6_terminal_node context column index terminal]
  dsimp only [Prod.fst, Prod.snd]
  rw [place_shift_nbr]
  have localAbove : nbr (pos 31 1 0) zp = pos 31 1 1 := by
    funext axis
    fin_cases axis <;> rfl
  rw [localAbove]
  apply Prod.ext
  · apply congrArg context.place
    rw [q6_origin _ _ next.isLt, q6_origin _ _ column.isLt]
    have nextVal : (next.val : Int) = (column.val : Int) + 1 := by
      exact_mod_cast nextColumn
    funext axis
    fin_cases axis <;>
      simp [Position.translate, readerPos, pos, nextVal] <;> ring
  · rw [nextColumn, stateBefore_succ] <;> rfl

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Actual terminal-parent contact determines the entire next-column node.
The input and nonfinal exit are excluded using the original blocked cells
and accepted actual-birth vacancy, not an assumed forward direction. -/
theorem raw_q6_column_node (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (nonfinal : column.val + 1 < context.original.bits.length) :
    (context.q6Moves ⟨column.val + 1, nonfinal⟩).get
        ⟨0, q6_length_pos context ⟨column.val + 1, nonfinal⟩⟩ =
      ((history.placement child).position, (history.placement child).tile) := by
  let next : Fin context.original.bits.length := ⟨column.val + 1, nonfinal⟩
  let first : Fin (context.q6Moves next).length := ⟨0, q6_length_pos context next⟩
  change (context.q6Moves next).get first = _
  have fresh := Tile.Construction.Prefix.ActualBirthFrontier.birth_not_mem_blocked
    T child atRank parent earlier
  rw [source] at fresh
  have parentNode : (context.q6Moves column).get index =
      ((history.placement parent).position, (history.placement parent).tile) := by
    have node := (prevOf T child atRank parent earlier).node_eq
    rw [source] at node
    exact node
  obtain ⟨rawPosition, rawTile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw
    (show Tile.Construction.Invariant.ParentPresent.ParentOf raw parent child from parentRef)
  have parentPosition : (raw.parent child).atom.position =
      ((context.q6Moves column).get index).1 :=
    rawPosition.trans (congrArg Prod.fst parentNode).symm
  have parentTile : (raw.parent child).atom.tile =
      ((context.q6Moves column).get index).2 :=
    rawTile.trans (congrArg Prod.snd parentNode).symm
  have back : nbr ((context.q6Moves column).get index).1
      (raw.parent child).direction.opposite = (history.placement child).position := by
    rw [← parentPosition, ← (raw.parent child).adjacent]
    exact nbr_nbr_opposite _ _
  obtain ⟨direction, directionEq⟩ : ∃ direction : Direction 3,
      (raw.parent child).direction.opposite = turnJ context.turn direction :=
    ⟨(turnJ context.turn).symm (raw.parent child).direction.opposite, by simp⟩
  have childDirection : (raw.parent child).direction =
      (turnJ context.turn direction).opposite := by
    have equality := congrArg Direction.opposite directionEq
    simpa only [Direction.opposite_opposite] using equality
  have positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (history.placement child).tile (raw.parent child).atom.tile
      (raw.parent child).direction := by
    have result := (raw.parent child).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue] at result
    exact result
  obtain ⟨label, childFace, parentFace⟩ :=
    Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
  rw [parentTile, q6_terminal_node context column index terminal] at parentFace
  dsimp only [Prod.snd] at parentFace
  rw [directionEq] at parentFace
  rw [childDirection] at childFace
  have typedBound : index.val <
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact index.isLt
  have typedLast : index.val + 1 =
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact terminal
  have nonblank : forkTile true (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column) direction ≠ none := by
    intro blank
    rw [frameTile_face, blank] at parentFace
    cases parentFace
  rcases fork_faces (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column) direction nonblank with input | output | exit
  · exfalso
    apply fresh
    rw [← back, directionEq, input]
    have blocked := q6_input_mem_blocked (hcode := hcode) (hseed := hseed)
      context column index
    rw [fork_input _ _ index.val typedBound typedLast] at blocked
    exact blocked
  · rw [output] at parentFace childFace
    have exactTile := fork_star_zp context.turn
      (q6StateBefore context.original.bits column.val) (context.original.bits.get column)
      index.val typedBound typedLast (history.placement child).tile
      (history.placement_mem child) (childFace.trans parentFace.symm)
    have exactPosition := back
    rw [directionEq, output] at exactPosition
    rw [q6_fork_next_node context column next index first terminal rfl rfl]
    exact Prod.ext exactPosition exactTile.symm
  · exfalso
    apply fresh
    rw [← back, directionEq, exit]
    exact q6_terminal_yp_mem_blocked context column index terminal nonfinal

/-- Actual nonfinal terminal-fork branch of SourceRegistration. The same
full ReceiverContext, raw parent and inherited HEAD witness are retained;
the checked SeamLifts assembly consumes the exact q6Column edge. -/
theorem raw_q6_column_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (nonfinal : column.val + 1 < context.original.bits.length) :
    Tile.Construction.Select.SeamLifts.Admitted raw child (prevOf T child atRank) := by
  let next : Fin context.original.bits.length := ⟨column.val + 1, nonfinal⟩
  let first : Fin (context.q6Moves next).length := ⟨0, q6_length_pos context next⟩
  have node : (AuthSource.receiver context (.q6 next first) : AuthSource code hcode hseed).move =
      ((history.placement child).position, (history.placement child).tile) :=
    raw_q6_column_node raw T child atRank parent earlier parentRef context column index
      source terminal nonfinal
  have root : (AuthSource.receiver context (.q6 next first) : AuthSource code hcode hseed).RootBound
      history child := by
    have oldRoot := (prevOf T child atRank parent earlier).root_bound
    rw [source] at oldRoot
    obtain ⟨⟨head, headRef, headBefore, headPosition, headTile⟩, _⟩ := oldRoot
    refine ⟨⟨head, headRef, Nat.le_trans headBefore (Nat.le_of_lt earlier),
      headPosition, headTile⟩, ?_⟩
    intro firstColumn _
    change column.val + 1 = 0 at firstColumn
    omega
  refine Tile.Construction.Select.SeamLifts.admit_birth raw child parent earlier
      (prevOf T child atRank)
    parentRef (.receiver context (.q6 next first)) node True.intro root True.intro ?_ ?_
  · rw [source]
    exact AuthSourceEdge.receiver context (.q6 column index) (.q6 next first)
      (ReceiverEdge.q6Column column next index first rfl terminal rfl)
  · intro dispatch impossible
    cases impossible

end
end Tile.Construction.Prefix.ColumnRegistration

/- Audit commands used by the designated CHECK. -/
#check Tile.Construction.Prefix.ColumnRegistration.q6_length_pos
#print axioms Tile.Construction.Prefix.ColumnRegistration.q6_length_pos
#check Tile.Construction.Prefix.ColumnRegistration.stateBefore_succ
#print axioms Tile.Construction.Prefix.ColumnRegistration.stateBefore_succ
#check Tile.Construction.Prefix.ColumnRegistration.q6_terminal_node
#print axioms Tile.Construction.Prefix.ColumnRegistration.q6_terminal_node
#check Tile.Construction.Prefix.ColumnRegistration.original_nonfinal_exit_mem
#print axioms Tile.Construction.Prefix.ColumnRegistration.original_nonfinal_exit_mem
#check Tile.Construction.Prefix.ColumnRegistration.q6_terminal_yp_mem_blocked
#print axioms Tile.Construction.Prefix.ColumnRegistration.q6_terminal_yp_mem_blocked
#check Tile.Construction.Prefix.ColumnRegistration.fork_star_zp
#print axioms Tile.Construction.Prefix.ColumnRegistration.fork_star_zp
#check Tile.Construction.Prefix.ColumnRegistration.q6_fork_next_node
#print axioms Tile.Construction.Prefix.ColumnRegistration.q6_fork_next_node
#check Tile.Construction.Prefix.ColumnRegistration.raw_q6_column_node
#print axioms Tile.Construction.Prefix.ColumnRegistration.raw_q6_column_node
#check Tile.Construction.Prefix.ColumnRegistration.raw_q6_column_admitted
#print axioms Tile.Construction.Prefix.ColumnRegistration.raw_q6_column_admitted
