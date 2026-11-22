/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
an earlier draft: cp42 source-derived actual final Q6 to CHAIN registration and complete Q6
raw-parent family. Original source pin: 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Verified by the designated CHECK: EXIT0, errors0, sorry0, allowed axioms,
8.20s. Original statement targets and full source nodes are retained.
This is a SourceRegistration branch producer; total SourceRegistration remains open.
-/
import Tile.Construction.Prefix.ColumnRegistration
import Tile.Construction.Prefix.InteriorRegistration
import Tile.Construction.Prefix.ProbeTailDrivers
import Tile.Construction.Probe.RepairFamilyIdentity

/-!
# Actual Q6 terminal fork to CHAIN: exact head repair identity

Verified as part of the actual Q6 registration module by the designated CHECK.

Original-source pin: xiangyazi24/tile
6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.

The original whole-role theorem `working_reset_frozen_fixed` already derives
the needed physical-key separation from the serial tile's two-face support.
This specialization adds no exclusion, freshness, stock, producer, or model
premise. It preserves the original head constructor and uses its literal
source role. It does not assert position equality or complete registration.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ChainHeadRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The actual first tail role, with its bound supplied by the original
source-path length theorem rather than a new finite decision. -/
def headRole : Tile.Construction.Prefix.WorkingReset.ResetRole :=
  .inl ⟨.tail, ⟨0, by
    rw [Tile.Construction.Prefix.Stitch.reset_path_lengths]
    exact Nat.zero_lt_succ 12⟩⟩

/-- Both sides are the original tail-phase serial tile at index zero;
the different proofs of the index bound are irrelevant. -/
theorem headRole_faces :
    Tile.Construction.Prefix.WorkingReset.faces headRole =
      Tile.Construction.Prefix.WorkingReset.headTile := rfl

/-- The original whole-role repair theorem specialized to the actual
head. No Delete6 or old-key inequality is assumed. -/
theorem framed_head_seam_fixed (frame : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile frame
            Tile.Construction.Prefix.WorkingReset.headTile) =
      Tile.Construction.Frames.Frozen.tile frame
          Tile.Construction.Prefix.WorkingReset.headTile := by
  simpa only [headRole_faces] using
    Tile.Construction.Probe.RepairFamilyIdentity.working_reset_frozen_fixed frame headRole

/-- Exact whole-tile bridge between the installed structural CHAIN
rendering and the frame used by the terminal Q6 contact theorem. -/
theorem render_head (side : Fin 4) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS side
        Tile.Construction.Prefix.WorkingReset.headTile =
      Tile.Construction.Frames.Frozen.tile (side + 2)
          Tile.Construction.Prefix.WorkingReset.headTile := by
  change Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (side + 2)
          Tile.Construction.Prefix.WorkingReset.headTile) = _
  exact framed_head_seam_fixed (side + 2)

end Tile.Construction.Prefix.Q6ChainHeadRepair

/-
The exact ChainHeadRepair and registration components are retained together
in this checked aggregate; imports are hoisted above.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ChainRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos yp zp)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Prefix.StationRoute Tile.Construction.Prefix.StationContact
open Tile.Construction.Prefix.InteriorGeometry
open Tile.Construction.Prefix.ColumnRegistration Tile.Construction.Prefix.Q6ChainHeadRepair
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

/-- The first structural P role is the original working-reset tail head.
Only the source constructor list's head is exposed, not a stock census. -/
theorem p_roles_cons : Tile.Construction.Passes.Lift.ChainStock.roles .P =
    Sum.inl headRole :: (Tile.Construction.Passes.Lift.ChainStock.roles .P).tail := rfl

/-- The two original lists zipped by pmS have their literal first cell and
first structural role. No numeric tile lookup is used. -/
theorem pmS_head (side : Fin 4) (column : Int) :
    ∃ rest, Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.P, column) =
      (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.addCell
          (Tile.Construction.Chain.Chain.col column) (-1, 2, 0)),
       Tile.Construction.Prefix.ProbeTailDrivers.renderS side
           Tile.Construction.Prefix.WorkingReset.headTile) :: rest := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS
  rw [Tile.Construction.Chain.Chain.tmpl_cons .P, p_roles_cons]
  simp only [List.map_cons, List.zipWith_cons_cons]
  rw [Tile.Construction.Chain.Chain.headE_P]
  exact ⟨_, rfl⟩

/-- The complete first CHAIN move, with the original seam repair removed
by its existing whole-role fixed theorem. -/
theorem walkMovesS_head (side : Fin 4) (C M : Nat) :
    ∃ rest, Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS side C M =
      (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col ((C : Int) + 2))
            (-1, 2, 0)),
       Tile.Construction.Frames.Frozen.tile (side + 2)
           Tile.Construction.Prefix.WorkingReset.headTile) :: rest := by
  obtain ⟨tail, first⟩ := pmS_head side ((C : Int) + 2)
  unfold Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS
  rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS, first, List.cons_append, render_head]
  exact ⟨_, rfl⟩

theorem chain_length_pos (context : ReceiverContext code) :
    0 < context.chainMoves.length := by
  obtain ⟨rest, first⟩ := walkMovesS_head context.side context.C context.M
  unfold ReceiverContext.chainMoves
  rw [first, List.length_map, List.length_cons] <;> omega

/-- Evaluate both coordinates and the whole installed tile at actual CHAIN
index zero. The context's position-only lane map is unchanged. -/
theorem chain_first_node (context : ReceiverContext code)
    (index : Fin context.chainMoves.length) (firstIndex : index.val = 0) :
    context.chainMoves.get index =
      (context.place (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col
            ((context.C : Int) + 2)) (-1, 2, 0))),
       Tile.Construction.Frames.Frozen.tile context.turn
           Tile.Construction.Prefix.WorkingReset.headTile) := by
  obtain ⟨rest, first⟩ := walkMovesS_head context.side context.C context.M
  have mapped : context.chainMoves =
      (context.place (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col
            ((context.C : Int) + 2)) (-1, 2, 0))),
       Tile.Construction.Frames.Frozen.tile context.turn
           Tile.Construction.Prefix.WorkingReset.headTile) ::
        rest.map (fun move => (context.place move.1, move.2)) := by
    unfold ReceiverContext.chainMoves
    rw [first, List.map_cons]
    rfl
  rw [List.get_eq_getElem, List.getElem_eq_iff, firstIndex, mapped] <;> rfl

theorem original_length (context : ReceiverContext code) :
    context.original.bits.length = context.C + 2 := by
  rw [context.word_eq]
  exact context.fields.full_length

/-- The final original cap is the terminal fork's next-LU blocker. -/
theorem original_final_cap_mem (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    Position.translate
        (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
            context.original.bits.length column.val)
        (pos 31 1 1) ∈
      Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc context.C context.M
          context.fields := by
  have finalOffset : (context.fields.word.length : Int) - 1 = (column.val : Int) := by
    rw [← context.word_eq]
    omega
  have samePosition : Position.translate
      (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver context.original.bits.length
          column.val)
      (pos 31 1 1) = Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap context.C context.M
          context.fields := by
    rw [q6_origin _ _ column.isLt]
    unfold Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.finalCap
    have columnCap : Position.translate (pos (32 * (column.val : Int)) 0 0)
        (pos 31 1 1) = Tile.Construction.Chain.Chain.cp (column.val : Int)
          (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
              true)) := by
      funext axis
      fin_cases axis <;>
        simp [Position.translate, Tile.Construction.Prefix.PrefixReader.exitGuard,
            Tile.Construction.Chain.Chain.cp,
          Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
              Tile.Construction.Chain.Chain.col,
          Tile.Construction.Probe.RowReset.posCell, pos]
    exact columnCap.trans (congrArg (fun offset : Int => Tile.Construction.Chain.Chain.cp offset
      (Tile.Construction.Probe.RowReset.posCell (Tile.Construction.Prefix.PrefixReader.exitGuard
          true))) finalOffset.symm)
  rw [samePosition]
  simp only [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc, Finset.mem_union,
      Finset.mem_singleton] <;> tauto

theorem q6_terminal_zp_mem_blocked (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    nbr ((context.q6Moves column).get index).1 (turnJ context.turn zp) ∈
      (AuthSource.receiver context (.q6 column index) : AuthSource code hcode hseed).Blk := by
  rw [q6_terminal_node context column index terminal]
  dsimp only [Prod.fst]
  rw [place_shift_nbr]
  have localCap : nbr (pos 31 1 0) zp = pos 31 1 1 := by
    funext axis
    fin_cases axis <;> rfl
  rw [localCap]
  exact q6_entry_mem_blocked context column index _
    (original_final_cap_mem context column lastColumn)

/-- Existing final-fork yp classification over the actual whole stock.
Both the done state and whole working-reset head tile are conclusions. -/
theorem fork_star_yp (turn : Fin 4) (state : State) (bit : Bool) (k : Nat)
    (bound : k < (route state bit).length)
    (terminal : k + 1 = (route state bit).length)
    (tile : PhysicalTile 3 String)
    (member : tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (contact : tile (turnJ turn yp).opposite =
      frameTile turn (forkTile true state bit) (turnJ turn yp)) :
    (step state bit).2 = .done ∧
      tile =
          Tile.Construction.Frames.Frozen.tile turn
          Tile.Construction.Prefix.WorkingReset.headTile := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff tile).mp member with
      ⟨old, _⟩ | added
  · exact fork_U5_yp turn state bit k bound terminal tile old contact
  · exfalso
    have label : frameTile turn (forkTile true state bit) (turnJ turn yp) =
        some (Tile.Construction.Frames.Frozen.label turn
          (labelSpell (.resetStart true (resetKey (step state bit).2)))) := by
      rw [frameTile_face] <;> rfl
    exact N_no_label _ turn _ (fork_mem_U5 turn state bit k bound terminal)
      _ label tile added _ (contact.trans label)

/-- The literal first CHAIN node is the final Q6 fork's yp successor. -/
theorem q6_fork_chain_node (context : ReceiverContext code)
    (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (first : Fin context.chainMoves.length)
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length)
    (firstIndex : first.val = 0) :
    context.chainMoves.get first =
      (nbr ((context.q6Moves column).get index).1 (turnJ context.turn yp),
       Tile.Construction.Frames.Frozen.tile context.turn
           Tile.Construction.Prefix.WorkingReset.headTile) := by
  rw [chain_first_node context first firstIndex,
    q6_terminal_node context column index terminal]
  dsimp only [Prod.fst]
  rw [place_shift_nbr]
  have localExit : nbr (pos 31 1 0) yp = pos 31 2 0 := by
    funext axis
    fin_cases axis <;> rfl
  rw [localExit]
  refine Prod.ext ?_ rfl
  apply congrArg context.place
  rw [q6_origin _ _ column.isLt]
  have columnNat : column.val = context.C + 1 := by
    have length := original_length context
    omega
  have columnInt : (column.val : Int) = (context.C : Int) + 1 := by
    exact_mod_cast columnNat
  funext axis
  fin_cases axis <;>
    simp [Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col,
      Position.translate, pos, columnInt] <;> ring

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Actual final-fork contact derives the done state and exact whole CHAIN
head node, without assuming either a forward face or a completed Q6 run. -/
theorem raw_q6_chain_node (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    (step (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).2 = .done ∧
      context.chainMoves.get ⟨0, chain_length_pos context⟩ =
        ((history.placement child).position, (history.placement child).tile) := by
  let first : Fin context.chainMoves.length := ⟨0, chain_length_pos context⟩
  change _ ∧ context.chainMoves.get first = _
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
      (context.original.bits.get column) direction nonblank with input | cap | output
  · exfalso
    apply fresh
    rw [← back, directionEq, input]
    have blocked := q6_input_mem_blocked (hcode := hcode) (hseed := hseed)
      context column index
    rw [fork_input _ _ index.val typedBound typedLast] at blocked
    exact blocked
  · exfalso
    apply fresh
    rw [← back, directionEq, cap]
    exact q6_terminal_zp_mem_blocked context column index terminal lastColumn
  · rw [output] at parentFace childFace
    obtain ⟨done, exactTile⟩ := fork_star_yp context.turn
      (q6StateBefore context.original.bits column.val) (context.original.bits.get column)
      index.val typedBound typedLast (history.placement child).tile
      (history.placement_mem child) (childFace.trans parentFace.symm)
    have exactPosition := back
    rw [directionEq, output] at exactPosition
    refine ⟨done, ?_⟩
    rw [q6_fork_chain_node context column index first terminal lastColumn rfl]
    exact Prod.ext exactPosition exactTile.symm

/-- Actual final-column terminal-fork branch of SourceRegistration. The
same HEAD bound and raw parent are consumed by the existing checked assembly. -/
theorem raw_q6_chain_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (terminal : index.val + 1 = (context.q6Moves column).length)
    (lastColumn : column.val + 1 = context.original.bits.length) :
    Tile.Construction.Select.SeamLifts.Admitted raw child (prevOf T child atRank) := by
  let first : Fin context.chainMoves.length := ⟨0, chain_length_pos context⟩
  have node : (AuthSource.receiver context (.chain first) : AuthSource code hcode hseed).move =
      ((history.placement child).position, (history.placement child).tile) :=
    (raw_q6_chain_node raw T child atRank parent earlier parentRef context column index
      source terminal lastColumn).2
  have root : (AuthSource.receiver context (.chain first) : AuthSource code hcode hseed).RootBound
      history child := by
    have oldRoot := (prevOf T child atRank parent earlier).root_bound
    rw [source] at oldRoot
    obtain ⟨⟨head, headRef, headBefore, headPosition, headTile⟩, _⟩ := oldRoot
    exact ⟨⟨head, headRef, Nat.le_trans headBefore (Nat.le_of_lt earlier),
      headPosition, headTile⟩, True.intro⟩
  refine Tile.Construction.Select.SeamLifts.admit_birth raw child parent earlier
      (prevOf T child atRank)
    parentRef (.receiver context (.chain first)) node True.intro root True.intro ?_ ?_
  · rw [source]
    exact AuthSourceEdge.receiver context (.q6 column index) (.chain first)
      (ReceiverEdge.q6Chain column index first lastColumn terminal rfl)
  · intro dispatch impossible
    cases impossible

/-- Every actual birth whose earlier raw parent is a registered Q6 role is
admitted at the original prior. The finite source indices determine the
within-column, next-column, or final-column CHAIN branch internally. -/
theorem raw_q6_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context
        (.q6 column index)) :
    Tile.Construction.Select.SeamLifts.Admitted raw child (prevOf T child atRank) := by
  by_cases nonterminal : index.val + 1 < (context.q6Moves column).length
  · exact Tile.Construction.Prefix.InteriorRegistration.raw_q6_nonterminal_admitted raw T child
      atRank
      parent earlier parentRef context column index source nonterminal
  · have terminal : index.val + 1 = (context.q6Moves column).length := by
      have bound := index.isLt
      omega
    by_cases nonfinal : column.val + 1 < context.original.bits.length
    · exact raw_q6_column_admitted raw T child atRank parent earlier parentRef
        context column index source terminal nonfinal
    · have lastColumn : column.val + 1 = context.original.bits.length := by
        have bound := column.isLt
        omega
      exact raw_q6_chain_admitted raw T child atRank parent earlier parentRef
        context column index source terminal lastColumn

end
end Tile.Construction.Prefix.ChainRegistration

/- Audit commands used by the designated CHECK. -/
#check Tile.Construction.Prefix.Q6ChainHeadRepair.headRole
#print axioms Tile.Construction.Prefix.Q6ChainHeadRepair.headRole
#check Tile.Construction.Prefix.Q6ChainHeadRepair.headRole_faces
#print axioms Tile.Construction.Prefix.Q6ChainHeadRepair.headRole_faces
#check Tile.Construction.Prefix.Q6ChainHeadRepair.framed_head_seam_fixed
#print axioms Tile.Construction.Prefix.Q6ChainHeadRepair.framed_head_seam_fixed
#check Tile.Construction.Prefix.Q6ChainHeadRepair.render_head
#print axioms Tile.Construction.Prefix.Q6ChainHeadRepair.render_head
#check Tile.Construction.Prefix.ChainRegistration.p_roles_cons
#print axioms Tile.Construction.Prefix.ChainRegistration.p_roles_cons
#check Tile.Construction.Prefix.ChainRegistration.pmS_head
#print axioms Tile.Construction.Prefix.ChainRegistration.pmS_head
#check Tile.Construction.Prefix.ChainRegistration.walkMovesS_head
#print axioms Tile.Construction.Prefix.ChainRegistration.walkMovesS_head
#check Tile.Construction.Prefix.ChainRegistration.chain_length_pos
#print axioms Tile.Construction.Prefix.ChainRegistration.chain_length_pos
#check Tile.Construction.Prefix.ChainRegistration.chain_first_node
#print axioms Tile.Construction.Prefix.ChainRegistration.chain_first_node
#check Tile.Construction.Prefix.ChainRegistration.original_length
#print axioms Tile.Construction.Prefix.ChainRegistration.original_length
#check Tile.Construction.Prefix.ChainRegistration.original_final_cap_mem
#print axioms Tile.Construction.Prefix.ChainRegistration.original_final_cap_mem
#check Tile.Construction.Prefix.ChainRegistration.q6_terminal_zp_mem_blocked
#print axioms Tile.Construction.Prefix.ChainRegistration.q6_terminal_zp_mem_blocked
#check Tile.Construction.Prefix.ChainRegistration.fork_star_yp
#print axioms Tile.Construction.Prefix.ChainRegistration.fork_star_yp
#check Tile.Construction.Prefix.ChainRegistration.q6_fork_chain_node
#print axioms Tile.Construction.Prefix.ChainRegistration.q6_fork_chain_node
#check Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_node
#print axioms Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_node
#check Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_admitted
#print axioms Tile.Construction.Prefix.ChainRegistration.raw_q6_chain_admitted

#check @Tile.Construction.Prefix.ChainRegistration.raw_q6_admitted
#print axioms Tile.Construction.Prefix.ChainRegistration.raw_q6_admitted
