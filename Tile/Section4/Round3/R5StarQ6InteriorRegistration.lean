/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
an earlier draft: cp34 source-derived actual nonterminal Q6 birth registration.
Original source pin: 6a53cdd60e8b488053f62c5d9bd8cbaaa5e970cf.
Verified by the designated CHECK: EXIT0, errors0, sorry0, allowed axioms,
7.19s. Original statement targets and full source nodes are retained.
This is a SourceRegistration branch producer; total SourceRegistration remains open.
-/
import Tile.Section4.Round3.R5StarQ6InteriorGeometry
import Tile.Section4.Round3.R5StarActualBirthFrontier
import Tile.Section4.Round3.R5StarParentPresent
import Tile.Section4.Round3.R5StarSeamLifts

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6InteriorRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarQ6StationRoute R5StarQ6StationContact R5StarQ6InteriorGeometry
open R5StarOutgoingSource (stationOrigin)
open OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (R5StarHistory.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The whole actual child node is the next move of the same retained
receiver context and original Q6 column. The two nonforward contacts are
excluded by actual birth vacancy outside the prior parent's blocked cells.
There is no assumed forward face, chosen successor, freshness, completion,
material cover, orientation certificate, or current registration premise. -/
theorem raw_q6_next_node (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (nonterminal : index.val + 1 < (context.q6Moves column).length) :
    (context.q6Moves column).get ⟨index.val + 1, nonterminal⟩ =
      ((history.placement child).position, (history.placement child).tile) := by
  have fresh := R5StarActualBirthFrontier.birth_not_mem_blocked
    T child atRank parent earlier
  rw [source] at fresh
  have parentNode : (context.q6Moves column).get index =
      ((history.placement parent).position, (history.placement parent).tile) := by
    have node := (prevOf T child atRank parent earlier).node_eq
    rw [source] at node
    exact node
  obtain ⟨rawPosition, rawTile⟩ := R5StarParentPresent.parentOf_node raw
    (show R5StarParentPresent.ParentOf raw parent child from parentRef)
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
  have positive : 0 < bondStrength R5Platform.glue.interactionLaw
      (history.placement child).tile (raw.parent child).atom.tile
      (raw.parent child).direction := by
    have result := (raw.parent child).positive
    rw [R5StarConstruction.simulator_glue] at result
    exact result
  obtain ⟨label, childFace, parentFace⟩ :=
    R5StarOrientationProjection.positive_faces _ _ _ positive
  rw [parentTile, q6_get] at parentFace
  dsimp only [Prod.snd] at parentFace
  rw [directionEq] at parentFace
  rw [childDirection] at childFace
  have typedNext : index.val + 1 <
      (route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column)).length := by
    rw [← q6_length]
    exact nonterminal
  have nonblank :
      ((route (q6StateBefore context.original.bits column.val)
        (context.original.bits.get column))[index.val]'
          (Nat.lt_of_succ_lt typedNext)).2 direction ≠ none := by
    intro blank
    rw [frameTile_face, blank] at parentFace
    cases parentFace
  rcases face_cases (q6StateBefore context.original.bits column.val)
      (context.original.bits.get column) index.val typedNext direction nonblank with
    input | output | ⟨atEN, wrong⟩
  · exfalso
    apply fresh
    rw [← back, directionEq, input]
    exact q6_input_mem_blocked context column index
  · rw [output] at parentFace childFace
    have exactTile := star_out context.turn
      (q6StateBefore context.original.bits column.val) (context.original.bits.get column)
      index.val typedNext (history.placement child).tile (history.placement_mem child)
      (childFace.trans parentFace.symm)
    have exactPosition := back
    rw [directionEq, output, q6_get] at exactPosition
    dsimp only [Prod.fst] at exactPosition
    rw [place_shift_nbr, nbr_out _ _ index.val typedNext] at exactPosition
    rw [q6_get]
    exact Prod.ext exactPosition exactTile.symm
  · exfalso
    apply fresh
    rw [← back, directionEq, wrong]
    exact q6_wrong_mem_blocked context column index atEN

/-- Actual nonterminal odd Q6 birth-parent branch of SourceRegistration.
The existing SeamLifts.admit_birth supplies the already checked EdgeData
assembly. The old HEAD witness and the full context are retained literally. -/
theorem raw_q6_nonterminal_admitted (raw : RawSkeleton history) {n : Nat}
    (T : Tower raw n) (child : history.NonseedOccurrence)
    (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence) (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (source : (prevOf T child atRank parent earlier).source = .receiver context (.q6 column index))
    (nonterminal : index.val + 1 < (context.q6Moves column).length) :
    R5StarSeamLifts.Admitted raw child (prevOf T child atRank) := by
  let next : Fin (context.q6Moves column).length := ⟨index.val + 1, nonterminal⟩
  have node : (AuthSource.receiver context (.q6 column next) : AuthSource code hcode hseed).move =
      ((history.placement child).position, (history.placement child).tile) :=
    raw_q6_next_node raw T child atRank parent earlier parentRef context column index source nonterminal
  have root : (AuthSource.receiver context (.q6 column next) : AuthSource code hcode hseed).RootBound
      history child := by
    have oldRoot := (prevOf T child atRank parent earlier).root_bound
    rw [source] at oldRoot
    obtain ⟨⟨head, headRef, headBefore, headPosition, headTile⟩, _⟩ := oldRoot
    refine ⟨⟨head, headRef, Nat.le_trans headBefore (Nat.le_of_lt earlier),
      headPosition, headTile⟩, ?_⟩
    intro _ first
    change index.val + 1 = 0 at first
    omega
  refine R5StarSeamLifts.admit_birth raw child parent earlier (prevOf T child atRank)
    parentRef (.receiver context (.q6 column next)) node True.intro root True.intro ?_ ?_
  · rw [source]
    exact AuthSourceEdge.receiver context (.q6 column index) (.q6 column next)
      (ReceiverEdge.q6 column index next rfl)
  · intro dispatch impossible
    cases impossible

end
end Tile.Section4.Round3.R5StarQ6InteriorRegistration

/- Audit commands used by the designated CHECK. -/
#check Tile.Section4.Round3.R5StarQ6InteriorRegistration.raw_q6_next_node
#print axioms Tile.Section4.Round3.R5StarQ6InteriorRegistration.raw_q6_next_node
#check Tile.Section4.Round3.R5StarQ6InteriorRegistration.raw_q6_nonterminal_admitted
#print axioms Tile.Section4.Round3.R5StarQ6InteriorRegistration.raw_q6_nonterminal_admitted

