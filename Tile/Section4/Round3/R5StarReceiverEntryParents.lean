/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual direct-parent cut material for PROBE, RESET, RET and CD from an earlier draft
checkpoint28 (source f0d0e6dfa769235cdc5be9098f0c3b7ace1036a4, supports
110412cc6097f3ab4cd1b62a2c2aaee67510fc29; original pin6a53cdd60e).
Verified by the designated CHECK: EXIT0/errors0/sorry0,9.67s; all four
indexed branch types, four inhabited-index witnesses and sixteen complete
standard axiom lists inspected. All 49 original statements retained;
four endpoint proof elaborations repaired without new premises or limits.
This covers the actual parent-position subcases, with the unchanged need
index and actual earlier raw parent. Other receiver cut sites remain separate.
-/
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarPredCell
import Tile.Section4.Round3.R5StarPredSeams
import Tile.Section4.Round3.PassDriverDeclared
import Tile.Section4.Round3.ProbeRowFrame
import Tile.Section4.Round3.ResetTailHead
import Tile.Section4.Round3.Q6StructuralProbeStation

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarReceiverEntryParentGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarAdm0.SourceMaterial R5StarPredCell
open Tile.Checker.TreeStock (pos)
open PassDriver (Driver)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-! List endpoint lemmas, with no model or history premises. -/

theorem last_projection_append {α β : Type} (f : α → β)
    (left right : List α) {point : β}
    (h : right.getLast?.map f = some point) :
    (left ++ right).getLast?.map f = some point := by
  rw [List.getLast?_append]
  cases hr : right.getLast? with
  | none => simp [hr] at h
  | some entry => simpa [hr] using h

theorem lastCell_of_position {fallback point : Position 3}
    {moves : List R5StarOutgoingSource.StringMove}
    (h : moves.getLast?.map Prod.fst = some point) :
    lastCell fallback moves = point := by
  unfold lastCell
  cases hm : moves.getLast? with
  | none => simp only [hm, Option.map_none] at h; cases h
  | some move => simpa only [hm, Option.map_some, Option.some.injEq] using h

/-! The literal geometric parent sites. -/

/-- First station parent, after suffix-origin cancellation. -/
def probeParentLocal (context : ReceiverContext code) (row : Nat) : Position 3 :=
  pos (32 * ((context.C : Int) - context.M) - 1) (17 * ((row : Int) + 1) + 1) (-14)

/-- Last PROBE fork, at the row's rightmost station. -/
def resetParentLocal (context : ReceiverContext code) (row : Nat) : Position 3 :=
  Position.translate (ProbeRowFrame.rowOffset context.C context.M context.fields.ds row)
    (pos 31 1 0)

/-- KONN is the first C'/D' blocker, in the unchanged writer frame. -/
def cdParent (hcode : code.Valid) (hseed : code.seed.length = 1)
    (context : ReceiverContext code) : Position 3 :=
  context.cdPlace hcode hseed
    (R5OutBtermLiftJ.P (R5CdNativeJ.konnC + R5CdNativeJ.sh context.cdWidth))

/-! PROBE membership: use the parent half of the actual Driver.cutOccupied. -/

theorem probe_parent_origin (context : ReceiverContext code) (row : Nat) :
    Position.translate
      ((P5TDrivers.rowDriverS context.side context.C context.M context.fields.ds row).origin
        (ProbeRowFrame.probeTail context.fields.ds row).length)
      (Position.translate
        (ProbeRowFrame.rowOffset context.C context.M context.fields.ds row) (pos (-1) 1 0)) =
      probeParentLocal context row := by
  funext axis
  rw [Position.translate_apply, PassDriver.Driver.origin_apply]
  fin_cases axis <;>
    simp [P5TDrivers.rowDriverS, PassDriver.Driver.offset,
      P5TDrivers.probeDriverS, ProbeRowFrame.rowOffset, probeParentLocal,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem probe_parent_need_mem (context : ReceiverContext code)
    (row : Fin (context.height + 1)) :
    (⟨.cut, context.place (probeParentLocal context row.val)⟩ : Need) ∈
      receiverNeeds hcode hseed context (.probe row) := by
  unfold receiverNeeds
  apply List.mem_map.mpr
  refine ⟨probeParentLocal context row.val, ?_, rfl⟩
  apply Finset.mem_toList.mpr
  rw [← probe_parent_origin context row.val]
  unfold PassDriver.Driver.cutOccupied
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨Position.translate
    (ProbeRowFrame.rowOffset context.C context.M context.fields.ds row.val)
    (pos (-1) 1 0), ?_, rfl⟩
  change Position.translate _ (pos (-1) 1 0) ∈
    ({pos (-1) 1 0} : Finset (Position 3)).image (Position.translate _)
  exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)

/-! CHAIN's actual final source piece HS supplies row zero's parent. -/

theorem routeS_append (side : Fin 4) (xs ys : List (Q6serGen.CKind × Int)) :
    P5TDrivers.routeS side (xs ++ ys) =
      P5TDrivers.routeS side xs ++ P5TDrivers.routeS side ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, P5TDrivers.routeS, ih, List.append_assoc]

/-- Only the seven source HS cells are reduced here; no stock census. -/
theorem hs_last (side : Fin 4) (column : Int) :
    ((P5TDrivers.pmS side (.HS, column)).getLast?).map Prod.fst =
      some (PassDriverChain.cellPos
        (PassDriverChain.addCell (PassDriverChain.col column) (-1, 18, -14))) := by
  rfl

theorem wtail_last (side : Fin 4) (column : Int) (count : Nat) :
    ((P5TDrivers.routeS side (PassDriverChain.wtail column count)).getLast?).map Prod.fst =
      some (PassDriverChain.cellPos
        (PassDriverChain.addCell (PassDriverChain.col (column - count)) (-1, 18, -14))) := by
  induction count generalizing column with
  | zero =>
    simpa only [PassDriverChain.wtail, P5TDrivers.routeS, List.append_nil,
      Nat.cast_zero, sub_zero] using
      last_projection_append Prod.fst (P5TDrivers.pmS side (.W, column))
        (P5TDrivers.pmS side (.HS, column)) (hs_last side column)
  | succ count ih =>
    rw [PassDriverChain.wtail, P5TDrivers.routeS]
    have h := last_projection_append Prod.fst (P5TDrivers.pmS side (.W, column))
      (P5TDrivers.routeS side (PassDriverChain.wtail (column - 1) count))
      (ih (column - 1))
    have he : (column - 1) - (count : Int) = column - ((count + 1 : Nat) : Int) := by
      push_cast; ring
    rw [he] at h
    exact h

theorem chainMoves_last_position (context : ReceiverContext code) :
    (context.chainMoves.getLast?).map Prod.fst =
      some (context.place (probeParentLocal context 0)) := by
  have h : ((P5TDrivers.walkMovesS context.side context.C context.M).getLast?).map Prod.fst =
      some (PassDriverChain.cellPos (PassDriverChain.addCell
        (PassDriverChain.col ((context.C : Int) - context.M)) (-1, 18, -14))) := by
    unfold P5TDrivers.walkMovesS
    simp only [P5TDrivers.routeS, routeS_append]
    apply last_projection_append
    apply last_projection_append
    apply last_projection_append
    apply last_projection_append
    exact wtail_last context.side context.C context.M
  have hp : PassDriverChain.cellPos (PassDriverChain.addCell
      (PassDriverChain.col ((context.C : Int) - context.M)) (-1, 18, -14)) =
      probeParentLocal context 0 := by
    funext axis
    fin_cases axis <;> simp [PassDriverChain.cellPos, PassDriverChain.addCell,
      PassDriverChain.col, probeParentLocal, pos, Matrix.vecHead, Matrix.vecTail] <;> ring
  rw [hp] at h
  simpa only [ReceiverContext.chainMoves, List.getLast?_map, Option.map_map,
    Option.map_some, Function.comp_def] using congrArg (Option.map context.place) h

/-! The actual reset schedule ends at the last structural head point. -/

/-- Source head ordinal 50 has local position (-1,18,0). -/
theorem headMovesS_last_position (side : Fin 4) (parity : Q6serGen.Parity) (width : Nat) :
    ((P5TDrivers.headMovesS side parity width).getLast?).map Prod.fst =
      some (Position.translate (PassDriverChain.cellPos (PassDriverChain.col (-(width : Int))))
        (pos (-1) 18 0)) := by
  have endpoint : (ResetTailHead.headSourceMove parity (50 : Fin 51)).1 =
      pos (-1) 18 0 := by
    dsimp only [ResetTailHead.headSourceMove]
    decide +kernel
  change some (Position.translate (PassDriverChain.cellPos (PassDriverChain.col (-(width : Int))))
    (ResetTailHead.headSourceMove parity (50 : Fin 51)).1) = _
  rw [endpoint]

theorem resetScheduleS_last_position (S : System 3 String) (side : Fin 4)
    (parity : Q6serGen.Parity) (width : Nat) :
    ((P5TDrivers.resetScheduleS S side parity width).getLast?).map
      (fun placement => placement.position) =
      some (Position.translate (PassDriverChain.cellPos (PassDriverChain.col (-(width : Int))))
        (pos (-1) 18 0)) := by
  unfold P5TDrivers.resetScheduleS
  apply last_projection_append
  simpa only [List.getLast?_map, Option.map_map, Function.comp_def, Move.toPlacement] using
    headMovesS_last_position side parity width

theorem resetMoves_last_position (context : ReceiverContext code) (row : Fin context.height) :
    ((context.resetMoves hcode hseed row).getLast?).map Prod.fst =
      some (context.place (probeParentLocal context (row.val + 1))) := by
  have h := resetScheduleS_last_position (simulator code hcode hseed) context.side
    (ProbeRowFrame.rowParity row.val) (ProbeRowFrame.probeTail context.fields.ds row.val).length
  have hp : Position.translate
      (ProbeRowFrame.rowOffset context.C context.M context.fields.ds row.val)
      (Position.translate (PassDriverChain.cellPos (PassDriverChain.col
        (-((ProbeRowFrame.probeTail context.fields.ds row.val).length : Int)))) (pos (-1) 18 0)) =
      probeParentLocal context (row.val + 1) := by
    funext axis
    fin_cases axis <;> simp [ProbeRowFrame.rowOffset, PassDriverChain.cellPos,
      PassDriverChain.col, probeParentLocal, Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring
  have lifted := congrArg (Option.map (fun p => context.place (Position.translate
    (ProbeRowFrame.rowOffset context.C context.M context.fields.ds row.val) p))) h
  rw [Option.map_some, hp] at lifted
  simpa only [ReceiverContext.resetMoves, P5TDrivers.resetScheduleAtS,
    List.getLast?_map, Option.map_map, Function.comp_def] using lifted

theorem probe_receiverPred_zero (context : ReceiverContext code)
    (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length) (first : index.val = 0) :
    receiverPred context (.probe row index) = context.place (probeParentLocal context row.val) := by
  rw [receiverPred, dif_neg (by omega)]
  split_ifs with positive
  · rw [lastCell_of_position (resetMoves_last_position context
      ⟨row.val - 1, by have := row.isLt; omega⟩)]
    have successor : row.val - 1 + 1 = row.val := by omega
    simp only [successor]
  · have zero : row.val = 0 := by omega
    rw [zero]
    exact lastCell_of_position (chainMoves_last_position context)

theorem probe_receiverPred_need_mem (context : ReceiverContext code)
    (row : Fin (context.height + 1))
    (index : Fin (context.probeMoves hcode hseed row).length) (first : index.val = 0) :
    (⟨.cut, receiverPred context (.probe row index)⟩ : Need) ∈
      receiverNeeds hcode hseed context (.probe row) := by
  rw [probe_receiverPred_zero context row index first]
  exact probe_parent_need_mem context row

/-! Every nonempty PROBE pass ends at the explicit final fork. -/

theorem probeSchedule_last_position (S : System 3 String) (side : Fin 4)
    (parity : Q6serGen.Parity) (offset : Position 3)
    (state : Q6StructuralProbeState.State) (bit : Bool) (tail : List Bool) :
    ((((P5TDrivers.probeDriverS side parity).offset offset).passSchedule
      S state (bit :: tail)).getLast?).map (fun placement => placement.position) =
      some (Position.translate offset (pos 31 1 0)) := by
  induction tail generalizing state bit with
  | nil =>
    simp [PassDriver.Driver.passSchedule, PassDriver.Driver.stationSchedule,
      PassDriver.Driver.placed, PassDriver.Driver.offset, P5TDrivers.probeDriverS,
      Q6StructuralProbeStation.stationPiece, List.getLast?_map, List.getLast?_append,
      translateMove, Move.toPlacement, Position.translate]
  | cons next tail ih =>
    rw [PassDriver.Driver.passSchedule_cons
      (D := (P5TDrivers.probeDriverS side parity).offset offset)
      S state bit (next :: tail)]
    exact last_projection_append _ _ _ (ih _ next)

theorem probeMoves_last_position (context : ReceiverContext code)
    (row : Fin (context.height + 1)) :
    ((context.probeMoves hcode hseed row).getLast?).map Prod.fst =
      some (context.place (resetParentLocal context row.val)) := by
  have h := probeSchedule_last_position (simulator code hcode hseed) context.side
    (ProbeRowFrame.rowParity row.val)
    (ProbeRowFrame.rowOffset context.C context.M context.fields.ds row.val)
    Q6StructuralProbeState.State.head true (ProbeRowFrame.probeTail context.fields.ds row.val)
  simpa only [ReceiverContext.probeMoves, ReceiverContext.probeWord,
    ProbeRowFrame.probeWord_eq_cons_tail, P5TDrivers.rowDriverS, resetParentLocal,
    List.getLast?_map, Option.map_map, Option.map_some, Function.comp_def] using
    congrArg (Option.map context.place) h

theorem reset_receiverPred_zero (context : ReceiverContext code)
    (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) (first : index.val = 0) :
    receiverPred context (.reset row index) = context.place (resetParentLocal context row.val) := by
  rw [receiverPred, dif_neg (by omega)]
  exact lastCell_of_position (probeMoves_last_position context ⟨row.val, by have := row.isLt; omega⟩)

theorem reset_parent_need_mem (context : ReceiverContext code) (row : Fin context.height) :
    (⟨.cut, context.place (resetParentLocal context row.val)⟩ : Need) ∈
      receiverNeeds hcode hseed context (.reset row) := by
  unfold receiverNeeds
  apply List.mem_map.mpr
  refine ⟨context.place (resetParentLocal context row.val), ?_, rfl⟩
  unfold resetSites
  apply List.mem_map.mpr
  exact ⟨pos 31 1 0, List.mem_cons_self, rfl⟩

theorem reset_receiverPred_need_mem (context : ReceiverContext code)
    (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) (first : index.val = 0) :
    (⟨.cut, receiverPred context (.reset row index)⟩ : Need) ∈
      receiverNeeds hcode hseed context (.reset row) := by
  rw [reset_receiverPred_zero context row index first]
  exact reset_parent_need_mem context row

/-! RET: the existing claim blocker and retFrame_claim suffice. -/

theorem ret_receiverPred_zero (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) (first : index.val = 0) :
    receiverPred context (.ret index) = context.centre hcode hseed := by
  rw [receiverPred, dif_neg (by omega)]

theorem ret_parent_need_mem (context : ReceiverContext code) :
    (⟨.cut, context.centre hcode hseed⟩ : Need) ∈ receiverNeeds hcode hseed context .ret := by
  unfold receiverNeeds
  apply List.mem_map.mpr
  refine ⟨PassDriverReturn.addCell
    (PassDriverReturn.aAnchor context.height context.retWidth) PassDriverReturn.claimCell,
    PassDriverReturn.blk_claim context.retWidth context.height, ?_⟩
  apply congrArg (fun point : Position 3 => (⟨.cut, point⟩ : Need))
  exact R5RetNativeJ.retFrame_claim (context.centre hcode hseed) 2 context.side
    context.retWidth context.height

theorem ret_receiverPred_need_mem (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) (first : index.val = 0) :
    (⟨.cut, receiverPred context (.ret index)⟩ : Need) ∈ receiverNeeds hcode hseed context .ret := by
  rw [ret_receiverPred_zero context index first]
  exact ret_parent_need_mem context

/-! CD: RET's actual BSTOP suffix ends at KONN, first in blockersL. -/

theorem ret_walk_last_position (width height : Nat) :
    ((PassDriverReturn.mv (PassDriverReturn.walk width height)).getLast?).map Prod.fst =
      some (PassDriverReturnGenerated.cellPos R5CdNativeJ.konnR.cell) := by
  unfold PassDriverReturn.walk PassDriverReturn.mv
  simp only [List.map_append]
  apply last_projection_append
  rfl

theorem retMoves_last_position (context : ReceiverContext code) :
    ((context.retMoves hcode hseed).getLast?).map Prod.fst = some (cdParent hcode hseed context) := by
  have h := congrArg (Option.map (context.retFrame hcode hseed).ρ)
    (ret_walk_last_position context.retWidth context.height)
  have hp : (context.retFrame hcode hseed).ρ
      (PassDriverReturnGenerated.cellPos R5CdNativeJ.konnR.cell) = cdParent hcode hseed context := by
    unfold cdParent ReceiverContext.cdPlace
    rw [R5CdNativeJ.cdOff_konn]
  rw [Option.map_some, hp] at h
  simpa only [ReceiverContext.retMoves, R5RetNativeJ.schedR, List.getLast?_map,
    Option.map_map, Function.comp_def, PassDriverChoice.mapMoveR] using h

theorem cd_receiverPred_zero (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) (first : index.val = 0) :
    receiverPred context (.cd index) = cdParent hcode hseed context := by
  rw [receiverPred, dif_neg (by omega)]
  exact lastCell_of_position (retMoves_last_position context)

theorem cd_parent_need_mem (context : ReceiverContext code) :
    (⟨.cut, cdParent hcode hseed context⟩ : Need) ∈ receiverNeeds hcode hseed context .cd := by
  unfold receiverNeeds
  apply List.mem_map.mpr
  exact ⟨R5CdNativeJ.konnC + R5CdNativeJ.sh context.cdWidth, List.mem_cons_self, rfl⟩

theorem cd_receiverPred_need_mem (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) (first : index.val = 0) :
    (⟨.cut, receiverPred context (.cd index)⟩ : Need) ∈ receiverNeeds hcode hseed context .cd := by
  rw [cd_receiverPred_zero context index first]
  exact cd_parent_need_mem context

end
end Tile.Section4.Round3.R5StarReceiverEntryParentGeometry

namespace Tile.Section4.Round3.R5StarReceiverEntryParents

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep R5StarPredCell

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Entry zero excludes the serial edge; the actual cross-stage edge supplies permission. -/
theorem probe_entry_writer {context : ReceiverContext code} (row : Fin (context.height+1))
    {index : Fin (context.probeMoves hcode hseed row).length}
    {before : ReceiverRole hcode hseed context}
    (edge : ReceiverEdge before (.probe row index)) (first : index.val = 0) :
    receiverWriter (.probe row) before := by
  cases edge <;> simp_all only [receiverWriter] <;> omega

/-- The immediate raw birth parent itself realizes this predecessor-site need. -/
private theorem probe_parent_at {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.probe row index))
    (entry : IsEntry reg.source) (need : Need)
    (site : need.position = receiverPred context (.probe row index)) :
    Nonempty (SourceCover prev (.receiver context (.probe row)) need) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have initial := edgeData.2.1 a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prev parent hp).source = ps at edge
    cases edge with
    | receiver _ before _ sourceEdge =>
      let recipe : Recipe code hcode hseed (.receiver context (.probe row)) need :=
        .receiver context (.probe row) need before
          (probe_entry_writer row sourceEdge first)
          ((receiver_edge_predCell sourceEdge).trans site.symm)
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context before) = some source at eq
        cases eq
        exact ⟨parent, hp, hps⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member

/-- Actual entry-parent cut, with its site fixed by the source predecessor definition. -/
theorem probe_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.probe row index))
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover prev (.receiver context (.probe row))
      ⟨.cut, receiverPred context (.probe row index)⟩) :=
  probe_parent_at prev reg edgeData context row index registered entry _ rfl

/-- The exact requested unchanged need index, on the predecessor-position branch. -/
theorem probe_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.probe row index))
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.receiver context (.probe row))).length)
    (site : ((needs hcode hseed (.receiver context (.probe row))).get i).position =
      receiverPred context (.probe row index)) :
    Nonempty (SourceCover prev (.receiver context (.probe row))
      ((needs hcode hseed (.receiver context (.probe row))).get i)) :=
  probe_parent_at prev reg edgeData context row index registered entry _ site

/-- Entry zero excludes the serial edge; the actual cross-stage edge supplies permission. -/
theorem reset_entry_writer {context : ReceiverContext code} (row : Fin context.height)
    {index : Fin (context.resetMoves hcode hseed row).length}
    {before : ReceiverRole hcode hseed context}
    (edge : ReceiverEdge before (.reset row index)) (first : index.val = 0) :
    receiverWriter (.reset row) before := by
  cases edge <;> simp_all only [receiverWriter] <;> omega

/-- The immediate raw birth parent itself realizes this predecessor-site need. -/
private theorem reset_parent_at {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.reset row index))
    (entry : IsEntry reg.source) (need : Need)
    (site : need.position = receiverPred context (.reset row index)) :
    Nonempty (SourceCover prev (.receiver context (.reset row)) need) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have initial := edgeData.2.1 a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prev parent hp).source = ps at edge
    cases edge with
    | receiver _ before _ sourceEdge =>
      let recipe : Recipe code hcode hseed (.receiver context (.reset row)) need :=
        .receiver context (.reset row) need before
          (reset_entry_writer row sourceEdge first)
          ((receiver_edge_predCell sourceEdge).trans site.symm)
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context before) = some source at eq
        cases eq
        exact ⟨parent, hp, hps⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member

/-- Actual entry-parent cut, with its site fixed by the source predecessor definition. -/
theorem reset_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.reset row index))
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover prev (.receiver context (.reset row))
      ⟨.cut, receiverPred context (.reset row index)⟩) :=
  reset_parent_at prev reg edgeData context row index registered entry _ rfl

/-- The exact requested unchanged need index, on the predecessor-position branch. -/
theorem reset_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.reset row index))
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.receiver context (.reset row))).length)
    (site : ((needs hcode hseed (.receiver context (.reset row))).get i).position =
      receiverPred context (.reset row index)) :
    Nonempty (SourceCover prev (.receiver context (.reset row))
      ((needs hcode hseed (.receiver context (.reset row))).get i)) :=
  reset_parent_at prev reg edgeData context row index registered entry _ site

/-- Entry zero excludes the serial edge; the actual cross-stage edge supplies permission. -/
theorem ret_entry_writer {context : ReceiverContext code} 
    {index : Fin (context.retMoves hcode hseed).length}
    {before : ReceiverRole hcode hseed context}
    (edge : ReceiverEdge before (.ret index)) (first : index.val = 0) :
    receiverWriter (.ret) before := by
  cases edge <;> simp_all only [receiverWriter] <;> omega

/-- The immediate raw birth parent itself realizes this predecessor-site need. -/
private theorem ret_parent_at {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.retMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.ret index))
    (entry : IsEntry reg.source) (need : Need)
    (site : need.position = receiverPred context (.ret index)) :
    Nonempty (SourceCover prev (.receiver context (.ret)) need) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have initial := edgeData.2.1 a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prev parent hp).source = ps at edge
    cases edge with
    | receiver _ before _ sourceEdge =>
      let recipe : Recipe code hcode hseed (.receiver context (.ret)) need :=
        .receiver context (.ret) need before
          (ret_entry_writer sourceEdge first)
          ((receiver_edge_predCell sourceEdge).trans site.symm)
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context before) = some source at eq
        cases eq
        exact ⟨parent, hp, hps⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member

/-- Actual entry-parent cut, with its site fixed by the source predecessor definition. -/
theorem ret_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.retMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.ret index))
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover prev (.receiver context (.ret))
      ⟨.cut, receiverPred context (.ret index)⟩) :=
  ret_parent_at prev reg edgeData context index registered entry _ rfl

/-- The exact requested unchanged need index, on the predecessor-position branch. -/
theorem ret_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.retMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.ret index))
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.receiver context (.ret))).length)
    (site : ((needs hcode hseed (.receiver context (.ret))).get i).position =
      receiverPred context (.ret index)) :
    Nonempty (SourceCover prev (.receiver context (.ret))
      ((needs hcode hseed (.receiver context (.ret))).get i)) :=
  ret_parent_at prev reg edgeData context index registered entry _ site

/-- Entry zero excludes the serial edge; the actual cross-stage edge supplies permission. -/
theorem cd_entry_writer {context : ReceiverContext code} 
    {index : Fin (context.cdMoves hcode hseed).length}
    {before : ReceiverRole hcode hseed context}
    (edge : ReceiverEdge before (.cd index)) (first : index.val = 0) :
    receiverWriter (.cd) before := by
  cases edge <;> simp_all only [receiverWriter] <;> omega

/-- The immediate raw birth parent itself realizes this predecessor-site need. -/
private theorem cd_parent_at {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.cdMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.cd index))
    (entry : IsEntry reg.source) (need : Need)
    (site : need.position = receiverPred context (.cd index)) :
    Nonempty (SourceCover prev (.receiver context (.cd)) need) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have initial := edgeData.2.1 a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prev parent hp).source = ps at edge
    cases edge with
    | receiver _ before _ sourceEdge =>
      let recipe : Recipe code hcode hseed (.receiver context (.cd)) need :=
        .receiver context (.cd) need before
          (cd_entry_writer sourceEdge first)
          ((receiver_edge_predCell sourceEdge).trans site.symm)
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro source eq
        change some (AuthSource.receiver context before) = some source at eq
        cases eq
        exact ⟨parent, hp, hps⟩
      · intro source member
        change source ∈ [] at member
        simp only [List.not_mem_nil] at member

/-- Actual entry-parent cut, with its site fixed by the source predecessor definition. -/
theorem cd_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.cdMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.cd index))
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover prev (.receiver context (.cd))
      ⟨.cut, receiverPred context (.cd index)⟩) :=
  cd_parent_at prev reg edgeData context index registered entry _ rfl

/-- The exact requested unchanged need index, on the predecessor-position branch. -/
theorem cd_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.cdMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.cd index))
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.receiver context (.cd))).length)
    (site : ((needs hcode hseed (.receiver context (.cd))).get i).position =
      receiverPred context (.cd index)) :
    Nonempty (SourceCover prev (.receiver context (.cd))
      ((needs hcode hseed (.receiver context (.cd))).get i)) :=
  cd_parent_at prev reg edgeData context index registered entry _ site

#check @probe_parent_branch
#check @reset_parent_branch
#check @ret_parent_branch
#check @cd_parent_branch
#print axioms probe_entry_writer
#print axioms reset_entry_writer
#print axioms ret_entry_writer
#print axioms cd_entry_writer
#print axioms probe_parent_cover
#print axioms reset_parent_cover
#print axioms ret_parent_cover
#print axioms cd_parent_cover
#print axioms probe_parent_branch
#print axioms reset_parent_branch
#print axioms ret_parent_branch
#print axioms cd_parent_branch

end Tile.Section4.Round3.R5StarReceiverEntryParents

/- Inhabited actual-index adapters after the two component namespaces. -/
namespace Tile.Section4.Round3.R5StarReceiverEntryParents

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep R5StarPredCell
open R5StarReceiverEntryParentGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The actual direct-parent cut is an inhabited unchanged need, with its actual receipt. -/
theorem probe_parent_exists {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.probe row index))
    (entry : IsEntry reg.source) :
    ∃ i : Fin (needs hcode hseed (.receiver context (.probe row))).length,
      (needs hcode hseed (.receiver context (.probe row))).get i =
        ⟨.cut, receiverPred context (.probe row index)⟩ ∧
      Nonempty (SourceCover prev (.receiver context (.probe row))
        ((needs hcode hseed (.receiver context (.probe row))).get i)) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  have member : (⟨.cut, receiverPred context (.probe row index)⟩ : Need) ∈
      needs hcode hseed (.receiver context (.probe row)) := by
    simpa only [needs] using probe_receiverPred_need_mem context row index first
  obtain ⟨i, same⟩ := List.mem_iff_get.mp member
  refine ⟨i, same, ?_⟩
  rw [same]
  exact probe_parent_cover prev reg edgeData context row index registered entry

/-- The actual direct-parent cut is an inhabited unchanged need, with its actual receipt. -/
theorem reset_parent_exists {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length)
    (registered : reg.source = .receiver context (.reset row index))
    (entry : IsEntry reg.source) :
    ∃ i : Fin (needs hcode hseed (.receiver context (.reset row))).length,
      (needs hcode hseed (.receiver context (.reset row))).get i =
        ⟨.cut, receiverPred context (.reset row index)⟩ ∧
      Nonempty (SourceCover prev (.receiver context (.reset row))
        ((needs hcode hseed (.receiver context (.reset row))).get i)) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  have member : (⟨.cut, receiverPred context (.reset row index)⟩ : Need) ∈
      needs hcode hseed (.receiver context (.reset row)) := by
    simpa only [needs] using reset_receiverPred_need_mem context row index first
  obtain ⟨i, same⟩ := List.mem_iff_get.mp member
  refine ⟨i, same, ?_⟩
  rw [same]
  exact reset_parent_cover prev reg edgeData context row index registered entry

/-- The actual direct-parent cut is an inhabited unchanged need, with its actual receipt. -/
theorem ret_parent_exists {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.retMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.ret index))
    (entry : IsEntry reg.source) :
    ∃ i : Fin (needs hcode hseed (.receiver context (.ret))).length,
      (needs hcode hseed (.receiver context (.ret))).get i =
        ⟨.cut, receiverPred context (.ret index)⟩ ∧
      Nonempty (SourceCover prev (.receiver context (.ret))
        ((needs hcode hseed (.receiver context (.ret))).get i)) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  have member : (⟨.cut, receiverPred context (.ret index)⟩ : Need) ∈
      needs hcode hseed (.receiver context (.ret)) := by
    simpa only [needs] using ret_receiverPred_need_mem context index first
  obtain ⟨i, same⟩ := List.mem_iff_get.mp member
  refine ⟨i, same, ?_⟩
  rw [same]
  exact ret_parent_cover prev reg edgeData context index registered entry

/-- The actual direct-parent cut is an inhabited unchanged need, with its actual receipt. -/
theorem cd_parent_exists {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (context : ReceiverContext code) 
    (index : Fin (context.cdMoves hcode hseed).length)
    (registered : reg.source = .receiver context (.cd index))
    (entry : IsEntry reg.source) :
    ∃ i : Fin (needs hcode hseed (.receiver context (.cd))).length,
      (needs hcode hseed (.receiver context (.cd))).get i =
        ⟨.cut, receiverPred context (.cd index)⟩ ∧
      Nonempty (SourceCover prev (.receiver context (.cd))
        ((needs hcode hseed (.receiver context (.cd))).get i)) := by
  have first : index.val = 0 := by
    simpa only [registered, IsEntry] using entry
  have member : (⟨.cut, receiverPred context (.cd index)⟩ : Need) ∈
      needs hcode hseed (.receiver context (.cd)) := by
    simpa only [needs] using cd_receiverPred_need_mem context index first
  obtain ⟨i, same⟩ := List.mem_iff_get.mp member
  refine ⟨i, same, ?_⟩
  rw [same]
  exact cd_parent_cover prev reg edgeData context index registered entry

#check probe_parent_exists
#check reset_parent_exists
#check ret_parent_exists
#check cd_parent_exists
#print axioms probe_parent_exists
#print axioms reset_parent_exists
#print axioms ret_parent_exists
#print axioms cd_parent_exists

end Tile.Section4.Round3.R5StarReceiverEntryParents
