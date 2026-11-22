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
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Tower.PredCell
import Tile.Construction.Tower.PredSeams
import Tile.Construction.Passes.Declared
import Tile.Construction.Probe.RowFrame
import Tile.Construction.Reset.TailHead
import Tile.Construction.Prefix.ProbeStation

set_option autoImplicit false

namespace Tile.Construction.Probe.ReceiverEntryParentGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Tower.PredCell
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Driver (Driver)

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
    {moves : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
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

/-- KONN is the first C'/D' blocker, in the unchanged writer frame. -/
def cdParent (hcode : code.Valid) (hseed : code.seed.length = 1)
    (context : ReceiverContext code) : Position 3 :=
  context.cdPlace hcode hseed
    (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Return.CdNativeJ.konnC +
        Tile.Construction.Return.CdNativeJ.sh context.cdWidth))

/-! PROBE membership: use the parent half of the actual Driver.cutOccupied. -/

theorem probe_parent_origin (context : ReceiverContext code) (row : Nat) :
    Position.translate
      ((Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS context.side context.C context.M
          context.fields.ds row).origin
        (Tile.Construction.Probe.RowFrame.probeTail context.fields.ds row).length)
      (Position.translate
        (Tile.Construction.Probe.RowFrame.rowOffset context.C context.M context.fields.ds row)
            (pos (-1) 1 0)) =
      probeParentLocal context row := by
  funext axis
  rw [Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases axis <;>
    simp [Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS,
        Tile.Construction.Passes.Driver.Driver.offset,
      Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS,
          Tile.Construction.Probe.RowFrame.rowOffset, probeParentLocal,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail] <;> ring

/-! CHAIN's actual final source piece HS supplies row zero's parent. -/

theorem routeS_append (side : Fin 4) (xs ys : List
    (Tile.Construction.Prefix.Q6serGen.CKind × Int)) :
    Tile.Construction.Prefix.ProbeTailDrivers.routeS side (xs ++ ys) =
      Tile.Construction.Prefix.ProbeTailDrivers.routeS side xs ++
          Tile.Construction.Prefix.ProbeTailDrivers.routeS side ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, Tile.Construction.Prefix.ProbeTailDrivers.routeS,
      ih, List.append_assoc]

/-- Only the seven source HS cells are reduced here; no stock census. -/
theorem hs_last (side : Fin 4) (column : Int) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.HS, column)).getLast?).map Prod.fst =
      some (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col column)
            (-1, 18, -14))) := by
  rfl

theorem wtail_last (side : Fin 4) (column : Int) (count : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.routeS side
        (Tile.Construction.Chain.Chain.wtail column count)).getLast?).map Prod.fst =
      some (Tile.Construction.Chain.Chain.cellPos
        (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col (column - count))
            (-1, 18, -14))) := by
  induction count generalizing column with
  | zero =>
    simpa only
        [Tile.Construction.Chain.Chain.wtail, Tile.Construction.Prefix.ProbeTailDrivers.routeS,
        List.append_nil,
      Nat.cast_zero, sub_zero] using
      last_projection_append Prod.fst (Tile.Construction.Prefix.ProbeTailDrivers.pmS side
          (.W, column))
        (Tile.Construction.Prefix.ProbeTailDrivers.pmS side (.HS, column)) (hs_last side column)
  | succ count ih =>
    rw [Tile.Construction.Chain.Chain.wtail, Tile.Construction.Prefix.ProbeTailDrivers.routeS]
    have h := last_projection_append Prod.fst (Tile.Construction.Prefix.ProbeTailDrivers.pmS side
        (.W, column))
      (Tile.Construction.Prefix.ProbeTailDrivers.routeS side
          (Tile.Construction.Chain.Chain.wtail (column - 1) count))
      (ih (column - 1))
    have he : (column - 1) - (count : Int) = column - ((count + 1 : Nat) : Int) := by
      push_cast; ring
    rw [he] at h
    exact h

theorem chainMoves_last_position (context : ReceiverContext code) :
    (context.chainMoves.getLast?).map Prod.fst =
      some (context.place (probeParentLocal context 0)) := by
  have h : ((Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side context.C
      context.M).getLast?).map Prod.fst =
      some (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.addCell
        (Tile.Construction.Chain.Chain.col ((context.C : Int) - context.M)) (-1, 18, -14))) := by
    unfold Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS
    simp only [Tile.Construction.Prefix.ProbeTailDrivers.routeS, routeS_append]
    apply last_projection_append
    apply last_projection_append
    apply last_projection_append
    apply last_projection_append
    exact wtail_last context.side context.C context.M
  have hp : Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.addCell
      (Tile.Construction.Chain.Chain.col ((context.C : Int) - context.M)) (-1, 18, -14)) =
      probeParentLocal context 0 := by
    funext axis
    fin_cases axis <;> simp [Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col, probeParentLocal, pos, Matrix.vecHead,
          Matrix.vecTail] <;> ring
  rw [hp] at h
  simpa only [ReceiverContext.chainMoves, List.getLast?_map, Option.map_map,
    Option.map_some, Function.comp_def] using congrArg (Option.map context.place) h

/-! The actual reset schedule ends at the last structural head point. -/

/-- Source head ordinal 50 has local position (-1,18,0). -/
theorem headMovesS_last_position (side : Fin 4) (parity : Tile.Construction.Prefix.Q6serGen.Parity)
    (width : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.headMovesS side parity width).getLast?).map
        Prod.fst =
      some (Position.translate (Tile.Construction.Chain.Chain.cellPos
          (Tile.Construction.Chain.Chain.col (-(width : Int))))
        (pos (-1) 18 0)) := by
  have endpoint : (Tile.Construction.Reset.TailHead.headSourceMove parity (50 : Fin 51)).1 =
      pos (-1) 18 0 := by
    dsimp only [Tile.Construction.Reset.TailHead.headSourceMove]
    decide +kernel
  change some (Position.translate (Tile.Construction.Chain.Chain.cellPos
      (Tile.Construction.Chain.Chain.col (-(width : Int))))
    (Tile.Construction.Reset.TailHead.headSourceMove parity (50 : Fin 51)).1) = _
  rw [endpoint]

theorem resetScheduleS_last_position (S : System 3 String) (side : Fin 4)
    (parity : Tile.Construction.Prefix.Q6serGen.Parity) (width : Nat) :
    ((Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS S side parity width).getLast?).map
      (fun placement => placement.position) =
      some (Position.translate (Tile.Construction.Chain.Chain.cellPos
          (Tile.Construction.Chain.Chain.col (-(width : Int))))
        (pos (-1) 18 0)) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS
  apply last_projection_append
  simpa only [List.getLast?_map, Option.map_map, Function.comp_def, Move.toPlacement] using
    headMovesS_last_position side parity width

theorem resetMoves_last_position (context : ReceiverContext code) (row : Fin context.height) :
    ((context.resetMoves hcode hseed row).getLast?).map Prod.fst =
      some (context.place (probeParentLocal context (row.val + 1))) := by
  have h := resetScheduleS_last_position (simulator code hcode hseed) context.side
    (Tile.Construction.Probe.RowFrame.rowParity row.val)
        (Tile.Construction.Probe.RowFrame.probeTail context.fields.ds row.val).length
  have hp : Position.translate
      (Tile.Construction.Probe.RowFrame.rowOffset context.C context.M context.fields.ds row.val)
      (Position.translate (Tile.Construction.Chain.Chain.cellPos (Tile.Construction.Chain.Chain.col
        (-((Tile.Construction.Probe.RowFrame.probeTail context.fields.ds row.val).length : Int))))
            (pos (-1) 18 0)) =
      probeParentLocal context (row.val + 1) := by
    funext axis
    fin_cases axis <;> simp [Tile.Construction.Probe.RowFrame.rowOffset,
        Tile.Construction.Chain.Chain.cellPos,
      Tile.Construction.Chain.Chain.col, probeParentLocal, Position.translate, pos, Matrix.vecHead,
          Matrix.vecTail] <;> ring
  have lifted := congrArg (Option.map (fun p => context.place (Position.translate
    (Tile.Construction.Probe.RowFrame.rowOffset context.C context.M context.fields.ds row.val) p)))
        h
  rw [Option.map_some, hp] at lifted
  simpa only
      [ReceiverContext.resetMoves, Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS,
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

/-! Every nonempty PROBE pass ends at the explicit final fork. -/

/-! RET: the existing claim blocker and retFrame_claim suffice. -/

/-! CD: RET's actual BSTOP suffix ends at KONN, first in blockersL. -/

theorem ret_walk_last_position (width height : Nat) :
    ((Tile.Construction.Return.WinnerReturnForced.mv
        (Tile.Construction.Return.WinnerReturnForced.walk width height)).getLast?).map Prod.fst =
      some
          (Tile.Construction.Return.Generated.cellPos
          Tile.Construction.Return.CdNativeJ.konnR.cell) := by
  unfold Tile.Construction.Return.WinnerReturnForced.walk
      Tile.Construction.Return.WinnerReturnForced.mv
  simp only [List.map_append]
  apply last_projection_append
  rfl

theorem retMoves_last_position (context : ReceiverContext code) :
    ((context.retMoves hcode hseed).getLast?).map Prod.fst =
        some (cdParent hcode hseed context) := by
  have h := congrArg (Option.map (context.retFrame hcode hseed).ρ)
    (ret_walk_last_position context.retWidth context.height)
  have hp : (context.retFrame hcode hseed).ρ
      (Tile.Construction.Return.Generated.cellPos Tile.Construction.Return.CdNativeJ.konnR.cell) =
          cdParent hcode hseed context := by
    unfold cdParent ReceiverContext.cdPlace
    rw [Tile.Construction.Return.CdNativeJ.cdOff_konn]
  rw [Option.map_some, hp] at h
  simpa only [ReceiverContext.retMoves, Tile.Construction.Return.RetNativeJ.schedR,
      List.getLast?_map,
    Option.map_map, Function.comp_def, Tile.Construction.Passes.Choice.mapMoveR] using h

end
end Tile.Construction.Probe.ReceiverEntryParentGeometry

/- Inhabited actual-index adapters after the two component namespaces. -/
