/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.PredCell
import Tile.Construction.Family.FamNativeIntake

/-!
# The two cross-family seams of Lemma PC

`docs/r5-sender-fibre-proof.md` §1.2 (Lemma PC), review the source analysis §6.2, and
`docs/r5-transport-proof.md` §2.4 (HandoffLane-geo, LanePlace).
`Tile.Construction.Tower.PredCell.edge_predCell` takes two static seam statements as hypotheses;
both are proved here, so Lemma PC holds with no premise (`edge_predCell'`).

* **LanePlace** (`firstFrame_place`): for every receiver context and every point,
  `c.firstFrame.place v = c.place v`.  `c.place` is the lane cell `laneCell n e` of the incoming
  edge `e`, affine with linear part the quarter turn of `e.2 = c.side + 2 = c.turn`
  (`Tile.Construction.Family.FamNativeIntake.laneCell_translate` at `p = 0`).
* **TdnGateSeam** (`tdnGateSeam`): the only source handing off to odd Q6 is TDN pass 11's route,
  with target frame `frame.shift (0,17,-7)`; its last move is the route gate at local
  `(-1,18,-7)` (`Tile.Construction.Passes.Tdn.RouteJ.gate_ent`), which is `(0,17,-7) + (-1,1,0)`,
  the target context's gate cell `place (-1,1,0)`.
* **CdSelectSeam** (`cdSelectSeam`): the last CD move is the B_GATE entry of `cdFullJ` at
  local `(-1,1,0)` in the C′/D′ frame `cdPlace`; `cdPlace` is affine with linear part
  `rotP 2 side`, the quarter turn `rhoPow (2+side)` of the SELECT frame, so the gate is
  `selectFrame.place (-1,1,0)`.
-/

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ### List helper -/

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-! ### LanePlace -/

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-! ### TdnGateSeam -/

/-- A handoff into odd Q6 is TDN pass 11's route; its target frame is the `(0,17,-7)` shift. -/
theorem handoff_q6_frame {piece : SourcePiece} {frame : NativeFrame} {word : WordVersion}
    {parity : Bool} {frame' : NativeFrame}
    (h : piece.handoff frame = some (.q6 word parity frame')) :
    ∃ (w : WordVersion) (pass : Fin 12) (p : Bool),
      piece = .tdnRoute w pass p ∧ frame' = frame.shift (pos 0 17 (-7)) := by
  cases piece with
  | tdnRoute w pass p =>
      refine ⟨w, pass, p, rfl, ?_⟩
      simp only [SourcePiece.handoff] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, HandoffTarget.q6.injEq] at h
        exact h.2.2.symm
  | travelRoute w p mode key live =>
      simp only [SourcePiece.handoff, Tile.Construction.Passes.Out.OutgoingSource.travelReceiver]
          at h
      split at h <;> simp at h
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | tdmRoute w pass mode p =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | copy w p pass mode =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | _ => simp [SourcePiece.handoff] at h

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ### CdSelectSeam -/

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

#print axioms firstFrame_place
#print axioms handoff_q6_frame
#print axioms tdnRoute_last
#print axioms tdnGateSeam
#print axioms cdPlace_eq_select
#print axioms cdMoves_last
#print axioms cdSelectSeam
#print axioms edge_predCell'

end Tile.Construction.Tower.PredSeams
