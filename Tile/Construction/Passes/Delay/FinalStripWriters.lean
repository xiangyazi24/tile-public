/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.GenerationAncestry
import Tile.Construction.Passes.Delay.FinalCells

/-!
# The final turned DELAY strip is written by the deposits of the same run

The final DELAY gate `delayNew run` (final deposit key) hands the original word to TRAVEL in
`run.turnedFrame`.  On an actual run (stoppable, `Tile.Construction.Passes.Delay.Lineage`) the
gate's generation is the last one, and output `m < L` was deposited at generation `phasePass m` with
the bit `w[L-1-m]` (`Tile.Construction.Passes.Delay.Word.stage_keys`).  Each non-parent need of the
turned strip is a cell of one actual completed deposit piece of the same run
(`Tile.Construction.Passes.Delay.GenerationAncestry`):

* read `c`: output `L-1-c`, its read guard (`read_cell`);
* exit `c < L-1`: output `L-2-c`, its non-final exit guard (`exit_cell`);
* exit `L-1` and cap: output `0`, the first deposit's cap guard (`cap_cell`);
* stop: output `L-1` (the gate itself), the final stop guard (`stop_cell`).

The coordinates use `17 * phasePass m + depositOffset (phasePass m % 32) = 32 m + 17`.
`delay_final_entry_cover` closes every need of a DELAY-final entry with `Recipe.delayFinal`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FinalStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Passes.Out.OutgoingPassWriters
open Tile.Construction.Passes.Out.OutgoingStripCover
open Tile.Construction.Passes.Delay.Generation Tile.Construction.Passes.Delay.GenerationAncestry
open Tile.Construction.Passes.Delay.FinalCells

/-- The deposit schedule arithmetic. -/
theorem arith (m : Nat) :
    17 * (Tile.Construction.Passes.Delay.Transducer.phasePass m : Int) +
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
          (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32) =
      32 * (m : Int) + 17 := by
  unfold Tile.Construction.Passes.Delay.Transducer.phasePass
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
  omega

theorem turned_place (run : DelayRun) (q : Position 3) :
    run.turnedFrame.place q = run.entryFrame.place
      (pos (32 * (run.original.bits.length : Int) + 12 + q 1)
        (32 * (run.original.bits.length : Int) - 12 - q 0) (q 2)) := by
  rcases run with ⟨original, ⟨origin, turn⟩, mode, parity, generation⟩
  fin_cases turn <;> funext d <;> fin_cases d <;>
    simp [DelayRun.turnedFrame, NativeFrame.place,
      QuarterTurn.rotatePosition, Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> omega

theorem gen_place (R : DelayRun) (q : Position 3) :
    R.frame.place q = R.entryFrame.place (pos 0 (17 * (R.generation : Int)) 0 + q) :=
  Tile.Construction.Tower.PredCell.shift_place R.entryFrame _ q

/-- The final handoff. -/
theorem final_target (gate : Occurrence) (run : DelayRun)
    (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep) (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    (∃ phase bit first, run.key = .deposit phase bit first true) ∧
      context.word.bits = run.original.bits ∧ frame = run.turnedFrame := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · rename_i phase bit first heq
    simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨⟨phase, bit, first, heq⟩, rfl, rfl⟩
  · cases target

/-- An actual final gate sits at the last generation. -/
theorem final_generation (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits)
    {phase : Nat} {bit first : Bool} (hk : run.key = .deposit phase bit first true) :
    run.generation = lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with hlt | heq
  · exfalso
    obtain ⟨ph, hph⟩ := (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).1 _ hlt
    rw [← run_key_eq, hk] at hph
    rcases hph with h | ⟨_, _, h⟩ <;> cases h
  · exact heq

/-- The key of output `m`. -/
theorem deposit_key (run : DelayRun) (hw : Stoppable run.original.bits) (m : Nat)
    (hm : m < run.original.bits.length) :
    ({ run with generation := Tile.Construction.Passes.Delay.Transducer.phasePass m } :
        DelayRun).key =
      .deposit (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32)
        ((run.original.bits[run.original.bits.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = run.original.bits.length - 1)) := by
  rw [run_key_eq]
  exact (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2).1 m hm

/-- The literal cell of a deposit occurrence. -/
theorem deposit_position (w : Occurrence) (R : DelayRun)
    (dep : ∃ phase bit first final, R.key = .deposit phase bit first final)
    (hs : w.source = .delayNew R dep)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (depositParams R dep)).length)
    (hi : w.index.val = i.val) :
    w.position = w.frame.place (Position.translate
      (columnOrigin R.word.bits.length (R.word.bits.length - 1))
      (pos (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _ i).1
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _ i).2.1
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _ i).2.2)) := by
  have hlen : i.val < ((SourcePiece.delayNew R dep).moves w.frame.turn).length := by
    simp [SourcePiece.moves]
  rw [writer_position w (.delayNew R dep) w.frame ⟨i.val, hlen⟩ hs rfl hi]
  simp [SourcePiece.moves]

/-- Turned-strip local coordinates in the entry frame. -/
def turnedLocal (L : Nat) (q : Position 3) : Position 3 :=
  pos (32 * (L : Int) + 12 + q 1) (32 * (L : Int) - 12 - q 0) (q 2)

theorem read_coord (L cv : Nat) (hc : cv < L) (b : Bool) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1 - cv) : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos (44 + (if b then 0 else 2))
            (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
                (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1 - cv) % 32) + 1)
            0) =
      turnedLocal L (Position.translate (columnOrigin L cv)
        (Tile.Construction.Passes.Delay.Driver.readGuard b)) := by
  have h := arith (L - 1 - cv)
  have hcast : ((L - 1 - cv : Nat) : Int) = (L : Int) - 1 - cv := by omega
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L),
      Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  cases b <;> funext d <;> fin_cases d <;>
    simp
        [turnedLocal, pos, Position.translate,
        Tile.Construction.Passes.Delay.Driver.readGuard] <;> omega

theorem exit_coord (L cv : Nat) (hc : cv + 1 < L) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 2 - cv) : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos 46
            (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
                (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 2 - cv) % 32) + 4)
            0) =
      turnedLocal L (Position.translate (columnOrigin L cv)
        (Tile.Construction.Passes.Delay.Driver.exitGuard false)) := by
  have h := arith (L - 2 - cv)
  have hcast : ((L - 2 - cv : Nat) : Int) = (L : Int) - 2 - cv := by omega
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L),
      Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : cv < L)]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  funext d
  fin_cases d <;>
    simp
        [turnedLocal, pos, Position.translate,
        Tile.Construction.Passes.Delay.Driver.exitGuard] <;> omega

theorem cap_coord (L : Nat) (hL : 2 ≤ L) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass 0 : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
              (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32) - 28) 1) =
      turnedLocal L (Position.translate (columnOrigin L (L - 1)) (pos 31 1 1)) := by
  have h := arith 0
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L)]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  funext d
  fin_cases d <;> simp [turnedLocal, pos, Position.translate] <;> omega

theorem stop_coord (L : Nat) (hL : 2 ≤ L) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1) : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos 52 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
              (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1) % 32) + 4) 4) =
      turnedLocal L (pos (-1) 8 4) := by
  have h := arith (L - 1)
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L)]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  funext d
  fin_cases d <;> simp [turnedLocal, pos, Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The writer obligation of a final DELAY gate. -/
def FinalWriters {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N) (run : DelayRun)
    (context : RunContext) (frame : NativeFrame) : Prop :=
  ∀ need ∈ strip context.word frame, need.kind ≠ .parent →
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      DelayWriter run writer.source ∧
      (∃ old : DelayRun, writer.source.context.kind = .delay old ∧ writer.frame = old.frame) ∧
      writer.position = need.position

/-- **Deposit cell writer.** Every cell of the deposit path of output `m` of an actual final
run is written by an actual completed deposit piece of the same run. -/
theorem deposit_cell_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (hw : Stoppable run.original.bits)
    (hgen : run.generation = lastGeneration run.original.bits)
    (m : Nat) (hm : m < run.original.bits.length) (q :
        Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points
        (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32)
      ((run.original.bits[run.original.bits.length - 1 - m]?).getD false)
      (decide (m = 0)) (decide (m = run.original.bits.length - 1))) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      DelayWriter run writer.source ∧
      (∃ old : DelayRun, writer.source.context.kind = .delay old ∧ writer.frame = old.frame) ∧
      writer.position = run.entryFrame.place
        (pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass m : Int)) 0 +
          Position.translate (columnOrigin run.original.bits.length (run.original.bits.length - 1))
            (pos q.1 q.2.1 q.2.2)) := by
  have hk := deposit_key run hw m hm
  obtain ⟨Rg, hRg⟩ : ∃ Rg : DelayRun,
      Rg = ({ run with generation := Tile.Construction.Passes.Delay.Transducer.phasePass m } :
          DelayRun) := ⟨_, rfl⟩
  rw [← hRg] at hk
  have hle : Tile.Construction.Passes.Delay.Transducer.phasePass m ≤ run.generation := by
    rw [hgen]; unfold lastGeneration Tile.Construction.Passes.Delay.Transducer.phasePass; omega
  -- an actual completed deposit piece of generation `phasePass m`
  obtain ⟨a, ha, b, dep', hb, bs, bl⟩ : ∃ (a : history.NonseedOccurrence)
      (ha : history.rank a ≤ history.rank p) (b : Occurrence)
      (dep' : ∃ phase bit first final, Rg.key = .deposit phase bit first final),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing b ∧ b.source = .delayNew Rg dep' ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length := by
    by_cases hlt : Tile.Construction.Passes.Delay.Transducer.phasePass m < run.generation
    · obtain ⟨a, ha, b, dep', hb, bs, bl⟩ := deposit_writer T p hp gate registered run
        (by rw [piece]; rfl) _ hlt _ _ _ _ (hRg ▸ hk)
      exact ⟨a, le_of_lt ha, b, hRg ▸ dep', hb, by rw [bs]; subst hRg; rfl, bl⟩
    · have e : Rg = run := by rw [hRg]; congr; omega
      subst e
      exact ⟨p, le_rfl, gate, dep, registered, piece, last⟩
  have hnp : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams Rg dep') =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points
          (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32)
        ((run.original.bits[run.original.bits.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = run.original.bits.length - 1)) := by
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [show Tile.Construction.Passes.Delay.DepositRepairStock.key (depositParams Rg dep') =
        Rg.key from rfl, hk]
  rw [← hnp] at hq
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
  have hlen : i.val < (b.source.moves b.frame.turn).length := by
    rw [bs]; simp [SourcePiece.moves]
  obtain ⟨a', ha', w, hw', ws, wf, wi⟩ :=
    piece_index_writer T _ a (lt_of_le_of_lt ha hp) rfl b hb (by rw [bs]; trivial) i.val
      (by omega)
  have hpos := deposit_position w Rg dep' (ws.trans bs) i wi
  have hkind : w.source.context.kind = .delay Rg := by rw [ws, bs]; rfl
  have hframe := Tile.Construction.Passes.Delay.StripWriters.gate_frame w Rg hkind
  refine ⟨a', le_trans ha' ha, w, hw', ?_, ⟨Rg, hkind, hframe⟩, ?_⟩
  · rw [ws, bs]
    subst hRg
    exact ⟨rfl, rfl, rfl, rfl, hle⟩
  · rw [hpos, hframe, gen_place]
    have hL : Rg.word.bits.length = run.original.bits.length := by
      rw [hRg]; exact Tile.Construction.Passes.Delay.Word.stageRow_length _ _
    have hE : Rg.entryFrame = run.entryFrame := by rw [hRg]
    have hG : Rg.generation = Tile.Construction.Passes.Delay.Transducer.phasePass m := by rw [hRg]
    rw [hL, hE, hG]
    congr 3
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point, List.get_eq_getElem]
        at hi ⊢
    rw [hi]

/-- **Final DELAY strip writers.** -/
theorem final_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    FinalWriters T p hp run context frame := by
  obtain ⟨⟨phase, bit, first, hk⟩, hbits, rfl⟩ :=
    final_target gate run dep piece context frame target
  obtain ⟨hw, hg⟩ := Tile.Construction.Passes.Delay.Lineage.delay_run_ready T p hp gate registered
      run
    (by rw [piece]; rfl)
  have hgen := final_generation run hw hg hk
  have hL2 : 2 ≤ run.original.bits.length := hw.2
  have hlen : context.word.bits.length = run.original.bits.length := by rw [hbits]
  have writer := deposit_cell_writer T p hp gate registered run dep piece last hw hgen
  intro need member notParent
  rcases strip_cases context.word run.turnedFrame member with
    ⟨column, rfl | rfl⟩ | rfl | rfl | rfl
  · -- read: output `L-1-c`
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.original.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    have hm : run.original.bits.length - 1 - cv < run.original.bits.length := by omega
    have hidx : run.original.bits.length - 1 - (run.original.bits.length - 1 - cv) = cv := by
      omega
    have hbv : context.word.bits.get column =
        (run.original.bits[run.original.bits.length - 1 -
          (run.original.bits.length - 1 - cv)]?).getD false := by
      rw [hidx, List.getElem?_eq_getElem hc, Option.getD_some,
        Tile.Construction.Tower.PredCell.get_congr_list hbits column ⟨cv, hc⟩ hcv]
      rfl
    obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ :=
      writer _ hm _ (read_cell _ _ _ _)
    refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
    rw [wpos]
    show _ = run.turnedFrame.place _
    rw [turned_place, hbv, hcv, hlen]
    exact congrArg run.entryFrame.place (read_coord _ cv hc _)
  · -- exit
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.original.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    show ∃ _ _ _, _ ∧ _ ∧ _ ∧ _ = run.turnedFrame.place _
    rw [turned_place, hcv, hlen]
    by_cases hfin : cv + 1 = run.original.bits.length
    · -- the final exit is the cap guard, written by output 0
      have hd : decide (cv + 1 = run.original.bits.length) = true := decide_eq_true hfin
      have hcv' : cv = run.original.bits.length - 1 := by omega
      rw [hd]
      have hq : ((45 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
          (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32) - 28, (1 : Int)) ∈
          Tile.Construction.Passes.Delay.DepositRepairGeometry.points
              (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32)
            ((run.original.bits[run.original.bits.length - 1 - 0]?).getD false)
            (decide (0 = 0)) (decide (0 = run.original.bits.length - 1)) := by
        have h0 : decide (0 = run.original.bits.length - 1) = false := decide_eq_false (by omega)
        rw [h0, show decide (0 = 0) = true from rfl]
        exact cap_cell _ _
      obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer 0 (by omega) _ hq
      refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
      rw [wpos, hcv']
      exact congrArg run.entryFrame.place (cap_coord _ hL2)
    · have hd : decide (cv + 1 = run.original.bits.length) = false := decide_eq_false hfin
      rw [hd]
      have hc1 : cv + 1 < run.original.bits.length := by omega
      have hq : ((46 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
          (Tile.Construction.Passes.Delay.Transducer.phasePass (run.original.bits.length - 2 - cv) %
              32) + 4, (0 : Int)) ∈
          Tile.Construction.Passes.Delay.DepositRepairGeometry.points
            (Tile.Construction.Passes.Delay.Transducer.phasePass
                (run.original.bits.length - 2 - cv) % 32)
            ((run.original.bits[run.original.bits.length - 1 -
              (run.original.bits.length - 2 - cv)]?).getD false)
            (decide (run.original.bits.length - 2 - cv = 0))
            (decide (run.original.bits.length - 2 - cv = run.original.bits.length - 1)) := by
        have h0 : decide (run.original.bits.length - 2 - cv = run.original.bits.length - 1) =
            false := decide_eq_false (by omega)
        rw [h0]
        exact exit_cell _ _ _
      obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer _ (by omega) _ hq
      refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
      rw [wpos]
      exact congrArg run.entryFrame.place (exit_coord _ cv hc1)
  · -- cap: written by output 0
    have hq : ((45 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32) - 28, (1 : Int)) ∈
        Tile.Construction.Passes.Delay.DepositRepairGeometry.points
            (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32)
          ((run.original.bits[run.original.bits.length - 1 - 0]?).getD false)
          (decide (0 = 0)) (decide (0 = run.original.bits.length - 1)) := by
      have h0 : decide (0 = run.original.bits.length - 1) = false := decide_eq_false (by omega)
      rw [h0, show decide (0 = 0) = true from rfl]
      exact cap_cell _ _
    obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer 0 (by omega) _ hq
    refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
    rw [wpos]
    show _ = run.turnedFrame.place _
    rw [turned_place, hlen]
    exact congrArg run.entryFrame.place (cap_coord _ hL2)
  · -- stop: written by output `L-1`, the gate's own deposit
    have hq : ((52 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        (Tile.Construction.Passes.Delay.Transducer.phasePass (run.original.bits.length - 1) % 32) +
            4, (4 : Int)) ∈
        Tile.Construction.Passes.Delay.DepositRepairGeometry.points
          (Tile.Construction.Passes.Delay.Transducer.phasePass (run.original.bits.length - 1) % 32)
          ((run.original.bits[run.original.bits.length - 1 -
            (run.original.bits.length - 1)]?).getD false)
          (decide (run.original.bits.length - 1 = 0))
          (decide (run.original.bits.length - 1 = run.original.bits.length - 1)) := by
      have h0 : decide (run.original.bits.length - 1 = 0) = false := decide_eq_false (by omega)
      rw [h0, show decide (run.original.bits.length - 1 = run.original.bits.length - 1) = true from
        decide_eq_true rfl]
      exact stop_cell _ _
    obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer _ (by omega) _ hq
    refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
    rw [wpos]
    show _ = run.turnedFrame.place _
    rw [turned_place]
    exact congrArg run.entryFrame.place (stop_coord _ hL2)
  · exact (notParent rfl).elim

/-- **The final DELAY recipe.** -/
theorem final_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c) (writer : Occurrence)
    (hw : (prevOf T c hc a ha).source = .outgoing writer)
    (allowed : DelayWriter run writer.source)
    (writerFrame : ∃ old : DelayRun, writer.source.context.kind = .delay old ∧
      writer.frame = old.frame)
    (need : Need) (site : writer.position = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing context frame) need) := by
  refine ⟨{
    recipe := .delayFinal context frame need gate writer run dep piece target last allowed
      writerFrame site
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source equal
    have same : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj equal
    exact ⟨a, ha, hw.trans same⟩
  · intro source member
    simp only [Recipe.auxiliary, List.mem_singleton] at member
    subst source
    exact ⟨p, hp, registered⟩

/-- **DELAY-final entry cover.** -/
theorem delay_final_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (hreg : reg.source = .outgoing after) (entry : IsEntry reg.source)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (target : gate.source.handoff gate.frame = some (.outgoing after.source.context after.frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  by_cases parent : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent
  · exact Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_parent_branch (prevOf T c hc)
      reg hedge after hreg
      entry i parent
  · have member : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
        strip after.source.context.word after.frame := by
      have h := List.get_mem (needs hcode hseed (.outgoing after.source.context after.frame)) i
      simpa only [needs] using h
    obtain ⟨a, ha, writer, hw, allowed, writerFrame, site⟩ :=
      final_writers T p (hc ▸ hp) gate registered run dep piece last _ _ target _ member parent
    exact final_cover T c hc p hp gate registered run dep piece _ _ target last a
      (lt_of_le_of_lt ha hp) writer hw allowed writerFrame _ site

#print axioms arith
#print axioms turned_place
#print axioms gen_place
#print axioms final_target
#print axioms final_generation
#print axioms deposit_key
#print axioms deposit_position
#print axioms read_coord
#print axioms exit_coord
#print axioms cap_coord
#print axioms stop_coord
#print axioms deposit_cell_writer
#print axioms final_writers
#print axioms final_cover
#print axioms delay_final_entry_cover

end Tile.Construction.Passes.Delay.FinalStripWriters
