/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.TightBox

/-! # Tight local boxes of the actual outgoing legs

`docs/r5-m3-proof.md` §7.2 (P9). The checked `at_source_local_box` places every source cell of
pass `i` of leg `idx` in `LocalBox` (heights `[-8, 18]`). Here the same `At` clause places it in
the tight box of its segment kind (`Tile.Construction.Arm.TightBox.TightSeg`): heights `≤ 11`
outside LIFT, and the four `liftPass` piece boxes on LIFT. The DELAY station paths have heights
`0…7` (`dly_station_z`); every other DELAY piece already sits below height `11`.
-/
set_option autoImplicit false
namespace Tile.Construction.Arm.TightLeg
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext
    RunKind DelayRun)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)
open Tile.Construction.Arm.TightBox

section Delay
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.Cube (mem_continuing tail_box rest_box drop_continuing
    mem_points polyline_box
  repaired_box mem_cleanCorners)

/-- **Every DELAY source cell lies at height `-3…11`** of its generation frame. -/
theorem delay_z (piece : SourcePiece) (run : DelayRun)
    (hk : piece.context.kind = .delay run) (hL : 1 ≤ run.word.bits.length) (j : Fin 4)
    {m : StringMove} (hm : m ∈ piece.moves j) : -3 ≤ (ptOf m.1).2.2 ∧ (ptOf m.1).2.2 ≤ 11 := by
  cases piece with
  | delayStation run' c =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    have hpos := (congrArg (m0.1 ∈ ·) (Tile.Construction.Passes.Delay.Positions.localMoves_positions
        run'.mode
      run'.parity (Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt (.delay run'.initial)
          run'.word.bits c.val)
      (run'.word.bits[c.val]'c.isLt))).mp (List.mem_map.mpr ⟨m0, hm0, rfl⟩)
    have hb := dly_station_z _ _ _ _ hpos
    have hc := c.isLt
    rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    omega
  | delayIdle run' phase key =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    show -3 ≤ (ptOf m0.1).2.2 ∧ (ptOf m0.1).2.2 ≤ 11
    rcases mem_continuing _ _ _ _ hm0 with hpre | hrest
    · unfold Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece at hpre
      have := tail_box _ _ _ (mem_points _ _ hpre)
      simp only [InBox] at this; omega
    · have := rest_box _ _ _ _ hL hrest
      simp only [InBox] at this; omega
  | delayNew run' h =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ph, bit, first, final, hkey⟩ := h
    obtain ⟨hv1, hv2, hf, -⟩ :=
        Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      run'.finalState ph bit first final hkey
    have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
            ⟨ph, bit, first, final, hkey⟩) =
        Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
      have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key
          (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
              ⟨ph, bit, first, final, hkey⟩) =
          .deposit ph bit first final := hkey
      unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      rw [hk']
    have hbox : ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
            ⟨ph, bit, first, final, hkey⟩),
        InBox 31 52 (-12) 24 (-3) 5 q := by
      rw [hpts]
      exact polyline_box _ (fun q hq => repaired_box _ bit first final ⟨hv1, hv2⟩ hf q
        (mem_cleanCorners _ hq))
    have hq := hbox _ (List.getElem_mem i.isLt)
    show -3 ≤ (ptOf (Position.translate _ _)).2.2 ∧ (ptOf (Position.translate _ _)).2.2 ≤ 11
    rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
    simp only [InBox, Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
        Tile.Checker.TreeStock.pos] at hq ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    omega
  | delayTail run' deposit continuing =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    show -3 ≤ (ptOf m0.1).2.2 ∧ (ptOf m0.1).2.2 ≤ 11
    rw [drop_continuing] at hm0
    have := rest_box _ _ _ _ hL hm0
    simp only [InBox] at this; omega
  | _ => simp [SourcePiece.context] at hk

end Delay

/-- **Tight local box of an actual outgoing leg.** Every source cell of pass `i` of leg `idx`
lies, in the leg frame, in the tight box of its segment kind. -/
theorem at_source_tight {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At n root bay s idx i P.context f) (ha : a ∈ P.moves f.turn) :
    f = fr n root bay s idx i ∧
      TightSeg (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ) (segAt bay idx) (ptOf a.1) := by
  refine ⟨Tile.Construction.Arm.Consistent.at_frame_eq hA, ?_⟩
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  have hL : 1 ≤ P.context.word.bits.length := by
    rw [hlen]
    have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
    omega
  rw [← hlen]
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    have hk := hcl.2.2.1
    change InBox _ _ _ _ _ _ (ptOf a.1)
    cases P with
    | outStation word side odd c trace => exact outStation_t word side odd c trace _ ha
    | outExtra word side odd exit => exact outExtra_t word side odd exit _ ha
    | bterm word side odd exit => exact bterm_t word side odd exit _ ha
    | _ => simp [SourcePiece.context] at hk
  | lift =>
    rw [hseg] at hcl
    change LiftB _ (ptOf a.1)
    cases P with
    | lift1 word p key live => exact lift1_t word p key live hL _ ha
    | copy word p pass mode => exact copy_t word p pass mode hL _ ha
    | _ =>
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
        simp [SourcePiece.context] at hp
  | trv j =>
    rw [hseg] at hcl
    obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl
    change InBox _ _ _ _ _ _ (ptOf a.1)
    cases P with
    | travelStation word p mode c => exact travelStation_t word p mode c _ ha
    | travelRoute word p mode key live => exact travelRoute_t word p mode key live hL _ ha
    | _ => simp [SourcePiece.context] at hp
  | tdm j =>
    rw [hseg] at hcl
    obtain ⟨-, h3, p, hp, -⟩ := hcl
    change InBox _ _ _ _ _ _ (ptOf a.1)
    cases P with
    | tdmStation word pass mode p c => exact tdmStation_t word pass mode p c _ ha
    | tdmRoute word pass mode p => exact tdmRoute_t word pass mode p hL _ ha
    | _ => simp [SourcePiece.context] at hp
  | tdn =>
    rw [hseg] at hcl
    obtain ⟨-, h3, p, hp, -⟩ := hcl
    change Tile.Construction.Transport.PieceBoxRoutes.StdBox _ (ptOf a.1)
    refine Tile.Construction.Passes.Out.OutgoingEnvelope.std_piece_box P ?_ hL f.turn ha
    intro run hrun
    rw [hp] at hrun
    cases hrun
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run, hctx, -, -, -, -, -, -⟩ := hcl
    have hk : P.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = P.context.word.bits.length := by rw [hctx]
    have hz := delay_z P run hk (by rw [hrl]; exact hL) f.turn ha
    have hb := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run hk (by rw [hrl]; exact hL)
        f.turn ha
    rw [hrl] at hb
    change InBox _ _ _ _ _ _ (ptOf a.1)
    simp only [InBox] at hb ⊢
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hz.1, hz.2⟩

end Tile.Construction.Arm.TightLeg

#print axioms Tile.Construction.Arm.TightLeg.delay_z
#print axioms Tile.Construction.Arm.TightLeg.at_source_tight
