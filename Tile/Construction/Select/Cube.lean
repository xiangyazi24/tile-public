/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ReceiverCube
import Tile.Construction.Take.Address
import Tile.Construction.Chain.LiftOutBox
import Tile.Construction.Align.ApBox

/-! # SELECT station and return roles lie in the receiver cube

`Tile.Construction.Labels.EnvelopeInduction.SelectCube` and `SelectReturnCube` ask that every SELECT
station / extra / keyed-return role anchored at a receiver context (its word
version, select side, even parity and `selectFrame`) lies in the receiver's cube.

The SELECT frame is the C′/D′ frame point `cdPlace 0` turned by `2 + side`
(`selectFrame_place`): a local point `u` is placed at
`centre + R (cdOff (C - M) - claimPos (M + 1) h + u)`. Its centred offset is
`(-(32 C + 81) + u₀, -(17 h + 39) + u₁, u₂)` before the turn, which for every
local point of the SELECT and dispatch passes (`x ∈ [-60, 32 C + 92]`,
`y ∈ [-100, 34 h + 180]`, `z ∈ [-110, 80]`) stays inside the cube half-width `17 h + 170`
(`select_point_cube`). The local points are:

* station slots: column origin `(32 col, 0, 0)` plus an even CBP slot in
  `[-1,31]×[-1,20]×[0,7]` (`Tile.Construction.Chain.LiftOutBox.bfData_slots`);
* the final extra `(32 col + 31, 2, 0)`;
* keyed-return cells `cellsM (L - 1)` (`Tile.Construction.Align.ApBox.ret_xz`,
  `Tile.Construction.Return.RetSep.ret_y`).

`registrationEnvelope_of_dispatch` then reduces `RegistrationEnvelope` to the
dispatch/outgoing invariant pair alone. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Select.Cube
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Intake.ReceiverCube (receiverC_eq receiverM_eq receiverHeight_eq
    context_centre
  rotate_bounds translate_centre_eq_at)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator


variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A displacement within the cube half-width keeps the centre's block. -/
theorem blockIndex_translate_centre_wide (n : ℕ) (q v : Position 3)
    (h0 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 0 ∧ v 0 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h1 : -(17 * Tile.Construction.Chain.RetentionHome.hz n + 150) ≤ v 1 ∧ v 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 150)
    (h2 : -100 ≤ v 2 ∧ v 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) =
      q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, -, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- The SELECT frame: RET's C′/D′ point `cdPlace 0`, turned by `2 + side`. -/
theorem selectFrame_place (context : ReceiverContext code) (u : Position 3) :
    (context.selectFrame hcode hseed).place u =
      context.centre hcode hseed +
        (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
            (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
                receiverM code.tiles.length) + 0) -
          Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
            (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
              (receiverHeight code.tiles.length))) +
        Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) u := by
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : ∀ p, Tile.Construction.Return.RetNativeJ.rotP 2 context.side p =
      Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) p := fun p =>
    Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie p
  simp only
      [ReceiverContext.selectFrame, Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place,
    ReceiverContext.cdPlace, ReceiverContext.retFrame, Tile.Construction.Return.RetNativeJ.retFrame,
    Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
    ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
  rfl

/-- **A SELECT-frame point of the SELECT/dispatch local box is in the receiver cube.** -/
theorem select_point_cube (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -100 ≤ u 1 ∧ u 1 ≤ 34 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) +
        180)
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        ((context.selectFrame hcode hseed).place u) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  set w : Position 3 :=
    Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
        receiverM code.tiles.length) + 0 -
      Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
          (receiverHeight code.tiles.length) +
        u with hw
  have heq : (context.selectFrame hcode hseed).place u =
      Position.translate (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w)
        (context.centre hcode hseed) := by
    rw [selectFrame_place, hw]
    simp only [Position.translate, map_add, map_sub]
    abel
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have e0 : w 0 = -(32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ)) - 81 +
      u 0 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e1 : w 1 = -(17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ)) - 39 +
      u 1 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
    omega
  have e2 : w 2 = 14 + u 2 := by
    rw [hw, receiverC_eq, receiverM_eq, receiverHeight_eq]
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell]
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hC2 := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  unfold Tile.Construction.Chain.RetentionHome.Lz at hsc
  have hhz : Tile.Construction.Chain.RetentionHome.hz code.tiles.length =
      (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ) := rfl
  have hrb := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) w
    (17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 150)
    ⟨by rw [e0]; push_cast [← hC2] at hsc; omega, by rw [e0]; omega⟩
    ⟨by rw [e1]; omega, by rw [e1]; omega⟩
  rw [heq, context_centre]
  apply blockIndex_translate_centre_wide
  · exact hrb.1
  · exact hrb.2.1
  · have hz2 : (Tile.Construction.Return.CdCoherence.rotHom (2 + context.side) w) 2 = w 2 := hrb.2.2
    rw [hz2, e2]
    omega

/-- The typed Q6 run writes one bit per read bit. -/
theorem q6Run_fst_length : ∀ (s : Tile.Construction.Prefix.State.State) (w : List Bool),
    (q6Run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by
    show ((Tile.Construction.Prefix.Transition.step s b).1 ::
      (q6Run (Tile.Construction.Prefix.Transition.step s b).2 w).1).length = _
    rw [List.length_cons, q6Run_fst_length]
    rfl

/-- The receiver's normalized SELECT word has the full delivered length `C + 2`. -/
theorem selectWord_length (context : ReceiverContext code) :
    context.selectWord.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 := by
  show (q6Run .head context.original.bits).1.length = _
  rw [q6Run_fst_length, context.word_eq, ← receiverC_eq]
  exact context.fields.full_length

/-- Every slot of an even CBP row lies in `[-1,31]×[-1,20]×[0,7]`. -/
theorem even_slot_box (side : Fin 4) (odd : Bool) (hodd : odd = false) (b bp : Bool)
    {x : Tile.Construction.Select.Select.Slot}
    (hx : x ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp) :
    -1 ≤ x.1 0 ∧ x.1 0 ≤ 31 ∧ -1 ≤ x.1 1 ∧ x.1 1 ≤ 20 ∧ 0 ≤ x.1 2 ∧ x.1 2 ≤ 7 := by
  subst hodd
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false ∈
      Tile.Construction.Chain.LiftOutBox.bfData := by
    show Tile.Construction.Family.Select.evenData side ∈ _
    fin_cases side <;> simp [Tile.Construction.Family.Select.evenData,
        Tile.Construction.Chain.LiftOutBox.bfData]
  have hB := List.all_eq_true.mp Tile.Construction.Chain.LiftOutBox.bfData_slots _ hD
  simp only [Bool.and_eq_true] at hB
  exact Tile.Construction.Chain.LiftOutBox.slotsBox_mem hB.1 b bp hx

/-- **Every anchored SELECT station lies in its receiver's cube.** -/
theorem selectCube : Tile.Construction.Labels.EnvelopeInduction.SelectCube code hcode hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := even_slot_box role.side role.odd hodd role.trace.row.b role.trace.row.bp
    (x := role.station.sourceSlot) (List.getElem_mem _)
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := hx
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  unfold SelectStationRole.position
  rw [hframe, hloc, hl]
  apply select_point_cube
  · simp only [Pi.add_apply, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
  · simp only [Pi.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; omega

/-- **Every anchored SELECT extra / keyed-return role lies in its receiver's cube.** -/
theorem selectReturnCube : Tile.Construction.Labels.EnvelopeInduction.SelectReturnCube code hcode
    hseed := by
  rintro role ⟨context, hw, -, hodd, hframe⟩
  have hs : role.word.sender = context.receiver := by rw [hw]; rfl
  rw [hs]
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact selectWord_length context
  unfold SelectReturnRole.position
  rw [hframe]
  have hm : role.localMove ∈ role.moves := List.get_mem _ _
  unfold SelectReturnRole.moves at hm
  cases hext : role.extra
  · rw [hext, if_neg Bool.false_ne_true] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves at hm
    obtain ⟨mv, hmv, hmeq⟩ := List.mem_map.mp hm
    have hfst : role.localMove.1 = mv.1 := by rw [← hmeq]
    have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
        (role.word.bits.length - 1)).map Prod.fst := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
      exact List.mem_map_of_mem (List.mem_append_left _ hmv)
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
    obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
    have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM (role.word.bits.length - 1) ++
        [Tile.Construction.Passes.Out.BtermLiftJ.headCell (role.word.bits.length - 1)] :=
            List.mem_append_left _ hc
    obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
    obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
    have hm1 : ((role.word.bits.length - 1 : ℕ) : ℤ) =
        Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
      rw [hbits]; push_cast; ring
    rw [hm1] at cx1
    rw [hfst, ← hpc]
    obtain ⟨a, b, z⟩ := c
    apply select_point_cube
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_zero]
        at cx0 cx1 ⊢; omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_one,
        Matrix.cons_val_zero] at cy0 cy1 ⊢
      omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_two,
        Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] at cz0 cz1 ⊢
      omega
  · rw [hext, if_pos rfl] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves at hm
    rw [List.mem_singleton] at hm
    have hcol : role.exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 :=
      lt_of_lt_of_eq role.exit.column.isLt hbits
    have hpos : role.localMove.1 = ![32 * (role.exit.column.val : ℤ), 0, 0] +
        Tile.Checker.TreeStock.pos 31 2 0 := by
      rw [hm]
      show Position.translate _ _ = _
      rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.exit.column.isLt]
      rfl
    rw [hpos]
    apply select_point_cube
    · simp [Tile.Checker.TreeStock.pos]; omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega

/-- **`RegistrationEnvelope` from the dispatch/outgoing invariant pair alone**: the
receiver and SELECT cube leaves are proved (`receiverCube`, `selectCube`,
`selectReturnCube`). -/
theorem registrationEnvelope_of_dispatch
    (env : Tile.Construction.Labels.EnvelopeInduction.DispatchOutgoingEnvelope code hcode hseed)
    (canon : Tile.Construction.Labels.EnvelopeInduction.RegisteredCanon code hcode hseed env.C) :
    Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope code hcode hseed :=
  Tile.Construction.Labels.EnvelopeInduction.registrationEnvelope_of
      Tile.Construction.Intake.ReceiverCube.receiverCube selectCube
    selectReturnCube env canon

end Tile.Construction.Select.Cube

#print axioms Tile.Construction.Select.Cube.blockIndex_translate_centre_wide
#print axioms Tile.Construction.Select.Cube.selectFrame_place
#print axioms Tile.Construction.Select.Cube.select_point_cube
#print axioms Tile.Construction.Select.Cube.selectWord_length
#print axioms Tile.Construction.Select.Cube.even_slot_box
#print axioms Tile.Construction.Select.Cube.selectCube
#print axioms Tile.Construction.Select.Cube.selectReturnCube
#print axioms Tile.Construction.Select.Cube.registrationEnvelope_of_dispatch
