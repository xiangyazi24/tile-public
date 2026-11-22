/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseClaimNoEntry
import Tile.Construction.Intake.ReceiverCube

/-! # M4 §2.3: the RET walk, the C'/D' route and the SELECT entry LU are deep

`docs/r5-m4-proof.md` §2.3 (the pre-entry list lies in the nonseed interior).
Every RET/CD site and the LU site of a receiver context is a deep lane point
(`InLaneBox` with chain height `≥ 9`), hence strictly deeper than 122 from every
face of the receiver's block (`Tile.Construction.Chain.RegionOwned.deep_depth`).

* `lane_deep_place`: a deep lane point of the context's own incoming lane is `Deep`;
* `ret_deep`, `cd_deep`: the RET walk and the CD route (heights from
  `Tile.Construction.Probe.RegionBounds.retTemplate_bounds` and
  `Tile.Construction.Native.ClaimFactsS4.cellsK_box`);
* `lu_localPosition`, `lu_position`: the LU station is slot `(-1,1,1)` of the
  even select shape at column origin `0`, so its site is `cdPlace (-1,1,1)`,
  the lane point `(-1,18,1)`;
* `preEntryDeep`: the `PreEntryDeep` residual of `Tile.Construction.Progress.CaseClaimNoEntry`. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.PreEntryDeep
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Seed.Interior
open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A deep lane point (`InLaneBox`, height `≥ 9`) of the context's own incoming
lane is `Deep`. -/
theorem lane_deep_place (context : ReceiverContext code) {C K : ℕ} {q : Position 3}
    (hb : Tile.Construction.Chain.RegionOwned.InLaneBox code.tiles.length C K q) (hy : 9 ≤ q 1) :
    Deep code.tiles.length (context.place q) := by
  intro f
  unfold ReceiverContext.place
  rw [Tile.Construction.Chain.RegionOwned.deep_home hb]
  unfold Tile.Construction.Intake.Lane.laneCell
  rw [Tile.Construction.Model.ServiceModel.centred_at]
  have := Tile.Construction.Chain.RegionOwned.deep_depth hb hy
      (Tile.Construction.Model.ServiceInstallLayout.incoming context.receiver
    context.side).2 f
  omega

section Ret
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.RetNativeJ
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- Every native RET walk cell in the RET lane frame has chain height `≥ 9`. -/
theorem ret_walk_high (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) 1 := by
  have hc : en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
      (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds hc
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c1]
  omega

/-- Every C′/D′ cell in the RET lane frame has chain height `≥ 9`. -/
theorem cd_point_high (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    9 ≤ (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) 1 := by
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box
      (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n) c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C n -
      Tile.Construction.Model.PayloadScale.r5M n : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M n =
      Tile.Construction.Model.PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (Tile.Construction.Model.PayloadScale.r5M n : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C n := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
    Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢
  omega

/-- Every RET site is deep. -/
theorem ret_deep (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.ret index)).1 := by
  show Deep _ ((context.retMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m =
      (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, Tile.Construction.Passes.Choice.mapMoveR, decodeEntry]
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq] at hen ⊢
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (ret_walk_inBox _ en hen) (ret_walk_high _ en hen)

/-- Every CD site is deep. -/
theorem cd_deep (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 := by
  show Deep _ ((context.cdMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m =
      (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := Tile.Construction.Return.CdNativeJ.cdFull_cell he
  rw [hpos]
  simp only [ReceiverContext.cdWidth, ReceiverContext.C, ReceiverContext.M, receiverC_eq,
    receiverM_eq] at hc ⊢
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact lane_deep_place context (cd_point_inBox _ c hc) (cd_point_high _ c hc)

/-- RET and CD sites are deep. -/
theorem retCd_deep (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hr : IsRetCd r) : Deep code.tiles.length r.move.1 := by
  cases r with
  | ret index => exact ret_deep context index
  | cd index => exact cd_deep context index
  | _ => exact hr.elim

/-! ## The SELECT entry LU -/

/-- Slot 0 of every even select shape is the launch site `(-1,1,1)`. -/
theorem even_slot_zero (d : Fin 4) (b bp : Bool)
    (h : 0 < ((Tile.Construction.Family.Select.evenData d).slots b bp).length) :
    (((Tile.Construction.Family.Select.evenData d).slots b bp)[0]'h).1 =
        Tile.Checker.TreeStock.pos (-1) 1 1 := by
  fin_cases d <;> cases b <;> cases bp <;> rfl

/-- The LU station (even, column 0, slot 0) sits at local `(-1,1,1)`. -/
theorem lu_localPosition (lu : SelectStationRole) (hodd : lu.odd = false)
    (hcol : lu.column.val = 0) (hslot : lu.slot.val = 0) :
    lu.localPosition = Tile.Checker.TreeStock.pos (-1) 1 1 := by
  obtain ⟨word, side, odd, column, trace, ⟨sv, hsv⟩, frame, frame_eq⟩ := lu
  simp only at hodd hcol hslot
  subst hodd hslot
  unfold SelectStationRole.localPosition SelectStationRole.station
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  simp only [hcol, Nat.sub_zero]
  have hcbp : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := by
    simp [Tile.Construction.Passes.Out.OutgoingSource.cbpData]
  have key : ∀ (D : Tile.Construction.Select.Select.Data), D =
      Tile.Construction.Family.Select.evenData side →
      ∀ (h : 0 < (D.slots trace.row.b trace.row.bp).length),
        ((D.slots trace.row.b trace.row.bp)[0]'h).1 = Tile.Checker.TreeStock.pos (-1) 1 1 := by
    rintro D rfl h
    exact even_slot_zero side _ _ h
  rw [key _ hcbp hsv]
  simp [Position.translate]

/-- The frame turn `2 + s` agrees with the RET frame rotation on `(-1,1,1)`. -/
theorem turn_rotP (s : Fin 4) :
    QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + s).val)
        (Tile.Checker.TreeStock.pos (-1) 1 1) =
      rotP 2 s (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  fin_cases s <;> funext i <;> fin_cases i <;> rfl

/-- The LU site is the C′/D′ frame point `(-1,1,1)`. -/
theorem lu_position (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    lu.position = context.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  obtain ⟨-, -, hodd, hframe, hcol, hslot⟩ := h
  unfold SelectStationRole.position
  rw [hframe, lu_localPosition lu hodd hcol hslot]
  unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
    ReceiverContext.cdPlace
  simp only
  rw [turn_rotP]
  unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
  simp only [Position.translate, add_zero, rotP_add]
  abel

/-- The LU site is deep: it is the lane point `(-1,18,1)`. -/
theorem lu_deep (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) : Deep code.tiles.length lu.position := by
  rw [lu_position context lu h]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz code.tiles.length
  have hh : (0 : ℤ) ≤ hz code.tiles.length := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg
      code.tiles.length
  have hC0 : (0 : ℤ) ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by positivity
  refine lane_deep_place (C := Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
    (K := Tile.Construction.Model.Scale.heightR5 code.tiles.length) context
        ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    (try unfold hz at hh) <;> omega

end Ret

/-- **`PreEntryDeep`**: every RET/CD site and the LU site of the claimed
context are deep. -/
theorem preEntryDeep : PreEntryDeep code hcode hseed := by
  intro st placements run raw ancestry _ child c _ _ _
  exact ⟨fun r hr => retCd_deep c r hr, fun lu hlu => lu_deep c lu hlu⟩

end
end Tile.Construction.Progress.PreEntryDeep

#print axioms Tile.Construction.Progress.PreEntryDeep.lane_deep_place
#print axioms Tile.Construction.Progress.PreEntryDeep.retCd_deep
#print axioms Tile.Construction.Progress.PreEntryDeep.lu_position
#print axioms Tile.Construction.Progress.PreEntryDeep.lu_deep
#print axioms Tile.Construction.Progress.PreEntryDeep.preEntryDeep
