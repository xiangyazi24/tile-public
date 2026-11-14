/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCaseClaimNoEntry
import Tile.Section4.Round3.R5StarReceiverCube

/-! # M4 §2.3: the RET walk, the C'/D' route and the SELECT entry LU are deep

`docs/r5-m4-proof.md` §2.3 (the pre-entry list lies in the nonseed interior).
Every RET/CD site and the LU site of a receiver context is a deep lane point
(`InLaneBox` with chain height `≥ 9`), hence strictly deeper than 122 from every
face of the receiver's block (`P7RegionOwned.deep_depth`).

* `lane_deep_place`: a deep lane point of the context's own incoming lane is `Deep`;
* `ret_deep`, `cd_deep`: the RET walk and the CD route (heights from
  `P7RegionBounds.retTemplate_bounds` and `R5ClaimFactsS4.cellsK_box`);
* `lu_localPosition`, `lu_position`: the LU station is slot `(-1,1,1)` of the
  even select shape at column origin `0`, so its site is `cdPlace (-1,1,1)`,
  the lane point `(-1,18,1)`;
* `preEntryDeep`: the `PreEntryDeep` residual of `R5StarCaseClaimNoEntry`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarPreEntryDeep
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarSeedInterior R5StarCaseClaimNoEntry R5StarReceiverCube
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A deep lane point (`InLaneBox`, height `≥ 9`) of the context's own incoming
lane is `Deep`. -/
theorem lane_deep_place (context : ReceiverContext code) {C K : ℕ} {q : Position 3}
    (hb : P7RegionOwned.InLaneBox code.tiles.length C K q) (hy : 9 ≤ q 1) :
    Deep code.tiles.length (context.place q) := by
  intro f
  unfold ReceiverContext.place
  rw [P7RegionOwned.deep_home hb]
  unfold R5LaneR5.laneCell
  rw [R5ServiceModel.centred_at]
  have := P7RegionOwned.deep_depth hb hy (R5ServiceInstallLayout.incoming context.receiver
    context.side).2 f
  omega

section Ret
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5RetNativeJ
open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.Q6serRetFrame (retBase)

/-- Every native RET walk cell in the RET lane frame has chain height `≥ 9`. -/
theorem ret_walk_high (n : ℕ) (en : PassDriverReturnGenerated.Entry)
    (hen : en ∈ walk (R5PayloadScale.r5M n + 1) (ScaleR5.heightR5 n)) :
    9 ≤ (Position.translate (retBase (R5PayloadScale.r5C n) (R5PayloadScale.r5M n))
        (PassDriverReturnGenerated.cellPos en.cell)) 1 := by
  have hc : en.cell ∈ cellsWA (R5PayloadScale.r5M n + 1) (ScaleR5.heightR5 n) ++
      cellsWB (ScaleR5.heightR5 n) := by
    rw [← walk_cells]
    exact List.mem_map_of_mem (List.mem_append_left _ hen)
  have hb := P7RegionBounds.retTemplate_bounds hc
  have hM : (R5PayloadScale.r5M n : ℤ) ≤ R5PayloadScale.r5C n := by
    exact_mod_cast R5PayloadScale.r5M_le_r5C n
  have hCL := R5PayloadScale.r5C_le_Lz n
  push_cast at hb
  have c1 := PassDriverReturnGenerated.cellPos_one en.cell
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c1]
  omega

/-- Every C′/D′ cell in the RET lane frame has chain height `≥ 9`. -/
theorem cd_point_high (n : ℕ) (c : R5OutBtermLiftJ.Pt)
    (hc : c ∈ R5CdNativeJ.cellsK (R5PayloadScale.r5C n - R5PayloadScale.r5M n)) :
    9 ≤ (Position.translate (retBase (R5PayloadScale.r5C n) (R5PayloadScale.r5M n))
        (Position.translate (R5CdNativeJ.cdOff (R5PayloadScale.r5C n - R5PayloadScale.r5M n))
          (R5OutBtermLiftJ.P c))) 1 := by
  have hb := R5ClaimFactsS4.cellsK_box (R5PayloadScale.r5C n - R5PayloadScale.r5M n) c hc
  have hk : ((R5PayloadScale.r5C n - R5PayloadScale.r5M n : ℕ) : ℤ) + R5PayloadScale.r5M n =
      R5PayloadScale.r5C n := by
    have := Nat.sub_add_cancel (R5PayloadScale.r5M_le_r5C n)
    exact_mod_cast this
  have hM : (R5PayloadScale.r5M n : ℤ) ≤ R5PayloadScale.r5C n := by
    exact_mod_cast R5PayloadScale.r5M_le_r5C n
  have hCL := R5PayloadScale.r5C_le_Lz n
  have hh : (0 : ℤ) ≤ hz n := R5ServiceInstallLayout.hz_nonneg n
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, R5CdNativeJ.cdOff,
    R5OutBtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢
  omega

/-- Every RET site is deep. -/
theorem ret_deep (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    Deep code.tiles.length
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 := by
  show Deep _ ((context.retMoves hcode hseed).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m = (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, PassDriverChoice.mapMoveR, decodeEntry]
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
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m = (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := R5CdNativeJ.cdFull_cell he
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
    (h : 0 < ((FamilySelect.evenData d).slots b bp).length) :
    (((FamilySelect.evenData d).slots b bp)[0]'h).1 = Tile.Checker.TreeStock.pos (-1) 1 1 := by
  fin_cases d <;> cases b <;> cases bp <;> rfl

/-- The LU station (even, column 0, slot 0) sits at local `(-1,1,1)`. -/
theorem lu_localPosition (lu : SelectStationRole) (hodd : lu.odd = false)
    (hcol : lu.column.val = 0) (hslot : lu.slot.val = 0) :
    lu.localPosition = Tile.Checker.TreeStock.pos (-1) 1 1 := by
  obtain ⟨word, side, odd, column, trace, ⟨sv, hsv⟩, frame, frame_eq⟩ := lu
  simp only at hodd hcol hslot
  subst hodd hslot
  unfold SelectStationRole.localPosition SelectStationRole.station
    R5StarOutgoingSource.CbpStationRole.localPosition R5StarOutgoingSource.CbpStationRole.sourceSlot
    R5StarOutgoingSource.cbpStationOrigin
  simp only [hcol, Nat.sub_zero]
  have hcbp : R5StarOutgoingSource.cbpData side false = FamilySelect.evenData side := by
    simp [R5StarOutgoingSource.cbpData]
  have key : ∀ (D : PassDriverSelect.Data), D = FamilySelect.evenData side →
      ∀ (h : 0 < (D.slots trace.row.b trace.row.bp).length),
        ((D.slots trace.row.b trace.row.bp)[0]'h).1 = Tile.Checker.TreeStock.pos (-1) 1 1 := by
    rintro D rfl h
    exact even_slot_zero side _ _ h
  rw [key _ hcbp hsv]
  simp [Position.translate]

/-- The frame turn `2 + s` agrees with the RET frame rotation on `(-1,1,1)`. -/
theorem turn_rotP (s : Fin 4) :
    QuarterTurn.rotatePosition (QT.rhoPow (2 + s).val) (Tile.Checker.TreeStock.pos (-1) 1 1) =
      rotP 2 s (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  fin_cases s <;> funext i <;> fin_cases i <;> rfl

/-- The LU site is the C′/D′ frame point `(-1,1,1)`. -/
theorem lu_position (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    lu.position = context.cdPlace hcode hseed (Tile.Checker.TreeStock.pos (-1) 1 1) := by
  obtain ⟨-, -, hodd, hframe, hcol, hslot⟩ := h
  unfold SelectStationRole.position
  rw [hframe, lu_localPosition lu hodd hcol hslot]
  unfold ReceiverContext.selectFrame R5StarOutgoingSource.NativeFrame.place
    ReceiverContext.cdPlace
  simp only
  rw [turn_rotP]
  unfold ReceiverContext.retFrame R5RetNativeJ.retFrame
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
  have hk : ((R5PayloadScale.r5C code.tiles.length - R5PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      R5PayloadScale.r5M code.tiles.length = R5PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (R5PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  have hCL := R5PayloadScale.r5C_le_Lz code.tiles.length
  have hh : (0 : ℤ) ≤ hz code.tiles.length := R5ServiceInstallLayout.hz_nonneg code.tiles.length
  have hC0 : (0 : ℤ) ≤ R5PayloadScale.r5C code.tiles.length := by positivity
  refine lane_deep_place (C := R5PayloadScale.r5C code.tiles.length)
    (K := ScaleR5.heightR5 code.tiles.length) context ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ <;>
    simp [Position.translate_apply, retBase, R5CdNativeJ.cdOff, Tile.Checker.TreeStock.pos] <;>
    (try unfold hz at hh) <;> omega

end Ret

/-- **`PreEntryDeep`**: every RET/CD site and the LU site of the claimed
context are deep. -/
theorem preEntryDeep : PreEntryDeep code hcode hseed := by
  intro st placements run raw ancestry _ child c _ _ _
  exact ⟨fun r hr => retCd_deep c r hr, fun lu hlu => lu_deep c lu hlu⟩

end
end Tile.Section4.Round3.R5StarPreEntryDeep

#print axioms Tile.Section4.Round3.R5StarPreEntryDeep.lane_deep_place
#print axioms Tile.Section4.Round3.R5StarPreEntryDeep.retCd_deep
#print axioms Tile.Section4.Round3.R5StarPreEntryDeep.lu_position
#print axioms Tile.Section4.Round3.R5StarPreEntryDeep.lu_deep
#print axioms Tile.Section4.Round3.R5StarPreEntryDeep.preEntryDeep
