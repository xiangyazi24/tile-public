/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseEntry
import Tile.Construction.Select.Cube
import Tile.Construction.Intake.OwnIntakeRet

/-! # Anchored even SELECT stations are deep and miss losing intakes

SELECT's frame is its receiver's incoming lane translated by `(0,17,0)`.
The even station slot box therefore puts every station in that incoming side's
strict centred band, and at lane height at least 16. Different incoming sides
have disjoint bands; the existing lane depth bound supplies `Deep`.
-/
set_option autoImplicit false
namespace Tile.Construction.Select.Clearance
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseEntry Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.Bands Tile.Construction.Seed.Interior
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- SELECT's local origin is lane point `(0,17,0)`. -/
theorem selectFrame_lane (context : ReceiverContext code) (u : Position 3) :
    (context.selectFrame hcode hseed).place u =
      context.place (Position.translate ![0,17,0] u) := by
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val)
      u =
      Tile.Construction.Return.RetNativeJ.rotP 2 context.side u :=
    (Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie u).symm
  have heq : (context.selectFrame hcode hseed).place u =
      context.cdPlace hcode hseed u := by
    unfold ReceiverContext.selectFrame Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
      ReceiverContext.cdPlace
    simp only
    rw [hrot]
    unfold ReceiverContext.retFrame Tile.Construction.Return.RetNativeJ.retFrame
    simp only [Position.translate, add_zero, Tile.Construction.Return.RetNativeJ.rotP_add]
    abel
  rw [heq]
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
        code.tiles.length)
  show context.place _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    omega

/-- The local coordinates of an anchored even station, before the lane translation. -/
theorem station_local_bounds (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) :
    -1 ≤ role.localPosition 0 ∧
    role.localPosition 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        63 ∧
    -1 ≤ role.localPosition 1 ∧ role.localPosition 1 ≤ 20 ∧
    0 ≤ role.localPosition 2 ∧ role.localPosition 2 ≤ 7 := by
  obtain ⟨hw, -, hodd, -⟩ := hr
  have hbits : role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [hw]; exact Tile.Construction.Select.Cube.selectWord_length context
  have hcol : role.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq role.column.isLt hbits
  have hloc : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + role.station.localPosition := by
    unfold SelectStationRole.localPosition
    rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ role.column.isLt]
    rfl
  have hx := Tile.Construction.Select.Cube.even_slot_box role.side role.odd hodd
    role.trace.row.b role.trace.row.bp (x := role.station.sourceSlot) (List.getElem_mem _)
  have hl : role.station.localPosition = role.station.sourceSlot.1 := rfl
  rw [hloc, hl]
  simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  omega

/-- Every anchored station is its own incoming lane point, at height 16--37. -/
theorem station_lane (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) :
    role.position = context.place (Position.translate ![0,17,0] role.localPosition) := by
  unfold SelectStationRole.position
  rw [hr.2.2.2, selectFrame_lane]

/-- Every anchored even SELECT station lies in its own side's strict intake band. -/
theorem station_band (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧ role.position =
      Tile.Construction.Chain.RetentionCommit.at_ code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (rotSide (opp context.side) u) := by
  rw [station_lane context role hr]
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := station_local_bounds context role hr
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, hsc, -, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_band
  · simp only [Position.translate_apply, Matrix.cons_val_zero]
    unfold Lz
    push_cast [← hC]
    omega
  · simp only [Position.translate_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    omega

/-- Every anchored even SELECT station is strictly deeper than 122. -/
theorem station_deep (context : ReceiverContext code) (role : SelectStationRole)
    (hr : ScriptRole hcode hseed context role) : Deep code.tiles.length role.position := by
  rw [station_lane context role hr]
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := station_local_bounds context role hr
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz code.tiles.length
  have hh : (0 : ℤ) ≤ hz code.tiles.length := Tile.Construction.Model.ServiceInstallLayout.hz_nonneg
      _
  refine Tile.Construction.Progress.PreEntryDeep.lane_deep_place
    (C := Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
        (K := Tile.Construction.Model.Scale.heightR5 code.tiles.length)
    context ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ <;>
    simp only [Position.translate_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    (try unfold hz at hh) <;> omega

/-- The station band misses every nonclaim intake role of another incoming side. -/
theorem station_ne_losing_intake (context other : ReceiverContext code)
    (role : SelectStationRole) (hr : ScriptRole hcode hseed context role)
    (r' : ReceiverRole hcode hseed other) (hrec : other.receiver = context.receiver)
    (hside : other.side ≠ context.side) (hi : IsIntake r') (hnc : ¬IsClaim r') :
    role.position ≠ r'.move.1 := by
  obtain ⟨u, hu, hp⟩ := station_band context role hr
  obtain ⟨v, hv, hp'⟩ := intake_band other r' hi hnc
  rw [hrec] at hp'
  rw [hp, hp']
  intro he
  have hopp : opp context.side ≠ opp other.side := by
    intro h
    have := congrArg opp h
    rw [Tile.Construction.Model.ServiceInstallLayout.opp_opp,
        Tile.Construction.Model.ServiceInstallLayout.opp_opp] at this
    exact hside this.symm
  exact band_apart _ _ hopp u v hu hv (at_inj _ _ he)

/-- Any list of native even SELECT roles has losing-intake clearance. -/
theorem losingIntakeSelectClear
    (S : ReceiverContext code → List SelectStationRole)
    (hS : ∀ c r, r ∈ S c → ScriptRole hcode hseed c r) :
    LosingIntakeSelectClear code hcode hseed S := by
  intro st placements run raw ancestry materials child c hclaim hsel hund
    o' c' r' hreg hrec hside hi hnc r hr
  exact station_ne_losing_intake c c' r (hS c r hr) r' hrec hside hi hnc

end
end Tile.Construction.Select.Clearance

#print axioms Tile.Construction.Select.Clearance.selectFrame_lane
#print axioms Tile.Construction.Select.Clearance.station_band
#print axioms Tile.Construction.Select.Clearance.station_deep
#print axioms Tile.Construction.Select.Clearance.station_ne_losing_intake
#print axioms Tile.Construction.Select.Clearance.losingIntakeSelectClear
