/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOwnIntakeRet

/-! # M4 §2.3: losing intakes miss the winner's RET, CD and LU sites

`docs/r5-m4-proof.md` §2.3 line 137 ("Losing intakes miss the winner's native
selected cone"), `M4-CLAIMED-PREENTRY.md` §3.

In the receiver's centred frame, the RET walk, the C′/D′ route and the LU site of
the claimed context `c` are turned points `rotSide (opp c.side) v` of the closed
cone `x ≤ 0, y ≤ 0, (y = 0 → x = 0)` (`ret_cone`, `cd_cone`, `lu_cone`; RET by
`IntakeSelectedGeometry.ret_cells_cone`: its only point at the top height
`17h+39` is the corner `32(M+1)+49`, the centre column). A non-claim intake
role of another side `c'` is a turned point of the half-open band `x ≤ 0, y < 0`
of `opp c'.side` (`R5StarIntakeBands.intake_band`). A band point and a cone
point turned by different sides differ (`cone_apart`). Hence
`losingIntakeClear : LosingIntakeClear`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarLosingIntake
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarCaseClaimNoEntry R5StarReceiverCube R5StarOwnIntakeRet
open R5StarIntakeBands (Band place_eq_at at_inj intake_band)
open Tile.Section4.Round3.R5ServiceInstallLayout (opp rotSide gX gY)
open Tile.Section4.Round3.RetentionR5Commit (at_)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.Q6serRetFrame (retBase)
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The closed selected cone `x ≤ 0, y ≤ 0, (y = 0 → x = 0)`. -/
def Cone (v : ScaleR5.Pt) : Prop := v.1 ≤ 0 ∧ v.2.1 ≤ 0 ∧ (v.2.1 = 0 → v.1 = 0)

/-- A band point and a cone point turned by different sides differ. -/
theorem cone_apart (k d : Fin 4) (hkd : k ≠ d) (u v : ScaleR5.Pt) (hu : Band u) (hv : Cone v) :
    rotSide k u ≠ rotSide d v := by
  obtain ⟨ux, uy, uz⟩ := u
  obtain ⟨vx, vy, vz⟩ := v
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2, hv3⟩ := hv
  simp only at hu1 hu2 hv1 hv2 hv3
  fin_cases k <;> fin_cases d <;> simp [rotSide] at hkd ⊢ <;> omega

/-- A lane point below the centre row (or at the centre column on it) is a turned
cone point. -/
theorem lane_cone (context : ReceiverContext code) (q : Position 3)
    (hx : q 0 ≤ 32 * Lz code.tiles.length + 17)
    (hy : q 1 ≤ 17 * hz code.tiles.length + 56)
    (htop : q 1 = 17 * hz code.tiles.length + 56 → q 0 = 32 * Lz code.tiles.length + 17) :
    ∃ v : ScaleR5.Pt, Cone v ∧
      context.place q = at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
        (rotSide (opp context.side) v) := by
  refine ⟨_, ⟨?_, ?_, ?_⟩, place_eq_at context q⟩ <;> simp only [gX, gY]
  · omega
  · omega
  · intro h; have := htop (by omega); omega

section Ret
open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn

theorem ret_cone (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    ∃ v : ScaleR5.Pt, Cone v ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
        at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) v) := by
  obtain ⟨en, hen, he⟩ := ret_site context index
  rw [he]
  have hb := IntakeSelectedGeometry.ret_cells_cone _ _ en.cell (ret_cell_mem hen)
  have c0 := PassDriverReturnGenerated.cellPos_zero en.cell
  have c1 := PassDriverReturnGenerated.cellPos_one en.cell
  have hC := R5PayloadScale.r5C_add_two code.tiles.length
  have hM : (R5PayloadScale.r5M code.tiles.length : ℤ) ≤ R5PayloadScale.r5C code.tiles.length := by
    exact_mod_cast R5PayloadScale.r5M_le_r5C code.tiles.length
  push_cast at hb
  apply lane_cone <;>
    simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c0, c1] <;>
    (try intro hTop) <;> (try unfold Lz at *) <;> (try unfold hz at *) <;> push_cast [← hC] at * <;> omega

end Ret

theorem cd_cone (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    ∃ v : ScaleR5.Pt, Cone v ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
        at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) v) := by
  obtain ⟨c, hc, he⟩ := cd_site context index
  rw [he]
  have hb := R5ClaimFactsS4.cellsK_box _ c hc
  have hk : ((R5PayloadScale.r5C code.tiles.length - R5PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      R5PayloadScale.r5M code.tiles.length = R5PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (R5PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  have hC := R5PayloadScale.r5C_add_two code.tiles.length
  have hh := R5NativeApexGeometryReduction.native_height_lower code.tiles.length
  have hM0 : (0 : ℤ) ≤ R5PayloadScale.r5M code.tiles.length := by positivity
  obtain ⟨x, y, z⟩ := c
  simp only at hb
  apply lane_cone <;>
    simp [Position.translate_apply, retBase, R5CdNativeJ.cdOff, R5OutBtermLiftJ.P,
      Tile.Checker.TreeStock.pos] <;>
    (try intro hTop) <;> (try unfold Lz at *) <;> (try unfold hz at *) <;> push_cast [← hC] at * <;> omega

theorem lu_cone (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    ∃ v : ScaleR5.Pt, Cone v ∧
      lu.position = at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
        (rotSide (opp context.side) v) := by
  rw [lu_lane context lu h]
  have hh := R5NativeApexGeometryReduction.native_height_lower code.tiles.length
  have hL : (0 : ℤ) ≤ Lz code.tiles.length := R5ServiceInstallLayout.Lz_nonneg _
  apply lane_cone <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> (try intro hTop) <;> (try unfold hz at *) <;> omega

/-- **`LosingIntakeClear`**: a non-claim intake role of another side of the same
receiver misses every RET/CD site and the LU site of the claimed context. -/
theorem losingIntakeClear : LosingIntakeClear code hcode hseed := by
  intro st placements run raw ancestry _ child c _ _ _ o' c' r' _ hrec hside hi' hnc'
  obtain ⟨u', hu', hp'⟩ := intake_band c' r' hi' hnc'
  rw [hrec] at hp'
  have hopp : opp c'.side ≠ opp c.side := by
    intro h
    have := congrArg opp h
    rw [R5ServiceInstallLayout.opp_opp, R5ServiceInstallLayout.opp_opp] at this
    exact hside this
  refine ⟨fun r hr => ?_, fun lu hlu => ?_⟩
  · have hv : ∃ v : ScaleR5.Pt, Cone v ∧
        r.move.1 = at_ code.tiles.length (Paper.GridLayout.slice.embed c.receiver)
          (rotSide (opp c.side) v) := by
      cases r with
      | ret index => exact ret_cone c index
      | cd index => exact cd_cone c index
      | _ => exact hr.elim
    obtain ⟨v, hv, hpv⟩ := hv
    rw [hpv, hp']
    intro h
    exact cone_apart _ _ hopp u' v hu' hv (at_inj _ _ h).symm
  · obtain ⟨v, hv, hpv⟩ := lu_cone c lu hlu
    rw [hpv, hp']
    intro h
    exact cone_apart _ _ hopp u' v hu' hv (at_inj _ _ h).symm

end
end Tile.Section4.Round3.R5StarLosingIntake

#print axioms Tile.Section4.Round3.R5StarLosingIntake.cone_apart
#print axioms Tile.Section4.Round3.R5StarLosingIntake.ret_cone
#print axioms Tile.Section4.Round3.R5StarLosingIntake.cd_cone
#print axioms Tile.Section4.Round3.R5StarLosingIntake.lu_cone
#print axioms Tile.Section4.Round3.R5StarLosingIntake.losingIntakeClear
