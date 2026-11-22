/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.OwnIntakeRet

/-! # M4 §2.3: losing intakes miss the winner's RET, CD and LU sites

`docs/r5-m4-proof.md` §2.3 line 137 ("Losing intakes miss the winner's native
selected cone"), `M4-CLAIMED-PREENTRY.md` §3.

In the receiver's centred frame, the RET walk, the C′/D′ route and the LU site of
the claimed context `c` are turned points `rotSide (opp c.side) v` of the closed
cone `x ≤ 0, y ≤ 0, (y = 0 → x = 0)` (`ret_cone`, `cd_cone`, `lu_cone`; RET by
`Tile.Construction.Intake.SelectedGeometry.ret_cells_cone`: its only point at the top height
`17h+39` is the corner `32(M+1)+49`, the centre column). A non-claim intake
role of another side `c'` is a turned point of the half-open band `x ≤ 0, y < 0`
of `opp c'.side` (`Tile.Construction.Intake.Bands.intake_band`). A band point and a cone
point turned by different sides differ (`cone_apart`). Hence
`losingIntakeClear : LosingIntakeClear`. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.LosingIntake
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.OwnIntakeRet
open Tile.Construction.Intake.Bands (Band place_eq_at at_inj intake_band)
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)
open Tile.Construction.Chain.RetentionCommit (at_)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The closed selected cone `x ≤ 0, y ≤ 0, (y = 0 → x = 0)`. -/
def Cone (v : Tile.Construction.Model.Scale.Pt) : Prop := v.1 ≤ 0 ∧ v.2.1 ≤ 0 ∧
    (v.2.1 = 0 → v.1 = 0)

/-- A band point and a cone point turned by different sides differ. -/
theorem cone_apart (k d : Fin 4) (hkd : k ≠ d) (u v : Tile.Construction.Model.Scale.Pt)
    (hu : Band u) (hv : Cone v) :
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
    ∃ v : Tile.Construction.Model.Scale.Pt, Cone v ∧
      context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
          context.receiver)
        (rotSide (opp context.side) v) := by
  refine ⟨_, ⟨?_, ?_, ?_⟩, place_eq_at context q⟩ <;> simp only [gX, gY]
  · omega
  · omega
  · intro h; have := htop (by omega); omega

section Ret
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced

theorem ret_cone (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    ∃ v : Tile.Construction.Model.Scale.Pt, Cone v ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) v) := by
  obtain ⟨en, hen, he⟩ := ret_site context index
  rw [he]
  have hb := Tile.Construction.Intake.SelectedGeometry.ret_cells_cone _ _ en.cell (ret_cell_mem hen)
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hM : (Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  push_cast at hb
  apply lane_cone <;>
    simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c0, c1] <;>
    (try intro hTop) <;> (try unfold Lz at *) <;> (try unfold hz
                                                        at *) <;> push_cast [← hC] at * <;> omega

end Ret

theorem cd_cone (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    ∃ v : Tile.Construction.Model.Scale.Pt, Cone v ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) v) := by
  obtain ⟨c, hc, he⟩ := cd_site context index
  rw [he]
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box _ c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hh := Tile.Construction.Native.ApexGeometryReduction.native_height_lower code.tiles.length
  have hM0 : (0 : ℤ) ≤ Tile.Construction.Model.PayloadScale.r5M code.tiles.length := by positivity
  obtain ⟨x, y, z⟩ := c
  simp only at hb
  apply lane_cone <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Checker.TreeStock.pos] <;>
    (try intro hTop) <;> (try unfold Lz at *) <;> (try unfold hz
                                                        at *) <;> push_cast [← hC] at * <;> omega

theorem lu_cone (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    ∃ v : Tile.Construction.Model.Scale.Pt, Cone v ∧
      lu.position = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
          context.receiver)
        (rotSide (opp context.side) v) := by
  rw [lu_lane context lu h]
  have hh := Tile.Construction.Native.ApexGeometryReduction.native_height_lower code.tiles.length
  have hL : (0 : ℤ) ≤ Lz code.tiles.length := Tile.Construction.Model.ServiceInstallLayout.Lz_nonneg
      _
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
    rw [Tile.Construction.Model.ServiceInstallLayout.opp_opp,
        Tile.Construction.Model.ServiceInstallLayout.opp_opp] at this
    exact hside this
  refine ⟨fun r hr => ?_, fun lu hlu => ?_⟩
  · have hv : ∃ v : Tile.Construction.Model.Scale.Pt, Cone v ∧
        r.move.1 = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
            c.receiver)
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
end Tile.Construction.Progress.LosingIntake

#print axioms Tile.Construction.Progress.LosingIntake.cone_apart
#print axioms Tile.Construction.Progress.LosingIntake.ret_cone
#print axioms Tile.Construction.Progress.LosingIntake.cd_cone
#print axioms Tile.Construction.Progress.LosingIntake.lu_cone
#print axioms Tile.Construction.Progress.LosingIntake.losingIntakeClear
