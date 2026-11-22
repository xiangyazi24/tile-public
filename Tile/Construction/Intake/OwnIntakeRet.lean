/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.PreEntryDeep
import Tile.Construction.Intake.Bands
import Tile.Construction.Intake.RetIdle

/-! # M4 §2.3: own intake versus RET, and claim/APEX versus RET, CD and LU

`docs/r5-m4-proof.md` §2.3 line 137 ("Winning RET/intake separation uses the actual
raw input"), an earlier draft `M4-CLAIMED-PREENTRY.md` §3 (winning intake versus RET).

Every site involved is a lane point of the context's own incoming lane
(`ReceiverContext.place`), and `place` is injective (`place_inj`):

* claim `(32L+17, 17h+56, -14)` (`claim_lane`), APEX `(a₀+32L+17, a₁+17h+56, -14)`
  (`apex_lane`), RET `retBase + cellPos` (`ret_site`), CD `retBase + cdOff + P`
  (`cd_site`), LU `(-1,18,1)` (`lu_lane`).

Proved separations:

* claim/APEX versus RET: at `z = -14` a RET cell has `x ≤ 1`
  (`Tile.Construction.Intake.RetIdle.ret_positive_z_or_left`), far left of `32L-1`;
* claim/APEX versus CD: CD has `x ≤ 32K-1 < 32L-1`
  (`Tile.Construction.Native.ClaimFactsS4.cellsK_box`);
* claim/APEX versus LU: `z = -14 ≠ 1`;
* CHAIN versus RET: `Tile.Construction.Intake.ProbeTailRetSeparation.chain_ne_ret`;
* PROBE/reset versus RET: `Tile.Construction.Intake.ProbeTailRetSeparation.complete_ne_ret` on the
  complete chronology (`Tile.Construction.Probe.TailSchedule.completeScheduleS_positions`);
* Q6 versus RET: `Tile.Construction.Intake.PrefixRet.delivered_q6_ne_ret_entry` on the context's
  actual delivered input `context.fields` (`q6_hit`: every Q6 role site is a
  `qSchedule` placement, `Tile.Construction.Prefix.ReaderChainMaterial.qSchedule_hit`).

Together: `own_ret_clear` (every non-RET/CD own role misses every RET site) and
`apexClaim_clear` (claim and APEX miss every CD site and the LU site). -/
set_option autoImplicit false
namespace Tile.Construction.Intake.OwnIntakeRet
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseClaimNoEntry Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.Bands (place_eq_at at_inj claim_at rotP_flat)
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

/-! ## 1. Lane coordinates -/

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

theorem place_coords (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q 0 = q' 0 ∧ q 1 = q' 1 ∧ q 2 = q' 2 := by
  have := place_inj context h
  subst this
  exact ⟨rfl, rfl, rfl⟩

/-- The claim (decoder centre) is the lane point `(32L+17, 17h+56, -14)`. -/
theorem claim_lane (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      context.place ![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] := by
  rw [claim_at, place_eq_at]
  have h : ((gX code.tiles.length +
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 0 + 1,
      gY code.tiles.length +
        (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 1 - 1,
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 2) :
        Tile.Construction.Model.Scale.Pt) = (0, 0, -14) := by
    simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [h, Tile.Construction.Return.RetResidue.rotSide_vertical]

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Ret
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.RetNativeJ
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced

/-- A RET site is the lane point of a native RET walk cell. -/
theorem ret_site (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    ∃ en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ∃ en ∈ _, ((context.retMoves hcode hseed).get index).1 = _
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
  exact ⟨en, hen, rfl⟩

/-- A CD site is the lane point of a C′/D′ cell. -/
theorem cd_site (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    ∃ c ∈ Tile.Construction.Return.CdNativeJ.cellsK (Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
              (Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
                (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  show ∃ c ∈ _, ((context.cdMoves hcode hseed).get index).1 = _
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
  exact ⟨c, hc, rfl⟩

/-- The LU site is the lane point `(-1,18,1)`. -/
theorem lu_lane (context : ReceiverContext code) (lu : SelectStationRole)
    (h : IsEntryRole hcode hseed context lu) :
    lu.position = context.place ![-1, 18, 1] := by
  rw [Tile.Construction.Progress.PreEntryDeep.lu_position context lu h]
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
  show context.place _ = _
  congr 1
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Checker.TreeStock.pos] <;>
    omega

/-! ## 2. Claim and APEX -/

/-- RET walk cells. -/
theorem ret_cell_mem {n : ℕ} {en : Tile.Construction.Return.Generated.Entry}
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
  rw [← walk_cells]
  exact List.mem_map_of_mem (List.mem_append_left _ hen)

/-- A lane point at `z = -14` with `x ≥ 32L-1` is no RET site. -/
theorem far_ne_ret (context : ReceiverContext code) {q : Position 3}
    (hx : 32 * Lz code.tiles.length - 1 ≤ q 0) (hz' : q 2 = -14)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    context.place q ≠ context.place (Position.translate
      (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
      (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  intro h
  obtain ⟨h0, -, h2⟩ := place_coords context h
  have hcls := Tile.Construction.Intake.RetIdle.ret_positive_z_or_left _ _ en.cell
      (ret_cell_mem hen)
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  have hM : (Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℤ) ≤
      Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c0, c2] at h0 h2
  unfold Lz at hx
  push_cast [← hC] at hx
  omega

/-- A lane point with `x ≥ 32L-1` is no CD site. -/
theorem far_ne_cd (context : ReceiverContext code) {q : Position 3}
    (hx : 32 * Lz code.tiles.length - 1 ≤ q 0) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length)) :
    context.place q ≠ context.place (Position.translate
      (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
          (Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
            (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  intro h
  obtain ⟨h0, -, -⟩ := place_coords context h
  have hb := Tile.Construction.Native.ClaimFactsS4.cellsK_box _ c hc
  have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
      Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
          Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
    have := Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    exact_mod_cast this
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨x, y, z⟩ := c
  simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P,
    Tile.Checker.TreeStock.pos] at h0 hb
  unfold Lz at hx
  push_cast [← hC] at hx
  omega

/-- Claim and APEX tiles are lane points at `z = -14`, `x ≥ 32L-1`. -/
theorem apexClaim_far (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hr : (∃ i, r = .apex i) ∨ r = .claim) :
    ∃ q : Position 3, 32 * Lz code.tiles.length - 1 ≤ q 0 ∧ q 2 = -14 ∧
      r.move.1 = context.place q := by
  rcases hr with ⟨i, rfl⟩ | rfl
  · have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds i
    refine ⟨_, ?_, ?_, apex_lane context i⟩
    · simp only [Matrix.cons_val_zero]; omega
    · rfl
  · refine ⟨_, ?_, ?_, claim_lane context⟩
    · simp only [Matrix.cons_val_zero]; omega
    · rfl

/-- **Claim and APEX miss every RET site, every CD site and the LU site.** -/
theorem apexClaim_clear (context : ReceiverContext code) (r' : ReceiverRole hcode hseed context)
    (hr : (∃ i, r' = .apex i) ∨ r' = .claim) :
    (∀ r : ReceiverRole hcode hseed context, IsRetCd r → r.move.1 ≠ r'.move.1) ∧
      ∀ lu : SelectStationRole, IsEntryRole hcode hseed context lu → lu.position ≠ r'.move.1 := by
  obtain ⟨q, hx, hz', hq⟩ := apexClaim_far context r' hr
  rw [hq]
  refine ⟨fun r hrc => ?_, fun lu hlu => ?_⟩
  · cases r with
    | ret index =>
      obtain ⟨en, hen, he⟩ := ret_site context index
      rw [he]
      exact fun h => far_ne_ret context hx hz' en hen h.symm
    | cd index =>
      obtain ⟨c, hc, he⟩ := cd_site context index
      rw [he]
      exact fun h => far_ne_cd context hx c hc h.symm
    | _ => exact hrc.elim
  · rw [lu_lane context lu hlu]
    intro h
    have := (place_coords context h).2.2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    omega

/-! ## 3. Lane intake versus RET -/

theorem height_pos (n : ℕ) : 1 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have := Tile.Construction.Native.ApexGeometryReduction.native_height_lower n
  omega

/-- CHAIN misses every RET site. -/
theorem chain_ne_ret (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.chain index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show (context.chainMoves.get index).1 ≠ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map
        Prod.fst := List.mem_map_of_mem hmv
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  intro h
  have hq := place_inj context h
  apply Tile.Construction.Intake.ProbeTailRetSeparation.chain_ne_ret
      Tile.Construction.Native.ProbeTailLawU.refP5 _ _ _
    (height_pos code.tiles.length) (Move.toPlacement Tile.Construction.Native.ProbeTailLawU.refP5
        mv')
    (List.mem_map_of_mem hmv') en.cell (ret_cell_mem hen)
  rw [Move.toPlacement_position]
  exact heq.trans hq

/-- A complete-chronology placement misses every RET site. -/
theorem completeS_ne_ret (context : ReceiverContext code)
    {pl : (simulator code hcode hseed).Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed)
        context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    context.place pl.position ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  have hp := List.mem_map_of_mem (f := fun pl : (simulator code hcode hseed).Placement =>
      pl.position)
    hmem
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Native.ProbeTailLawU.refP5] at hp
  obtain ⟨pl0, hpl0, hpos⟩ := List.mem_map.mp hp
  intro h
  have hq := place_inj context h
  have hval := Tile.Construction.Intake.TailRuns.val_seedProbe code.tiles.length
  apply Tile.Construction.Intake.ProbeTailRetSeparation.complete_ne_ret
      Tile.Construction.Native.ProbeTailLawU.refP5 _ _ _
    (Tile.Construction.Intake.ProbeTailInTailNative.seedProbe_coupling code.tiles.length)
    (by rw [hval]; exact height_pos code.tiles.length) pl0 hpl0 en
    (by rw [hval]; exact List.mem_append_left _ hen)
  exact hpos.trans hq

theorem probe_ne_ret (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.probe row index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ((context.probeMoves hcode hseed row).get index).1 ≠ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, receiverHeight_eq] at h
    rw [context.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
    show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
        context.probe_eq,
    receiverProbe_eq] at hmem
  exact completeS_ne_ret context hmem en hen

theorem reset_ne_ret (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.reset row index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ((context.resetMoves hcode hseed row).get index).1 ≠ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only [ReceiverContext.C, ReceiverContext.M, receiverC_eq, receiverM_eq, context.probe_eq,
    receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, receiverHeight_eq] at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  exact completeS_ne_ret context hmem en hen

end Ret

section Q6
open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced

/-- Every cell of a typed odd Q6 station piece on a delivered word is written by the
generated Q6SER schedule at that station's column (`qSchedule_hit`). -/
theorem q6_hit (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C : ℕ) {d0 d1 mark : Bool}
    {c : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    ∃ pl ∈ Tile.Construction.Prefix.ReaderChainMaterial.qSchedule S C word,
      pl.position = Tile.Construction.Chain.Chain.cp ((C : ℤ) + 1 -
          ((word.length - (j + 1) : ℕ) : ℤ))
        (Tile.Construction.Probe.RowReset.posCell m.1) := by
  subst hword
  have hst := mem_stations_get Tile.Construction.Prefix.PrefixReader.q6serDriver qInitial _ j hj
  have hpos := Tile.Construction.Passes.Lift.SemanticDeliveredGeometry.delivered_station_positions
    d0 d1 mark c fs body ds hfs _ hst
  dsimp only at hpos
  have hstate : q6StateBefore (Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c
      fs body ds) j =
      sourceState (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take
            j)) := by
    unfold q6StateBefore
    rw [← sourceState_qInitial]
    exact q6Run_sourceState _ _
  rw [hstate] at hm
  unfold q6SourcePiece at hm
  rw [if_pos rfl] at hm
  obtain ⟨qt,hqt,rfl⟩ := List.mem_map.mp hm
  have hmem : qt.1 ∈ (Tile.Construction.Prefix.Station.stationPiece true
      (sourceState (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take
            j)))
      ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
          ⟨j,hj⟩)).map Prod.fst :=
    List.mem_map_of_mem hqt
  have hmem2 : qt.1 ∈
      qgeom (qgeoOf (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take j))
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
            ⟨j,hj⟩)) :=
    (congrArg (fun l => qt.1 ∈ l) hpos).mp hmem
  obtain ⟨pl, hpl, hplpos⟩ := Tile.Construction.Prefix.ReaderChainMaterial.qSchedule_hit S C _ _ hst
      qt.1 hmem2
  refine ⟨pl, hpl, ?_⟩
  rw [hplpos]
  simp only [List.length_drop]

/-- Q6 misses every RET site (actual delivered input of the context). -/
theorem q6_ne_ret (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      context.place (Position.translate
        (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ((context.q6Moves column).get index).1 ≠ _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨pl, hpl, hplpos⟩ := q6_hit Tile.Construction.Native.ProbeTailLawU.refP5
      (receiverC code.tiles.length)
    context.original.bits context.word_eq context.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  have hlen : context.original.bits.length = receiverC code.tiles.length + 2 := by
    rw [context.word_eq]
    exact context.fields.full_length
  have hcol := column.isLt
  rw [context.word_eq] at hpl
  have hne := Tile.Construction.Intake.PrefixRet.delivered_q6_ne_ret_entry
      Tile.Construction.Native.ProbeTailLawU.refP5
    (receiverC code.tiles.length) (receiverM code.tiles.length)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length)
    context.fields (height_pos code.tiles.length) pl hpl en
    (by rw [receiverM_eq]; exact List.mem_append_left _ hen)
  intro h
  have hq := place_inj context h
  apply hne
  rw [receiverC_eq, receiverM_eq, ← hq, hplpos]
  have hsub : ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ) =
      (receiverC code.tiles.length : ℤ) + 1 - column.val := by
    rw [Nat.cast_sub (by omega)]; push_cast; omega
  have e0 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 0 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        context.original.bits.length column.val) mv.1 0 := by
    rw [c0, hsub]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
    ring
  have e1 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 1 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        context.original.bits.length column.val) mv.1 1 := by
    rw [c1]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  have e2 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((context.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 2 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        context.original.bits.length column.val) mv.1 2 := by
    rw [c2]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

end Q6

/-- **Every non-RET/CD own role misses every RET site.** -/
theorem own_ret_clear (context : ReceiverContext code) (r' : ReceiverRole hcode hseed context)
    (hr' : ¬IsRetCd r') (index : Fin (context.retMoves hcode hseed).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 ≠
      r'.move.1 := by
  obtain ⟨en, hen, he⟩ := ret_site context index
  rw [he]
  intro h
  cases r' with
  | q6 column i => exact q6_ne_ret context column i en hen h.symm
  | chain i => exact chain_ne_ret context i en hen h.symm
  | probe row i => exact probe_ne_ret context row i en hen h.symm
  | reset row i => exact reset_ne_ret context row i en hen h.symm
  | apex i => exact (apexClaim_clear context _ (Or.inl ⟨i, rfl⟩)).1 (.ret index) trivial
                  (he.trans h)
  | claim => exact (apexClaim_clear context _ (Or.inr rfl)).1 (.ret index) trivial (he.trans h)
  | ret _ => exact hr' trivial
  | cd _ => exact hr' trivial

end
end Tile.Construction.Intake.OwnIntakeRet

#print axioms Tile.Construction.Intake.OwnIntakeRet.place_inj
#print axioms Tile.Construction.Intake.OwnIntakeRet.lu_lane
#print axioms Tile.Construction.Intake.OwnIntakeRet.apexClaim_clear
#print axioms Tile.Construction.Intake.OwnIntakeRet.q6_ne_ret
#print axioms Tile.Construction.Intake.OwnIntakeRet.own_ret_clear
