/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.EnvelopeInduction
import Tile.Construction.Probe.TailSim
import Tile.Construction.Native.ClaimFactsS4
import Tile.Construction.Probe.TailSchedule
import Tile.Construction.Intake.ProbeTailInTailNative
import Tile.Construction.Intake.TailRuns
import Tile.Construction.Probe.Instance
import Tile.Construction.Native.RegionShallow
import Tile.Construction.Passes.Lift.SemanticDeliveredGeometry
import Tile.Construction.Prefix.StationHandoffTransition
import Tile.Construction.Prefix.ReceiverCentre

/-! # Static receiver-cube lemmas for `ReceiverCube`

`Tile.Construction.Labels.EnvelopeInduction.ReceiverCube` asks that every receiver role of every
`ReceiverContext` lies in the receiver's 3D cube. Positions of receiver roles are
functions of the context alone (`ReceiverRole.move`), so these are static
geometric lemmas. DISTANCE-ONE §3 gives the paper boxes:
Q6 `[-32L-115,-18]×[-a,-a+26]×[-18,7]`, P5 `[-32L-20,-16]×[-17h-56,-1]×[-64,11]`,
APEX `[-18,0]×[-37,-1]×{-14}` (receiver-centred), RET/CD depth ≥ 127.

This module proves every receiver role (Q6, CHAIN, PROBE, reset, APEX, claim,
RET, CD) and assembles `receiverCube`. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.ReceiverCube
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

/-! ## 1. Displacements from the decoder centre -/

/-- The decoder centre cell displaced by `v` is the centred point
`(v₀, v₁, v₂-14)` of the same block. -/
theorem translate_centre_eq_at (n : ℕ) (q v : Position 3) :
    Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.centerOff n)) =
      Tile.Construction.Chain.RetentionCommit.at_ n q (v 0, v 1, v 2 - 14) := by
  have hH := Tile.Construction.Chain.RetentionCommit.half_ge n
  have hb : Tile.Construction.Select.Sites.Bounded n
      (Tile.Construction.Race.Generated.pos 0 0 (-14)) := by
    intro i
    fin_cases i <;> simp [Tile.Construction.Race.Generated.pos] <;> omega
  funext k
  rw [Tile.Construction.Invariant.RootOwnership.centerOff_eq]
  simp only [Position.translate, Pi.add_apply, Blocks.cellOf,
      Tile.Construction.Chain.RetentionCommit.at_]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hb k]
  fin_cases k <;> simp [Tile.Construction.Race.Generated.pos,
                      Tile.Construction.Chain.RetentionHome.vec] <;> ring

/-- A displacement of at most 150 per coordinate keeps the centre's block. -/
theorem blockIndex_translate_centre (n : ℕ) (q v : Position 3)
    (hv : ∀ i, -150 ≤ v i ∧ v i ≤ 150) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Position.translate v (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
            (Tile.Construction.Model.Repr.centerOff n))) = q := by
  rw [translate_centre_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  have hH := Tile.Construction.Chain.RetentionCommit.half_ge n
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> dsimp only <;> omega

/-- A quarter turn keeps a symmetric horizontal bound and the z coordinate. -/
theorem rotate_bounds (r : QuarterTurn) (p : Position 3) (B : ℤ)
    (h0 : -B ≤ p 0 ∧ p 0 ≤ B) (h1 : -B ≤ p 1 ∧ p 1 ≤ B) :
    (-B ≤ r.rotatePosition p 0 ∧ r.rotatePosition p 0 ≤ B) ∧
      (-B ≤ r.rotatePosition p 1 ∧ r.rotatePosition p 1 ≤ B) ∧
        r.rotatePosition p 2 = p 2 := by
  cases r <;> simp [QuarterTurn.rotatePosition] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The receiver's decoder centre is the prime layout centre of its block. -/
theorem context_centre (context : ReceiverContext code) :
    context.centre hcode hseed =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length) :=
  Tile.Construction.Prefix.ReceiverCentre.context_centre context

/-! ## 2. Claim and APEX -/

theorem claim_cube (context : ReceiverContext code) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ (context.centre hcode hseed) = _
  rw [context_centre, Blocks.blockIndex_cellOf]

theorem apex_cube (context : ReceiverContext code) (index : Fin 55) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ (Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index))) = _
  have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds index
  have hz : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  have hin := rotate_bounds (Tile.Construction.Native.QT.rhoPow context.side.val)
      (Tile.Construction.Intake.TailConcrete.apexOff index) 37
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  have hout := rotate_bounds (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val)
    ((Tile.Construction.Native.QT.rhoPow context.side.val).rotatePosition
        (Tile.Construction.Intake.TailConcrete.apexOff index)) 37
    hin.1 hin.2.1
  have hw0 : -37 ≤ Tile.Construction.Return.RetNativeJ.rotP 2 context.side
      (Tile.Construction.Intake.TailConcrete.apexOff index) (0 : Fin 3) ∧
      Tile.Construction.Return.RetNativeJ.rotP 2 context.side
          (Tile.Construction.Intake.TailConcrete.apexOff index) (0 : Fin 3) ≤ 37 := hout.1
  have hw1 : -37 ≤ Tile.Construction.Return.RetNativeJ.rotP 2 context.side
      (Tile.Construction.Intake.TailConcrete.apexOff index) (1 : Fin 3) ∧
      Tile.Construction.Return.RetNativeJ.rotP 2 context.side
          (Tile.Construction.Intake.TailConcrete.apexOff index) (1 : Fin 3) ≤ 37 := hout.2.1
  have hw2 : Tile.Construction.Return.RetNativeJ.rotP 2 context.side
      (Tile.Construction.Intake.TailConcrete.apexOff index) (2 : Fin 3) = 0 := by
    rw [show Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index) (2 : Fin 3) =
      (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val).rotatePosition
        ((Tile.Construction.Native.QT.rhoPow context.side.val).rotatePosition
            (Tile.Construction.Intake.TailConcrete.apexOff index)) 2 from rfl,
      hout.2.2, hin.2.2, hz]
  rw [Position.translate, add_comm, ← Position.translate, context_centre]
  apply blockIndex_translate_centre
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega

/-! ## 3. Lane-placed roles -/

theorem receiverC_eq (n : ℕ) : receiverC n = Tile.Construction.Model.PayloadScale.r5C n := by
    unfold receiverC; rfl
theorem receiverM_eq (n : ℕ) : receiverM n = Tile.Construction.Model.PayloadScale.r5M n := by
    unfold receiverM; rfl
theorem receiverHeight_eq (n : ℕ) : receiverHeight n =
    Tile.Construction.Model.Scale.heightR5 n := by
  unfold receiverHeight; rfl

/-- A lane-box point of the context's own incoming lane is in the receiver cube. -/
theorem place_cube (context : ReceiverContext code) {C K : ℕ} {q : Position 3}
    (hb : Tile.Construction.Chain.RegionOwned.InLaneBox code.tiles.length C K q) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (context.place q) =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  unfold ReceiverContext.place
  rw [Tile.Construction.Chain.RegionOwned.deep_home hb,
      (Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]

/-- Every structural CHAIN move is a lane-box point (`walkMovesS_pos`,
`walk_key`, `Tile.Construction.Native.Writers.chain_inBox`). -/
theorem walk_inBox (n : ℕ) (s : Fin 4) {mv : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (h : mv ∈ Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0
        mv.1 := by
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s
      (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n)).map Prod.fst := List.mem_map_of_mem h
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  have hbox := (Tile.Construction.Native.Writers.chain_inBox he).1
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  rw [hpt]
  exact hbox

theorem chain_cube (context : ReceiverContext code) (index : Fin context.chainMoves.length) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
            (.chain index)).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ (context.chainMoves.get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
  exact place_cube context (walk_inBox _ _ hmv)

/-- A chain-frame point with coarse bounds is placed in the destination cube. -/
theorem lane_cube_of_bounds (n : ℕ) (b : Position 2) (s : Fin 4) (q : Position 3)
    (hx : -100 ≤ q 0 ∧ q 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60)
    (hy : -100 ≤ q 1 ∧ q 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100)
    (hz : -100 ≤ q 2 ∧ q 2 ≤ 100) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)
        (Tile.Construction.Intake.Lane.laneCell n
            (Tile.Construction.Model.ServiceInstallLayout.incoming b s) q) =
      Tile.Construction.Encoding.GridLayout.slice.embed b := by
  rw [Tile.Construction.Intake.Lane.laneCell_blockIndex,
      (Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  obtain ⟨hH, hhL, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  unfold Tile.Construction.Intake.Lane.lanePt
  apply Tile.Construction.Intake.Lane.inCube_rotSide_of_bounds <;>
    (try simp only [Tile.Construction.Model.ServiceInstallLayout.gX,
        Tile.Construction.Model.ServiceInstallLayout.gY]) <;> constructor <;> omega

theorem receiverProbe_eq (n : ℕ) : receiverProbe n =
    Tile.Construction.Seed.MacroSeedWord.seedProbe n := by
  unfold receiverProbe; rfl

/-- Every cell of the complete numeric P5 chronology (chain, all continuing
generations and the terminal row) has coarse chain-frame bounds
(`Tile.Construction.Probe.TailScheduleBounds.schedCell_bounds`,
`Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz`). -/
theorem complete_bounds (n : ℕ) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
        Tile.Construction.Probe.Instance.probeSystem
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map
        (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _ hpl
  have hb := Tile.Construction.Probe.ScheduleIdx.schedCell_bounds _ _ _
      (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    (Tile.Construction.Intake.ProbeTailInTailNative.seedProbe_coupling n) _ hcell
  have hyz := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz _ _ _ _ hcell
  rw [Tile.Construction.Intake.TailRuns.val_seedProbe] at hyz
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  simp only [Tile.Construction.Probe.ScheduleIdx.keyPos] at hb hyz
  unfold Tile.Construction.Chain.RetentionHome.Lz Tile.Construction.Chain.RetentionHome.hz
  push_cast [← hC]
  omega

/-- Each continuing generation lies inside every later entry schedule. -/
theorem round_sub_entry (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) :
    ∀ j k, k < j → ∀ pl ∈ Tile.Construction.Probe.TailSchedule.roundScheduleS S s C M ds k,
      pl ∈ Tile.Construction.Probe.TailSchedule.entryScheduleS S s C M ds j
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | j + 1, k, h => by
    intro pl hpl
    simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (round_sub_entry S s C M ds j k h pl hpl)
    · exact Or.inr hpl

/-- A structural complete-schedule position is a coarse lane point. -/
theorem completeS_bounds (n : ℕ) (S : System 3 String) (s : Fin 4) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  exact complete_bounds n hp

/-- A probe row at most the terminal generation is part of the complete chronology. -/
theorem probe_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds + 1) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS s C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
  · refine List.mem_append_left _ (round_sub_entry S s C M ds _ k h pl ?_)
    unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
    exact List.mem_append_left _ hpl
  · exact List.mem_append_right _ hpl

/-- A reset below the terminal generation is part of the complete chronology. -/
theorem reset_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) s
      (Tile.Construction.Probe.RowFrame.rowParity k) (Tile.Construction.Probe.RowFrame.probeTail ds
          k).length) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  refine List.mem_append_left _ (round_sub_entry S s C M ds _ k hk pl ?_)
  unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
  exact List.mem_append_right _ hpl

theorem probe_cube (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.probe row index)).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ ((context.probeMoves hcode hseed row).get index).1 = _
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
  obtain ⟨hx,hy,hz⟩ := completeS_bounds _ _ _ (List.mem_map_of_mem hmem)
  exact lane_cube_of_bounds _ _ _ _ hx hy hz

theorem reset_cube (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.reset row index)).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ ((context.resetMoves hcode hseed row).get index).1 = _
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
  obtain ⟨hx,hy,hz⟩ := completeS_bounds _ _ _ (List.mem_map_of_mem hmem)
  exact lane_cube_of_bounds _ _ _ _ hx hy hz

/-! ## 4. RET -/

section Ret
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.RetNativeJ
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced
open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Chain.RetentionCommit (at_)
open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

/-- Every native RET walk cell in the RET lane frame is a lane-box point
(`Tile.Construction.Probe.RegionBounds.retTemplate_bounds`; the box half of
`R5RetCdStars.ret_laneBox`). -/
theorem ret_walk_inBox (n : ℕ) (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Tile.Construction.Return.Generated.cellPos en.cell)) := by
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
  have c0 := Tile.Construction.Return.Generated.cellPos_zero en.cell
  have c1 := Tile.Construction.Return.Generated.cellPos_one en.cell
  have c2 := Tile.Construction.Return.Generated.cellPos_two en.cell
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos, c0, c1, c2] <;>
    omega

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

theorem ret_cube (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ ((context.retMoves hcode hseed).get index).1 = _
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
  have hcentre : context.centre hcode hseed =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) := by
    have h := translate_centre_eq_at code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver) 0
    simp only [Position.translate, zero_add, Pi.zero_apply, zero_sub] at h
    rw [context_centre, h]
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [hcentre, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact place_cube context (ret_walk_inBox _ en hen)

/-- The receiver's decoder centre as a centred point of its block. -/
theorem context_centre_at (context : ReceiverContext code) :
    context.centre hcode hseed =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) := by
  have h := translate_centre_eq_at code.tiles.length
    (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver) 0
  simp only [Position.translate, zero_add, Pi.zero_apply, zero_sub] at h
  rw [context_centre, h]

/-- Every C′/D′ cell (with B_GATE) in the RET lane frame is a lane-box point
(`Tile.Construction.Native.ClaimFactsS4.cellsK_box`; the box half of `R5RetCdStars.cd_laneBox`). -/
theorem cd_point_inBox (n : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
    (hc : c ∈ Tile.Construction.Return.CdNativeJ.cellsK
        (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n)
      (Position.translate (retBase (Tile.Construction.Model.PayloadScale.r5C n)
          (Tile.Construction.Model.PayloadScale.r5M n))
        (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
            (Tile.Construction.Model.PayloadScale.r5C n - Tile.Construction.Model.PayloadScale.r5M
            n))
          (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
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
  refine ⟨hCL, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
      Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos] at hb ⊢ <;>
    unfold hz at hh <;> omega

theorem cd_cube (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ ((context.cdMoves hcode hseed).get index).1 = _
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
  exact place_cube context (cd_point_inBox _ c hc)

end Ret

/-! ## 5. Q6 -/

section Q6
open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The typed Q6 run tracks the generated Q6SER state through `sourceState`
(`Tile.Construction.Prefix.StationHandoffTransition.sourceState_next`, one step at a time). -/
theorem q6Run_sourceState : ∀ (q : QState) (w : List Bool),
    (q6Run (sourceState q) w).2 = sourceState (w.foldl (fun s b => (qdelta s b).2) q)
  | _, [] => rfl
  | q, b :: w => by
    show (q6Run (Tile.Construction.Prefix.Transition.step (sourceState q) b).2 w).2 = _
    rw [Tile.Construction.Prefix.StationHandoffTransition.sourceState_next]
    exact q6Run_sourceState _ w

theorem sourceState_qInitial : sourceState qInitial = Tile.Construction.Prefix.State.State.head :=
    rfl

/-- Column `j` of a word is a station of the driver, with the state reached
after the first `j` bits. -/
theorem mem_stations_get {L : Type} (D : Tile.Construction.Passes.Driver.Driver 3 L) :
    ∀ (s : D.State) (w : List Bool) (j : ℕ) (h : j < w.length),
      (List.foldl D.step s (w.take j), w.get ⟨j,h⟩, w.drop (j+1)) ∈ D.stations s w
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | s, b :: w, 0, _ => by
    show _ ∈ (s, b, w) :: D.stations (D.step s b) w
    exact List.mem_cons_self
  | s, b :: w, j+1, h => by
    show _ ∈ (s, b, w) :: D.stations (D.step s b) w
    exact List.mem_cons_of_mem _ (mem_stations_get D (D.step s b) w j (by simpa using h))

/-- Every cell of a typed odd Q6 station piece on a delivered word lies in the
box `[-98,31]×[-1,25]×[-18,7]`: its coordinate list is the generated geometry
(`delivered_station_positions`), which `qGeoBoxOK_true` bounds. -/
theorem q6Piece_bounds {d0 d1 mark : Bool} {c : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    (-98 ≤ m.1 0 ∧ m.1 0 ≤ 31) ∧ (-1 ≤ m.1 1 ∧ m.1 1 ≤ 25) ∧ (-18 ≤ m.1 2 ∧ m.1 2 ≤ 7) := by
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
  have hg := (Tile.Construction.Model.ServiceSeam.geo_odd
      (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
    ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take j))
    ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
        ⟨j,hj⟩)).1
  have hbox := Tile.Construction.Native.RegionShallow.qGeoBoxOK_true
  simp only [Tile.Construction.Native.RegionShallow.qGeoBoxOK, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbox
  have hcell : Tile.Construction.Probe.RowReset.posCell qt.1 ∈
      Tile.Construction.Model.ServiceSeam.qGeo true
      (qgeoOf (List.foldl Tile.Construction.Prefix.PrefixReader.q6serDriver.step qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).take j))
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark c fs body ds).get
            ⟨j,hj⟩)) := by
    unfold Tile.Construction.Model.ServiceSeam.qGeo
    rw [if_pos rfl]
    exact List.mem_map_of_mem hmem2
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := hbox _ hg _ hcell
  exact ⟨⟨b0,b1⟩,⟨b2,b3⟩,⟨b4,b5⟩⟩

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

theorem q6_cube (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.q6 column index)).1 =
      Tile.Construction.Encoding.GridLayout.slice.embed context.receiver := by
  show Blocks.blockIndex _ ((context.q6Moves column).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  have hlen : context.original.bits.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length + 2 := by
    rw [context.word_eq, ← receiverC_eq]
    exact context.fields.full_length
  have hcol := column.isLt
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  show Blocks.blockIndex _ (Tile.Construction.Intake.Lane.laneCell code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming context.receiver context.side) _) = _
  apply lane_cube_of_bounds
  · rw [c0]; unfold Tile.Construction.Chain.RetentionHome.Lz; push_cast [← hC]; omega
  · rw [c1]; omega
  · rw [c2]; omega

end Q6

/-- **Every receiver role lies in the receiver's own cube.** -/
theorem receiverCube : Tile.Construction.Labels.EnvelopeInduction.ReceiverCube code hcode
    hseed := by
  intro context role
  cases role with
  | q6 column index => exact q6_cube context column index
  | chain index => exact chain_cube context index
  | probe row index => exact probe_cube context row index
  | reset row index => exact reset_cube context row index
  | apex index => exact apex_cube context index
  | claim => exact claim_cube context
  | ret index => exact ret_cube context index
  | cd index => exact cd_cube context index

#print axioms translate_centre_eq_at
#print axioms blockIndex_translate_centre
#print axioms rotate_bounds
#print axioms context_centre
#print axioms claim_cube
#print axioms apex_cube
#print axioms walk_inBox
#print axioms chain_cube
#print axioms retLane_eq_retFrame_at
#print axioms ret_walk_inBox
#print axioms ret_cube
#print axioms cd_point_inBox
#print axioms cd_cube
#print axioms lane_cube_of_bounds
#print axioms complete_bounds
#print axioms probe_cube
#print axioms reset_cube
#print axioms q6Run_sourceState
#print axioms mem_stations_get
#print axioms q6Piece_bounds
#print axioms q6_station_coords
#print axioms q6_cube
#print axioms receiverCube

end
end Tile.Construction.Intake.ReceiverCube
