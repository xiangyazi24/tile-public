/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCaseHeadNoClaim
import Tile.Section4.Round3.R5StarReceiverCube

/-! # M4 §2.2: incoming sides lie in disjoint half-open quadrants

`docs/r5-m4-proof.md` §2.2 line 119: "Other incoming sides lie in disjoint
half-open quadrants around the same centre: `x≤0,y<0`; `x<0,y≥0`; `x≥0,y>0`;
`x>0,y≤0`."

Every non-claim intake role (Q6, CHAIN, PROBE, reset, APEX) of a receiver
context `c` is the centred point `rotSide (opp c.side) u` of the receiver's block
with `u` in the band `u.x ≤ 0, u.y < 0` (`intake_band`):

* lane roles: `c.place q` is the centred point `rotSide (opp side) (gX+q₀+1, gY+q₁-1, q₂)`
  (`place_eq_at`); Q6 by `q6Piece_bounds` (`q₀ ≤ 32L-1`, `q₁ ≤ 25`), CHAIN by
  `chainIdx_bound` (`q₀ ≤ 32L+1`) and the `K = 0` lane box (`q₁ ≤ 94`), PROBE/reset by
  `schedCell_bounds` (`q₀ ≤ 32L+1`) and `schedCell_yz` (`q₁ ≤ 17h+55`);
* APEX: `apexOff ∈ [-18,0]×[-37,-1]` (`R5ZoneTable.apexOff_bounds`).

Two band points turned by different sides differ, and the centre `(0,0,-14)` is
in no turned band (`band_apart`, `centre_not_band`). Hence `SidesDisjoint`
(`sidesDisjoint`). -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarIntakeBands
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarCaseHeadNoClaim R5StarReceiverCube
open Tile.Section4.Round3.R5ServiceInstallLayout (opp rotSide gX gY)
open Tile.Section4.Round3.RetentionR5Commit (at_)
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The intake band `x ≤ 0, y < 0`. -/
def Band (u : ScaleR5.Pt) : Prop := u.1 ≤ 0 ∧ u.2.1 < 0

theorem at_inj (n : ℕ) (D : Position 3) {w w' : ScaleR5.Pt} (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← R5ServiceModel.centred_at n D w, h, R5ServiceModel.centred_at]

/-- Two band points turned by different sides differ. -/
theorem band_apart (k d : Fin 4) (hkd : k ≠ d) (u v : ScaleR5.Pt) (hu : Band u) (hv : Band v) :
    rotSide k u ≠ rotSide d v := by
  obtain ⟨ux, uy, uz⟩ := u
  obtain ⟨vx, vy, vz⟩ := v
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  simp only at hu1 hu2 hv1 hv2
  fin_cases k <;> fin_cases d <;> simp [rotSide] at hkd ⊢ <;> omega

/-- The centre is in no turned band. -/
theorem centre_not_band (k : Fin 4) (u : ScaleR5.Pt) (hu : Band u) :
    ((0, 0, -14) : ScaleR5.Pt) ≠ rotSide k u := by
  obtain ⟨ux, uy, uz⟩ := u
  obtain ⟨hu1, hu2⟩ := hu
  simp only at hu1 hu2
  fin_cases k <;> simp [rotSide] <;> omega

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place R5LaneR5.laneCell R5LaneR5.lanePt
  rw [(R5ServiceInstallLayout.destination_incoming _ _).1]
  rfl

/-- A lane point with `q₀ ≤ 32L+17` and `q₁ < 17h+56` is in the turned band. -/
theorem lane_band (context : ReceiverContext code) (q : Position 3)
    (hx : q 0 ≤ 32 * RetentionR5Home.Lz code.tiles.length + 17)
    (hy : q 1 < 17 * RetentionR5Home.hz code.tiles.length + 56) :
    ∃ u : ScaleR5.Pt, Band u ∧
      context.place q = at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
        (rotSide (opp context.side) u) := by
  refine ⟨_, ⟨?_, ?_⟩, place_eq_at context q⟩ <;> simp only [gX, gY] <;> omega

/-! ## Per role -/

theorem q6_band (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    ∃ u : ScaleR5.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.q6 column index)).1 =
        at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : ScaleR5.Pt, Band u ∧ ((context.q6Moves column).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  have hlen : context.original.bits.length = R5PayloadScale.r5C code.tiles.length + 2 := by
    rw [context.word_eq, ← receiverC_eq]
    exact context.fields.full_length
  have hcol := column.isLt
  have hC := R5PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, -, hL, hh⟩ := P7RegionOwned.scale_facts code.tiles.length
  apply lane_band
  · rw [c0]; unfold RetentionR5Home.Lz; push_cast [← hC]; omega
  · rw [c1]; omega

theorem chain_band (context : ReceiverContext code) (index : Fin context.chainMoves.length) :
    ∃ u : ScaleR5.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.chain index)).1 =
        at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : ScaleR5.Pt, Band u ∧ (context.chainMoves.get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
  have hbox := walk_inBox _ _ hmv
  have hpos : mv.1 ∈ (P5TDrivers.walkMovesS context.side
      (R5PayloadScale.r5C code.tiles.length) (R5PayloadScale.r5M code.tiles.length)).map
        Prod.fst := List.mem_map_of_mem hmv
  rw [P5TSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := P7RegionBounds.walk_key hmv'
  have hpt : mv.1 = R5LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  have hb := ProbeScheduleIdx.chainIdx_bound _ _ (R5PayloadScale.r5M_le_r5C code.tiles.length)
    e he
  have hC := R5PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, hLh, hL, hh⟩ := P7RegionOwned.scale_facts code.tiles.length
  have hy := hbox.y_hi
  apply lane_band
  · rw [hpt, R5LaneExtra.keyPos_0]; unfold RetentionR5Home.Lz; push_cast [← hC]; omega
  · push_cast at hy; omega

/-- A complete-chronology position is in the band rectangle `q₀ ≤ 32L+1`, `q₁ ≤ 17h+55`
(`schedCell_bounds`, `schedCell_yz`). -/
theorem complete_band (n : ℕ) {p : Position 3}
    (hp : p ∈ (ProbeRowsRegionalComplete.completeSchedule PassDriverProbeInstance.probeSystem
      (R5PayloadScale.r5C n) (R5PayloadScale.r5M n) (MacroSeedR5Word.seedProbe n)).map
        (·.position)) :
    p 0 ≤ 32 * RetentionR5Home.Lz n + 1 ∧ p 1 ≤ 17 * RetentionR5Home.hz n + 55 := by
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hp
  have hcell := R5P5InTailNative.schedCell_of_complete_mem _ _ _ _ hpl
  have hb := ProbeScheduleIdx.schedCell_bounds _ _ _ (R5PayloadScale.r5M_le_r5C n)
    (R5P5InTailNative.seedProbe_coupling n) _ hcell
  have hyz := R5P5InTailNative.schedCell_yz _ _ _ _ hcell
  rw [R5IntakeTailRuns.val_seedProbe] at hyz
  have hC := R5PayloadScale.r5C_add_two n
  simp only [ProbeScheduleIdx.keyPos] at hb hyz
  unfold RetentionR5Home.Lz RetentionR5Home.hz
  push_cast [← hC]
  omega

theorem completeS_band (n : ℕ) (S : System 3 String) (s : Fin 4) {p : Position 3}
    (hp : p ∈ (P5TSchedule.completeScheduleS S s (R5PayloadScale.r5C n) (R5PayloadScale.r5M n)
      (MacroSeedR5Word.seedProbe n)).map (·.position)) :
    p 0 ≤ 32 * RetentionR5Home.Lz n + 1 ∧ p 1 ≤ 17 * RetentionR5Home.hz n + 55 := by
  rw [P5TSchedule.completeScheduleS_positions S PassDriverProbeInstance.probeSystem] at hp
  exact complete_band n hp

theorem probe_band (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    ∃ u : ScaleR5.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.probe row index)).1 =
        at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : ScaleR5.Pt, Band u ∧ ((context.probeMoves hcode hseed row).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < ProbeWord.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, receiverHeight_eq] at h
    rw [context.probe_eq, receiverProbe_eq, R5IntakeTailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ P5TSchedule.completeScheduleS (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = R5PayloadScale.r5C _ from receiverC_eq _,
    show context.M = R5PayloadScale.r5M _ from receiverM_eq _, context.probe_eq,
    receiverProbe_eq] at hmem
  obtain ⟨hx,hy⟩ := completeS_band _ _ _ (List.mem_map_of_mem hmem)
  exact lane_band context _ (by omega) (by omega)

theorem reset_band (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    ∃ u : ScaleR5.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.reset row index)).1 =
        at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : ScaleR5.Pt, Band u ∧ ((context.resetMoves hcode hseed row).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only [ReceiverContext.C, ReceiverContext.M, receiverC_eq, receiverM_eq, context.probe_eq,
    receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, receiverHeight_eq] at hrow
  rw [← R5IntakeTailRuns.val_seedProbe] at hrow
  have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  obtain ⟨hx,hy⟩ := completeS_band _ _ _ (List.mem_map_of_mem hmem)
  exact lane_band context _ (by omega) (by omega)

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((R5RetNativeJ.rotP 2 s a 0, R5RetNativeJ.rotP 2 s a 1, R5RetNativeJ.rotP 2 s a 2 - 14) :
        ScaleR5.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [R5RetNativeJ.rotP, QT.rhoPow, QT.comp, QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

theorem apex_band (context : ReceiverContext code) (index : Fin 55) :
    ∃ u : ScaleR5.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.apex index)).1 =
        at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : ScaleR5.Pt, Band u ∧ Position.translate (context.centre hcode hseed)
    (R5RetNativeJ.rotP 2 context.side (R5IntakeTailConcrete.apexOff index)) = _
  have hoff := R5ZoneTable.apexOff_bounds index
  have hz : R5IntakeTailConcrete.apexOff index 2 = 0 := by
    unfold R5IntakeTailConcrete.apexOff; split_ifs <;> rfl
  refine ⟨(R5IntakeTailConcrete.apexOff index 0, R5IntakeTailConcrete.apexOff index 1, -14),
    ⟨?_, ?_⟩, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · rw [Position.translate, add_comm, ← Position.translate, context_centre,
      translate_centre_eq_at, rotP_flat context.side _ hz]

/-- **Every non-claim intake role is in its side's turned band.** -/
theorem intake_band (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hi : IsIntake r) (hnc : ¬IsClaim r) :
    ∃ u : ScaleR5.Pt, Band u ∧
      r.move.1 = at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver)
        (rotSide (opp context.side) u) := by
  cases r with
  | q6 column index => exact q6_band context column index
  | chain index => exact chain_band context index
  | probe row index => exact probe_band context row index
  | reset row index => exact reset_band context row index
  | apex index => exact apex_band context index
  | claim => exact (hnc trivial).elim
  | ret index => exact hi.elim
  | cd index => exact hi.elim

/-- The claim site is the centred point `(0,0,-14)`. -/
theorem claim_at (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      at_ code.tiles.length (Paper.GridLayout.slice.embed context.receiver) (0, 0, -14) :=
  context_centre_at context

/-- Members of `I(c)` are intake roles. -/
theorem isIntake_of_mem (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (h : r ∈ intakeRoles hcode hseed context) : IsIntake r := by
  cases r with
  | ret index =>
    exfalso
    unfold intakeRoles resetRolesAt at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at h
    rcases h with (((⟨_, _, h⟩ | ⟨_, h⟩) | ⟨row, h⟩) | ⟨_, h⟩) | h
    · cases h
    · cases h
    · split_ifs at h <;> simp_all
    · cases h
    · cases h
  | cd index =>
    exfalso
    unfold intakeRoles resetRolesAt at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at h
    rcases h with (((⟨_, _, h⟩ | ⟨_, h⟩) | ⟨row, h⟩) | ⟨_, h⟩) | h
    · cases h
    · cases h
    · split_ifs at h <;> simp_all
    · cases h
    · cases h
  | _ => trivial

/-- **`SidesDisjoint`**: another side's non-claim intake misses `I(c)`. -/
theorem sidesDisjoint : SidesDisjoint code hcode hseed := by
  intro st placements run raw ancestry _ child c role _ _ _ _ o' c' r' _ hrec hside hi' hnc'
    r hr
  obtain ⟨u', hu', hp'⟩ := intake_band c' r' hi' hnc'
  rw [hrec] at hp'
  rw [hp']
  intro he
  have hopp : opp c.side ≠ opp c'.side := by
    intro h
    have := congrArg opp h
    rw [R5ServiceInstallLayout.opp_opp, R5ServiceInstallLayout.opp_opp] at this
    exact hside this.symm
  by_cases hc : IsClaim r
  · cases r with
    | claim =>
      rw [claim_at] at he
      exact centre_not_band _ u' hu' (at_inj _ _ he)
    | _ => exact hc.elim
  · obtain ⟨u, hu, hp⟩ := intake_band c r (isIntake_of_mem c r hr) hc
    rw [hp] at he
    exact band_apart _ _ hopp u u' hu hu' (at_inj _ _ he)

end
end Tile.Section4.Round3.R5StarIntakeBands

#print axioms Tile.Section4.Round3.R5StarIntakeBands.band_apart
#print axioms Tile.Section4.Round3.R5StarIntakeBands.intake_band
#print axioms Tile.Section4.Round3.R5StarIntakeBands.isIntake_of_mem
#print axioms Tile.Section4.Round3.R5StarIntakeBands.sidesDisjoint
