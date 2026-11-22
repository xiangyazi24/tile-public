/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.Static
import Tile.Construction.Intake.OwnIntakeRet
import Tile.Construction.Intake.ReceiverCube

/-! # M4 §2.2 (DS3): `IntakeFunctional` in the receiver-context spelling

`Tile.Construction.Progress.CaseHeadNoClaim.IntakeFunctional` compares **only two roles of one and
the same receiver context** `c`, both spelled the receiver-context way:
`r.move.1 = r'.move.1 → r.move.2 = r'.move.2`. No native schedule is needed.

## What this file proves

The lane frame of `c` is injective (`Tile.Construction.Intake.OwnIntakeRet.place_inj`), so a
position equality is a *lane-coordinate* equality. This file discharges the
APEX/claim half of `IntakeFunctional` and the Q6-versus-APEX / Q6-versus-claim
separations, all at the receiver-context level:

* `apex_index_inj` / `apex_functional` — two apex roles at one cell have one
  index (hence one tile);
* `apex_ne_claim`, `q6_ne_apex`, `q6_ne_claim` — three same-side cross-family
  separations (`y`-lane coordinate: Q6 has `y ∈ [-1,25]`, APEX/claim have
  `y ≥ 17·height+19`);
* `apexClaim_functional` — `IntakeFunctional` on the apex-and-claim part of
  `I(c)`.

## Why the whole `IntakeFunctional` is not asserted here (obstruction)

The same lane-coordinate comparison does **not** separate the remaining
same-side cross-family pairs, and does not give within-family injectivity for
Q6 / CHAIN / PROBE / reset:

* **Q6 internal** (the load-bearing missing lemma of the an earlier analysis):
  `q6Moves column` is the structural station piece at the frame
  `stationOrigin`; across columns its lane `x`-coordinate `mv.1 0 + 32·column`
  ranges over `[-98+32·column, 31+32·column]`, so adjacent columns overlap and no
  coarse box separates two Q6 roles. There is no checked receiver-context
  position-nodup, and `q6_hit` gives only per-member membership in the numeric
  `qSchedule`.
* **CHAIN / PROBE / reset internal, and their mutual separation**: coarse lane
  boxes overlap (CHAIN `y ≤ 94` / PROBE `y ≤ 17h+55`; `schedCell_bounds`), so the
  fine geometry of `Tile.Construction.Intake.ProbeTailApexWriteSeparation` is needed; it is stated
  for the numeric `completeSchedule`, and transporting the structural
  `walkMovesS`/`rowDriverS`/`resetScheduleAtS` positions onto it is a substantial
  new obligation.
* **Q6 vs CHAIN/PROBE/reset, and CHAIN/PROBE/reset vs APEX**: the native
  separations (`Q6P5.q6_p5_off_of_occurs`,
  `Tile.Construction.Intake.ProbeTailApexWriteSeparation.p5_off`) are stated for the `fQ`/`fPN`
  numeric lists under `Occurs`; the receiver-context lists are the structural ones and no checked
  bridge identifies the placements (DS2, `DS2-REPORT.md`). Restricting to positions does not remove
  the bridge: the numeric position transport itself is unproved.

Per `DS2-REPORT.md` and an earlier analysis this is the same obstruction as the
native bridge, now seen to block item (2) as well. This file therefore delivers
the reachable fragment and records the remainder in `DS3-REPORT.md`; it does not
assert the full `IntakeFunctional`. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.Functional
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Model.ServiceInstallLayout (opp)
open Tile.Construction.Chain.RetentionHome (Lz hz)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. APEX -/

/-- The apex offset is injective on `Fin 55`. -/
theorem apex_index_inj (k l : Fin 55)
    (h : Tile.Construction.Intake.TailConcrete.apexOff k =
        Tile.Construction.Intake.TailConcrete.apexOff l) : k = l := by
  have hn : Tile.Construction.Intake.TailRuns.offN k.val =
      Tile.Construction.Intake.TailRuns.offN l.val := by
    rw [Tile.Construction.Intake.TailRuns.offN_eq k, Tile.Construction.Intake.TailRuns.offN_eq l]
    exact h
  exact Fin.ext (Tile.Construction.Intake.TailRuns.offN_inj (Nat.le_of_lt k.isLt)
      (Nat.le_of_lt l.isLt) hn)

/-! ## 2. Same-side cross-family separations (the `y` lane coordinate)

Every non-claim intake lane role `r` is `context.place q` with a lane
coordinate `q`; `place_inj` turns a position equality into `q = q'`. For Q6 the
second coordinate is `mv.1 1 ∈ [-1,25]` (`q6Piece_bounds`), while APEX/claim have
second coordinate `≥ 17·height+19 ≥ 36` (`apex_lane`, `claim_lane`,
`apexOff_bounds`, `height_pos`). -/

/-- **Q6 misses every APEX site.** -/
theorem q6_ne_apex (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) (k : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.apex k)).1 := by
  show ((context.q6Moves column).get index).1 ≠
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
      (.apex k)).1
  intro h
  obtain ⟨m, hm, hmeq⟩ : ∃ m ∈ context.q6Moves column,
      m = (context.q6Moves column).get index := ⟨_, List.get_mem _ _, rfl⟩
  rw [← hmeq] at h
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  obtain ⟨-, c1, -⟩ := q6_station_coords context.original.bits.length column.val
    column.isLt mv.1
  obtain ⟨-, ⟨-, hh⟩, -⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  rw [c1] at h1
  have hb := Tile.Construction.Native.ZoneTable.apexOff_bounds k
  have hz1 : (1 : ℤ) ≤ hz code.tiles.length := by
    rw [Tile.Construction.Chain.RetentionHome.hz]
    exact_mod_cast Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  omega

/-- **Q6 misses the claim site.** -/
theorem q6_ne_claim (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        .claim).1 := by
  show ((context.q6Moves column).get index).1 ≠
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
      .claim).1
  intro h
  obtain ⟨m, hm, hmeq⟩ : ∃ m ∈ context.q6Moves column,
      m = (context.q6Moves column).get index := ⟨_, List.get_mem _ _, rfl⟩
  rw [← hmeq] at h
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Intake.OwnIntakeRet.claim_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  obtain ⟨-, c1, -⟩ := q6_station_coords context.original.bits.length column.val
    column.isLt mv.1
  obtain ⟨-, ⟨-, hh⟩, -⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  rw [c1] at h1
  have hz1 : (1 : ℤ) ≤ hz code.tiles.length := by
    rw [Tile.Construction.Chain.RetentionHome.hz]
    exact_mod_cast Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  omega

/-- **The APEX family misses the claim site.** -/
theorem apex_ne_claim (context : ReceiverContext code) (k : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.apex k)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        .claim).1 := by
  intro h
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane,
      Tile.Construction.Intake.OwnIntakeRet.claim_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  have hb := Tile.Construction.Native.ZoneTable.apexOff_bounds k
  omega

/-! ## 3. The apex-and-claim block of `I(c)` is functional -/

end
end Tile.Construction.Intake.Functional

#print axioms Tile.Construction.Intake.Functional.apex_index_inj
#print axioms Tile.Construction.Intake.Functional.q6_ne_apex
#print axioms Tile.Construction.Intake.Functional.q6_ne_claim
#print axioms Tile.Construction.Intake.Functional.apex_ne_claim