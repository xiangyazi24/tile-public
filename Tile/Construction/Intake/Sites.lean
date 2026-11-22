/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.Functional
import Tile.Construction.Intake.Chain
import Tile.Construction.Passes.Lift.SemanticSchedule
import Tile.Construction.Prefix.ReaderChainVacancy
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Passes.Lift.WholeSchedule
import Tile.Construction.Probe.TailSchedule

/-! # M4 §2.2: the intake sites are pairwise distinct (`IntakeFunctional`)

`docs/r5-m4-proof.md` §2.2 line 113 ("one prescribed tile per site"). The intake
list `I(c) = intakeRoles hcode hseed c` of a receiver context `c` splits as
`Q6 ++ P5 ++ APEX ++ [claim]` (`intakeRoles_eq`), with `P5 = CHAIN ++ rows`. Every
site is a lane point `c.place q` of the incoming lane, and `c.place` is injective
(`Tile.Construction.Intake.OwnIntakeRet.place_inj`), so everything is compared in lane coordinates.

* Q6: the Q6 columns are the framed structural chronology
  (`Tile.Construction.Intake.Chain.q6_flat`), whose positions are a translate of the Q6SER pass
  schedule on the delivered word (`Tile.Construction.Passes.Lift.SemanticSchedule.pass_eq_word`,
  `pass_positions` with `delivered_station_positions`); the pass has no repeated position
  (`follow_pass_nodup`, `q6serNodupObligations`).
* P5: the CHAIN and the PROBE/reset rows, in `I(c)` order, are exactly the
  structural complete chronology `Tile.Construction.Probe.TailSchedule.completeScheduleS` in the
  lane (`p5_move`); its positions are those of the numeric complete schedule
  (`completeScheduleS_positions`), which has no repeats
  (`Tile.Construction.Passes.Lift.WholeSchedule.completeSchedule_positions_nodup`, from the
  context's own `digits_nonempty` and `probe_length`).
* APEX: `apexOff` is injective (`Tile.Construction.Intake.Functional.apex_index_inj`).
* Q6 versus P5: a Q6 site is a `qSchedule` cell of the delivered word
  (`Tile.Construction.Intake.OwnIntakeRet.q6_hit`), a P5 site is a cell of `initialVacNeed`
  (`Tile.Construction.Prefix.ProbeTailSchedVacNeed.completeSchedule_mem_initialVacNeed`), and these
  are disjoint for every delivered input
  (`Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed`, applied to
  `c.fields`).
* P5 versus APEX: the APEX lane point is `apexLocal` (`apexLocal_eq`), which no
  complete-schedule cell reaches
  (`Tile.Construction.Intake.ProbeTailApexWriteSeparation.complete_off_apex`).
* Q6 versus APEX and claim, APEX versus claim: `Tile.Construction.Intake.Functional`.
* P5 versus claim: the claim centre is in no turned band (`Tile.Construction.Intake.Bands`).

Hence `sites_nodup`: the positions of `I(c)` have no repeats, so two intake roles at
one site are the same role (`role_eq_of_site`), and `intakeFunctional`. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.Sites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube
open Tile.Construction.Intake.OwnIntakeRet (place_inj)
open Tile.Construction.Model.ServiceInstallLayout (opp)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Native.ProbeTailLawU (refP5 refP5_glue)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. List bookkeeping -/

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

theorem finRange_flatMap {α : Type} :
    ∀ (L : ℕ) (F : ℕ → List α),
      (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

/-! ## 2. The split of `I(c)` -/

/-- The Q6 columns of `I(c)`. -/
def q6Roles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  (List.finRange c.original.bits.length).flatMap fun column =>
    (List.finRange (c.q6Moves column).length).map fun i => .q6 column i

/-- The P5 part of `I(c)`: CHAIN, then PROBE/reset rows. -/
def p5Roles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  (List.finRange c.chainMoves.length).map (fun i => .chain i) ++
  ((List.finRange (c.height+1)).flatMap fun row =>
      (List.finRange (c.probeMoves hcode hseed row).length).map (fun i => .probe row i) ++
        resetRolesAt hcode hseed c row)

/-- The APEX bridge of `I(c)`. -/
def apexRoles (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    List (ReceiverRole hcode hseed c) :=
  (List.finRange 55).map (fun i => .apex i)

theorem intakeRoles_eq (c : ReceiverContext code) :
    intakeRoles hcode hseed c =
      q6Roles hcode hseed c ++ (p5Roles hcode hseed c ++
          (apexRoles hcode hseed c ++ [.claim])) := by
  unfold intakeRoles q6Roles p5Roles apexRoles
  simp only [List.append_assoc]

theorem mem_q6Roles {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hr : r ∈ q6Roles hcode hseed c) :
    ∃ column index, r = .q6 column index := by
  unfold q6Roles at hr
  obtain ⟨column, -, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨index, -, rfl⟩ := List.mem_map.mp hr
  exact ⟨column, index, rfl⟩

theorem p5_not_claim {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) : ¬IsClaim r := by
  intro hcl
  cases r with
  | claim =>
    unfold p5Roles resetRolesAt at hr
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨_, h⟩ | ⟨row, h⟩
    · cases h
    · split_ifs at h <;> simp_all
  | _ => exact hcl

/-! ## 3. The P5 part is the structural complete chronology in the lane -/

/-- A structural placement read in the lane of `c`. -/
def laneMove (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (pl : (simulator code hcode hseed).Placement) :
        Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  (c.place pl.position, pl.tile)

/-- PROBE row `k`, followed by its reset when `k` is below the height. -/
def rowMoves (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code)
    (k : ℕ) : List Tile.Construction.Passes.Out.OutgoingSource.StringMove :=
  ((Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS c.side c.C c.M c.fields.ds k).passSchedule
      (simulator code hcode hseed) Tile.Construction.Prefix.ProbeState.State.head
          (c.probeWord k)).map
    (laneMove hcode hseed c) ++
  (if k < c.height then
    (Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS (simulator code hcode hseed)
      (Tile.Construction.Probe.RowFrame.rowOffset c.C c.M c.fields.ds k) c.side
          (Tile.Construction.Probe.RowFrame.rowParity k)
      (Tile.Construction.Probe.RowFrame.probeTail c.fields.ds k).length).map
          (laneMove hcode hseed c)
  else [])

theorem row_move (c : ReceiverContext code) (row : Fin (c.height+1)) :
    ((List.finRange (c.probeMoves hcode hseed row).length).map
        (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
      resetRolesAt hcode hseed c row).map ReceiverRole.move =
      rowMoves hcode hseed c row.val := by
  rw [List.map_append, map_get_comp (c.probeMoves hcode hseed row)
    (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl)]
  unfold resetRolesAt rowMoves
  by_cases h : row.val < c.height
  · rw [dif_pos h, if_pos h, map_get_comp (c.resetMoves hcode hseed ⟨row.val,h⟩)
      (fun i => (ReceiverRole.reset ⟨row.val,h⟩ i : ReceiverRole hcode hseed c))
      ReceiverRole.move (fun _ => rfl)]
    unfold ReceiverContext.probeMoves ReceiverContext.resetMoves
    rfl
  · rw [dif_neg h, if_neg h, List.map_nil]
    unfold ReceiverContext.probeMoves
    rfl

theorem rows_move (c : ReceiverContext code) :
    ((List.finRange (c.height+1)).flatMap fun row =>
        (List.finRange (c.probeMoves hcode hseed row).length).map
          (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
          resetRolesAt hcode hseed c row).map ReceiverRole.move =
      (List.range (c.height+1)).flatMap (rowMoves hcode hseed c) := by
  rw [List.map_flatMap, ← finRange_flatMap]
  congr 1
  funext row
  exact row_move c row

theorem rows_range (c : ReceiverContext code) :
    ∀ k, k ≤ c.height →
      (List.range k).flatMap (rowMoves hcode hseed c) =
        ((List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS
            (simulator code hcode hseed)
          c.side c.C c.M c.fields.ds)).map (laneMove hcode hseed c)
  | 0, _ => by simp
  | k+1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, rows_range c k (by omega),
      List.map_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold rowMoves Tile.Construction.Probe.TailSchedule.roundScheduleS ReceiverContext.probeWord
    rw [if_pos (by omega : k < c.height), List.map_append]

theorem entry_eq (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ∀ k, Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k =
      Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds 0 ++
        (List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds)
  | 0 => by simp
  | k+1 => by
    show Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k ++
      Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds k = _
    rw [entry_eq S s n m ds k, List.range_succ, List.flatMap_append, List.append_assoc]
    simp

theorem chain_eq (c : ReceiverContext code) :
    c.chainMoves = (Tile.Construction.Probe.TailSchedule.entryScheduleS (simulator code hcode hseed)
        c.side c.C c.M
      c.fields.ds 0).map (laneMove hcode hseed c) := by
  unfold ReceiverContext.chainMoves
  simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.map_map]
  rfl

theorem height_val (c : ReceiverContext code) : Tile.Construction.Probe.Word.val c.fields.ds =
    c.height := by
  rw [c.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
  show _ = receiverHeight _
  rw [receiverHeight_eq]

/-- **The P5 part of `I(c)` is the structural complete chronology in the lane.** -/
theorem p5_move (c : ReceiverContext code) :
    (p5Roles hcode hseed c).map ReceiverRole.move =
      (Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed) c.side
          c.C c.M
        c.fields.ds).map (laneMove hcode hseed c) := by
  unfold p5Roles
  rw [List.map_append, map_get_comp c.chainMoves
    (fun i => (ReceiverRole.chain i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl), rows_move, List.range_succ,
    List.flatMap_append, rows_range c c.height le_rfl]
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rw [height_val c, entry_eq, List.map_append, List.map_append, ← chain_eq c]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowMoves,
    lt_self_iff_false, if_false, List.append_assoc, ReceiverContext.probeWord]

/-! ## 4. Lane coordinates of the families -/

/-- A P5 site is the lane point of a numeric complete-schedule cell. -/
theorem p5_local (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) :
    ∃ pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule refP5 c.C c.M c.fields.ds,
      r.move.1 = c.place pl.position := by
  have hm : r.move ∈ (p5Roles hcode hseed c).map ReceiverRole.move := List.mem_map_of_mem hr
  rw [p5_move] at hm
  obtain ⟨pl, hpl, he⟩ := List.mem_map.mp hm
  have hp := List.mem_map_of_mem (f := fun pl : (simulator code hcode hseed).Placement =>
    pl.position) hpl
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _ refP5] at hp
  obtain ⟨pl0, hpl0, hpos⟩ := List.mem_map.mp hp
  refine ⟨pl0, hpl0, ?_⟩
  rw [← he]
  show c.place pl.position = c.place pl0.position
  rw [hpos]

/-- A Q6 site is the lane point of a cell of the Q6SER schedule on the delivered word. -/
theorem q6_local (c : ReceiverContext code) (column : Fin c.original.bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ c.q6Moves column) :
    ∃ pl ∈ Tile.Construction.Prefix.ReaderChainMaterial.qSchedule refP5
        (receiverC code.tiles.length) c.original.bits,
      m.1 = c.place pl.position := by
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨pl, hpl, hplpos⟩ := Tile.Construction.Intake.OwnIntakeRet.q6_hit refP5
      (receiverC code.tiles.length)
    c.original.bits c.word_eq c.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords c.original.bits.length column.val column.isLt mv.1
  have hlen : c.original.bits.length = receiverC code.tiles.length + 2 := by
    rw [c.word_eq]
    exact c.fields.full_length
  have hcol := column.isLt
  refine ⟨pl, hpl, ?_⟩
  show c.place _ = _
  congr 1
  rw [hplpos]
  have hsub : ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ) =
      (receiverC code.tiles.length : ℤ) + 1 - column.val := by
    rw [Nat.cast_sub (by omega)]; push_cast; omega
  have e0 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 0 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 0 := by
    rw [c0, hsub]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
    ring
  have e1 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 1 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 1 := by
    rw [c1]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  have e2 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 2 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 2 := by
    rw [c2]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  funext i
  fin_cases i
  · exact e0.symm
  · exact e1.symm
  · exact e2.symm

section Apex
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.RetNativeJ
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced
open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- The APEX lane point is the native `apexLocal` of the receiver's parameters. -/
theorem apexLocal_eq (n C M m : ℕ) (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (k : Fin 55) :
    Tile.Construction.Native.IntakeSeparation.apexLocal C M m k =
      ![Tile.Construction.Intake.TailConcrete.apexOff k 0 + 32 * Lz n + 17,
        Tile.Construction.Intake.TailConcrete.apexOff k 1 + 17 * hz n + 56, -14] := by
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff k 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  funext i
  fin_cases i <;>
    simp [Tile.Construction.Native.IntakeSeparation.apexLocal, claimPos, retBase,
        Position.translate_apply, cellPos,
      addCell, aAnchor, claimCell, claimEntry, Entry.cell, Tile.Construction.Return.Generated.pos,
      Tile.Checker.TreeStock.pos, hz0] <;> linarith

end Apex

/-! ## 5. Separations -/

theorem q6_ne_p5 (c : ReceiverContext code) {r r' : ReceiverRole hcode hseed c}
    (hr : r ∈ q6Roles hcode hseed c) (hr' : r' ∈ p5Roles hcode hseed c) :
    r.move.1 ≠ r'.move.1 := by
  obtain ⟨column, index, rfl⟩ := mem_q6Roles hr
  obtain ⟨pl, hpl, hpos⟩ := q6_local c column (List.get_mem (c.q6Moves column) index)
  obtain ⟨pl', hpl', hpos'⟩ := p5_local c hr'
  intro h
  change ((c.q6Moves column).get index).1 = _ at h
  rw [hpos, hpos'] at h
  have hx := place_inj c h
  have hdis := Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed refP5
    (receiverC code.tiles.length) (receiverM code.tiles.length)
    c.fields.d0 c.fields.d1 c.fields.mark c.fields.counter0 c.fields.fields c.fields.body
    c.fields.ds c.fields.fields_length c.fields.full_length c.fields.probe_length
  have hq : pl.position ∈ Tile.Construction.Prefix.ReaderChainMaterial.qCells refP5
      (receiverC code.tiles.length)
      c.fields.word := by
    rw [← c.word_eq]
    unfold Tile.Construction.Prefix.ReaderChainMaterial.qCells
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hpl)
  have hv := Tile.Construction.Prefix.ProbeTailSchedVacNeed.completeSchedule_mem_initialVacNeed
      refP5 c.C c.M c.fields.ds pl' hpl'
  rw [← hx] at hv
  exact Finset.disjoint_left.mp hdis hq hv

theorem p5_ne_apex (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) (k : Fin 55) :
    r.move.1 ≠ (ReceiverRole.apex k : ReceiverRole hcode hseed c).move.1 := by
  obtain ⟨pl, hpl, hpos⟩ := p5_local c hr
  rw [hpos, Tile.Construction.Intake.OwnIntakeRet.apex_lane]
  intro h
  have hq := place_inj c h
  have hh : 1 ≤ Tile.Construction.Probe.Word.val c.fields.ds := by
    rw [height_val]
    show 1 ≤ receiverHeight _
    rw [receiverHeight_eq]
    exact Tile.Construction.Intake.OwnIntakeRet.height_pos _
  have hC : (c.C : ℤ) + 2 = Lz code.tiles.length := by
    show ((receiverC code.tiles.length : ℕ) : ℤ) + 2 = _
    rw [receiverC_eq]
    unfold Tile.Construction.Chain.RetentionHome.Lz
    exact_mod_cast Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hm : (Tile.Construction.Probe.Word.val c.fields.ds : ℤ) = hz code.tiles.length := by
    rw [height_val]
    show ((receiverHeight code.tiles.length : ℕ) : ℤ) = _
    rw [receiverHeight_eq]
    rfl
  apply Tile.Construction.Intake.ProbeTailApexWriteSeparation.complete_off_apex c.C c.M c.fields.ds
      c.fields.probe_length hh k pl hpl
  rw [hq, apexLocal_eq code.tiles.length _ _ _ hC hm]

theorem ne_claim (c : ReceiverContext code) (r : ReceiverRole hcode hseed c) (hi : IsIntake r)
    (hnc : ¬IsClaim r) :
    r.move.1 ≠ (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 := by
  intro hmove
  obtain ⟨u, hu, hp⟩ := Tile.Construction.Intake.Bands.intake_band c r hi hnc
  rw [Tile.Construction.Intake.Bands.claim_at, hp] at hmove
  exact Tile.Construction.Intake.Bands.centre_not_band (opp c.side) u hu
    (Tile.Construction.Intake.Bands.at_inj _ _ hmove).symm

/-! ## 6. No repeated site -/

/-- The Q6SER chronology on a delivered word has no repeated position. -/
theorem word_nodup {C M : ℕ} (T : System 3 String)
    (I : Tile.Construction.Prefix.ReaderChainJoin.DeliveredInput C M)
    (u : Position 3) :
    ((Tile.Construction.Passes.Lift.SemanticWord.word T u .head I.word).map
        System.Placement.position).Nodup := by
  obtain ⟨b, w, hbw⟩ : ∃ b w, I.word = b :: w := by
    have hl : I.word.length = C + 2 := I.full_length
    cases h : I.word with
    | nil => rw [h] at hl; simp at hl
    | cons b w => exact ⟨b, w, rfl⟩
  have hshape : ∀ t ∈ Tile.Construction.Prefix.PrefixReader.q6serDriver.stations
      Tile.Construction.Prefix.Q6serGen.qInitial (b :: w),
      (Tile.Construction.Prefix.Station.stationPiece true
          (Tile.Construction.Prefix.Q6serGen.sourceState t.1) t.2.1).map Prod.fst =
        Tile.Construction.Prefix.Q6serGen.qgeom (Tile.Construction.Prefix.Q6serGen.qgeoOf t.1
            t.2.1) := by
    intro t ht
    rw [← hbw] at ht
    exact Tile.Construction.Passes.Lift.SemanticDeliveredGeometry.delivered_station_positions I.d0
        I.d1 I.mark
      I.counter0 I.fields I.body I.ds I.fields_length t ht
  have hp := Tile.Construction.Passes.Lift.SemanticSchedule.pass_eq_word T
    (u - Tile.Construction.Prefix.PrefixReader.q6serDriver.origin w.length)
        Tile.Construction.Prefix.Q6serGen.qInitial b w
  rw [sub_add_cancel] at hp
  rw [hbw, show Tile.Construction.Passes.Lift.SemanticWord.word T u .head (b :: w) =
      Tile.Construction.Passes.Lift.SemanticSchedule.pass T
          (u - Tile.Construction.Prefix.PrefixReader.q6serDriver.origin w.length)
        Tile.Construction.Prefix.Q6serGen.qInitial (b :: w) from hp.symm,
    Tile.Construction.Passes.Lift.SemanticSchedule.pass_positions T refP5 _ _ _ hshape]
  exact (Tile.Construction.Passes.Lift.SemanticSchedule.follow_pass_nodup refP5
    (Tile.Construction.Prefix.Q6serGen.stock.portIndex
        (N := Tile.Construction.Prefix.Q6serGen.labelCount))
        Tile.Construction.Prefix.PrefixReader.q6serDriver
    Tile.Construction.Prefix.PrefixReader.q6serNodupObligations
        Tile.Construction.Prefix.Q6serGen.qInitial (b :: w)).map
      (Position.translate_injective _)

theorem q6Roles_move (c : ReceiverContext code) :
    (q6Roles hcode hseed c).map ReceiverRole.move =
      (List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col) := by
  unfold q6Roles
  rw [List.map_flatMap]
  congr 1
  funext col
  exact map_get_comp (c.q6Moves col)
    (fun i => (ReceiverRole.q6 col i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl)

theorem q6_nodup (c : ReceiverContext code) :
    ((q6Roles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  have h1 : (q6Roles hcode hseed c).map (fun r => r.move.1) =
      ((List.finRange c.original.bits.length).flatMap (fun col => c.q6Moves col)).map Prod.fst := by
    rw [← q6Roles_move, List.map_map]
    rfl
  rw [h1, Tile.Construction.Intake.Chain.q6_flat (hcode := hcode) (hseed := hseed) c, List.map_map]
  have h2 : (Prod.fst ∘ Tile.Construction.Intake.Chain.frame (hcode := hcode) (hseed := hseed) c) =
      c.place ∘ System.Placement.position := rfl
  rw [h2, ← List.map_map]
  refine List.Nodup.map (fun _ _ h => place_inj c h) ?_
  rw [c.word_eq]
  exact word_nodup _ c.fields _

theorem p5_nodup (c : ReceiverContext code) :
    ((p5Roles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  have h1 : (p5Roles hcode hseed c).map (fun r => r.move.1) =
      ((p5Roles hcode hseed c).map ReceiverRole.move).map Prod.fst := by
    rw [List.map_map]
    rfl
  rw [h1, p5_move, List.map_map]
  have h2 : (Prod.fst ∘ laneMove hcode hseed c) = c.place ∘ System.Placement.position := rfl
  rw [h2, ← List.map_map, Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _ refP5]
  refine List.Nodup.map (fun _ _ h => place_inj c h) ?_
  exact Tile.Construction.Passes.Lift.WholeSchedule.completeSchedule_positions_nodup refP5
      refP5_glue c.C c.M c.fields.ds
    c.fields.digits_nonempty c.fields.probe_length

theorem apex_nodup (c : ReceiverContext code) :
    ((apexRoles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  unfold apexRoles
  rw [List.map_map]
  refine List.Nodup.map (fun k l h => ?_) (List.nodup_finRange 55)
  change (ReceiverRole.apex k : ReceiverRole hcode hseed c).move.1 =
    (ReceiverRole.apex l : ReceiverRole hcode hseed c).move.1 at h
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane,
      Tile.Construction.Intake.OwnIntakeRet.apex_lane] at h
  have hq := place_inj c h
  apply Tile.Construction.Intake.Functional.apex_index_inj
  have hk2 : Tile.Construction.Intake.TailConcrete.apexOff k 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  have hl2 : Tile.Construction.Intake.TailConcrete.apexOff l 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  have h0 := congrFun hq 0
  have h1 := congrFun hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1
  funext i
  fin_cases i
  · show Tile.Construction.Intake.TailConcrete.apexOff k 0 =
      Tile.Construction.Intake.TailConcrete.apexOff l 0
    omega
  · show Tile.Construction.Intake.TailConcrete.apexOff k 1 =
      Tile.Construction.Intake.TailConcrete.apexOff l 1
    omega
  · show Tile.Construction.Intake.TailConcrete.apexOff k 2 =
      Tile.Construction.Intake.TailConcrete.apexOff l 2
    rw [hk2, hl2]

/-- **The sites of `I(c)` are pairwise distinct.** -/
theorem sites_nodup (c : ReceiverContext code) :
    ((intakeRoles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  have hin : ∀ r ∈ p5Roles hcode hseed c, IsIntake r := fun r hr =>
    Tile.Construction.Intake.Bands.isIntake_of_mem c r (by
      rw [intakeRoles_eq]
      exact List.mem_append_right _ (List.mem_append_left _ hr))
  rw [intakeRoles_eq]
  simp only [List.map_append]
  refine List.nodup_append.mpr ⟨q6_nodup c, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨p5_nodup c, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨apex_nodup c, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      unfold apexRoles at hr
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
      exact Tile.Construction.Intake.Functional.apex_ne_claim c k
    · intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      rw [← List.map_append] at hb
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp hr' with hr' | hr'
      · unfold apexRoles at hr'
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr'
        exact p5_ne_apex c hr k
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact ne_claim c r (hin r hr) (p5_not_claim hr)
  · intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [← List.map_append, ← List.map_append] at hb
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact q6_ne_p5 c hr hr'
    · obtain ⟨column, index, rfl⟩ := mem_q6Roles hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · unfold apexRoles at hr'
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr'
        exact Tile.Construction.Intake.Functional.q6_ne_apex c column index k
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact Tile.Construction.Intake.Functional.q6_ne_claim c column index

/-- Two intake roles at one site are the same role. -/
theorem role_eq_of_site (c : ReceiverContext code) {r r' : ReceiverRole hcode hseed c}
    (hr : r ∈ intakeRoles hcode hseed c) (hr' : r' ∈ intakeRoles hcode hseed c)
    (h : r.move.1 = r'.move.1) : r = r' :=
  List.inj_on_of_nodup_map (sites_nodup c) hr hr' h

/-- **`IntakeFunctional`**: one prescribed tile per intake site. -/
theorem intakeFunctional : IntakeFunctional code hcode hseed := by
  intro _ _ _ _ _ _ _ c _ _ _ _ _ r hr r' hr' h
  rw [role_eq_of_site c hr hr' h]

end

#print axioms Tile.Construction.Intake.Sites.p5_move
#print axioms Tile.Construction.Intake.Sites.q6_ne_p5
#print axioms Tile.Construction.Intake.Sites.p5_ne_apex
#print axioms Tile.Construction.Intake.Sites.sites_nodup
#print axioms Tile.Construction.Intake.Sites.role_eq_of_site
#print axioms Tile.Construction.Intake.Sites.intakeFunctional

end Tile.Construction.Intake.Sites
