/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.EntryAncestry
import Tile.Construction.Passes.Cbp.MaterialStep
import Tile.Construction.Chain.EntryCover
import Tile.Construction.Intake.Sites
import Tile.Construction.Probe.RowProducers
import Tile.Construction.Probe.LedgerChainSeparation
import Tile.Construction.Probe.TailSchedule

/-!
# Every PROBE-row entry need has an actual earlier receiver writer

`EntryRecipeCover`, receiver stage `.probe row`.  The needs are the literal occupied cut
`(rowDriverS …).cutOccupied` of the row (`Tile.Construction.Passes.Cbp.Adm0.receiverNeeds`).

* Row `k + 1`: the structural driver simulates the numeric one cell for cell
  (`Tile.Construction.Probe.TailSim.rowSim`, `DriverCellSim.cutOccupied_eq`), every numeric occupied
  need is a cell of numeric row `k` or its reset
  (`Tile.Construction.Probe.RowProducers.successor_occupied_has_producer`), and the structural
  schedules have the numeric cells (`Tile.Construction.Probe.TailSchedule.rowSchedule_positions`,
  `Tile.Construction.Probe.TailSim.resetScheduleAtS_positions`): the writer is an actual PROBE role
  of row `k` or RESET role of row `k` of the same context.
* Row `0`: every occupied need is an input read guard or a CHAIN cell
  (`Tile.Construction.Probe.LedgerChainSeparation.first_occupied_initial_or_written`); the read
  guards are cells of the actual Q6SER schedule on the delivered word
  (`Tile.Construction.Prefix.ReaderChainMaterial.delivered_occ_covered`, the DRP-stop alternative
  excluded by its height), i.e. Q6 roles of the same context
  (`Tile.Construction.Chain.Q6ChainGeometry.q6_positions`); the CHAIN cells are CHAIN roles
  (`Tile.Construction.Probe.TailSim.walkMovesS_pos`).

The writer is registered strictly before the entry by receiver PathAnc
(`Tile.Construction.Tower.EntryAncestry.entry_receiver_seen`): every such role precedes the PROBE
role in the receiver source order.  No geometry, writer or registration premise is added.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.EntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Tower.EntryAncestry (RBefore rPhase entry_receiver_seen)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ### Source roles from schedule cells -/

/-- A cell of the numeric PROBE row schedule is the site of an actual PROBE role. -/
theorem probe_role_of_numeric (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (point : Position 3)
    (hp : point ∈ ((Tile.Construction.Probe.RowFrame.rowDriver ctx.C ctx.M ctx.fields.ds
        row.val).passSchedule
      Tile.Construction.Native.ProbeTailLawU.refP5 Tile.Construction.Prefix.Q6serGen.pInitial
        (true :: Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)).map
            (·.position)) :
    ∃ i : Fin (ctx.probeMoves hcode hseed row).length,
      ((ctx.probeMoves hcode hseed row).get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSchedule.rowSchedule_positions (simulator code hcode hseed)
      Tile.Construction.Native.ProbeTailLawU.refP5
    ctx.side] at hp
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp hp
  have hm : (ctx.place pl.position, pl.tile) ∈ ctx.probeMoves hcode hseed row := by
    unfold ReceiverContext.probeMoves
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

/-- A cell of the numeric reset schedule of a row is the site of an actual RESET role. -/
theorem reset_role_of_numeric (ctx : ReceiverContext code) (row : Fin ctx.height)
    (point : Position 3)
    (hp : point ∈ (Tile.Construction.Probe.RowLedger.resetScheduleAt
        Tile.Construction.Native.ProbeTailLawU.refP5
      (Tile.Construction.Probe.RowFrame.rowOffset ctx.C ctx.M ctx.fields.ds row.val)
      (Tile.Construction.Probe.RowFrame.rowParity row.val)
      (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val).length).map (·.position)) :
    ∃ i : Fin (ctx.resetMoves hcode hseed row).length,
      ((ctx.resetMoves hcode hseed row).get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSim.resetScheduleAtS_positions (simulator code hcode hseed)
      Tile.Construction.Native.ProbeTailLawU.refP5 _
    ctx.side] at hp
  obtain ⟨pl, hpl, hpos⟩ := List.mem_map.mp hp
  have hm : (ctx.place pl.position, pl.tile) ∈ ctx.resetMoves hcode hseed row := by
    unfold ReceiverContext.resetMoves
    exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

/-- A cell of the numeric CHAIN walk is the site of an actual CHAIN role. -/
theorem chain_role_of_walk (ctx : ReceiverContext code) (point : Position 3)
    (h : point ∈ (Tile.Construction.Chain.Chain.walkMoves ctx.C ctx.M).map Prod.fst) :
    ∃ i : Fin ctx.chainMoves.length, (ctx.chainMoves.get i).1 = ctx.place point := by
  rw [← Tile.Construction.Probe.TailSim.walkMovesS_pos ctx.side] at h
  obtain ⟨mv, hmv, hpos⟩ := List.mem_map.mp h
  have hm : (ctx.place mv.1, mv.2) ∈ ctx.chainMoves := by
    unfold ReceiverContext.chainMoves
    exact List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  exact ⟨i, by rw [hi, hpos]⟩

include hcode hseed in
/-- A placement of the actual Q6SER schedule on the delivered word is the site of an actual
Q6 role of the same context. -/
theorem q6_role_of_delivered (ctx : ReceiverContext code) (point : Position 3)
    (pl : Tile.Construction.Native.ProbeTailLawU.refP5.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ReaderChainMaterial.qSchedule
        Tile.Construction.Native.ProbeTailLawU.refP5 ctx.C ctx.fields.word)
    (hpos : pl.position = point) :
    ∃ (col : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves col).length),
      ((ctx.q6Moves col).get i).1 = ctx.place point := by
  have hmem : ctx.place point ∈
      ((Tile.Construction.Prefix.ReaderChainMaterial.qSchedule
          Tile.Construction.Native.ProbeTailLawU.refP5 ctx.C ctx.original.bits).map
        System.Placement.position).map ctx.place := by
    refine List.mem_map.mpr ⟨point, List.mem_map.mpr ⟨pl, ?_, hpos⟩, rfl⟩
    rw [ctx.word_eq]
    exact hpl
  rw [← Tile.Construction.Chain.Q6ChainGeometry.q6_positions (hcode := hcode) (hseed := hseed) ctx]
      at hmem
  obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hmem
  obtain ⟨col, -, hcol⟩ := List.mem_flatMap.mp hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hcol
  exact ⟨col, i, by rw [hi]; exact hm1⟩

/-- An input read guard of row zero is not the inherited DRP stop (heights `17, 19` vs `8`). -/
theorem readCell_ne_drp (C M : ℕ) (ds : List Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Probe.LedgerChainSeparation.initialReadCells C M ds) :
    q ≠ Tile.Construction.Prefix.ReaderChainMaterial.drpStop := by
  obtain ⟨t, -, hq⟩ := Tile.Construction.Passes.Declared.mem_listUnion.mp hq
  rw [Finset.mem_singleton] at hq
  subst hq
  intro h
  have h1 := congrFun h 1
  cases hb : t.2.1 <;>
    simp [hb, Position.translate_apply, Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Probe.Probe.probeDriver, Tile.Construction.Probe.RowFrame.rowOffset,
          Tile.Construction.Prefix.Q6serGen.readGuard,
      Tile.Construction.Prefix.ReaderChainMaterial.drpStop,
          Tile.Checker.TreeStock.pos] at h1 <;> omega

/-! ### Static writer classification of the PROBE cut -/

/-- Every occupied need of PROBE row `k + 1` is a cell of an actual PROBE role of row `k` or
an actual RESET role of row `k`. -/
theorem probe_succ_point (ctx : ReceiverContext code) (row : Fin (ctx.height+1)) (k : Nat)
    (hk : row.val = k+1) (point : Position 3)
    (hp : point ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS ctx.side ctx.C ctx.M
        ctx.fields.ds row.val).cutOccupied
      Tile.Construction.Prefix.ProbeState.State.head true
          (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)) :
    (∃ i : Fin (ctx.probeMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).length,
      ((ctx.probeMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).get i).1 = ctx.place point) ∨
    (∃ i : Fin (ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).length,
      ((ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).get i).1 =
        ctx.place point) := by
  have hds : ctx.fields.ds ≠ [] := ctx.fields.digits_nonempty
  have hkv : k < Tile.Construction.Probe.Word.val ctx.fields.ds := by
    rw [Tile.Construction.Intake.Sites.height_val]
    have := row.isLt
    omega
  rw [hk] at hp
  have hq : point ∈ (Tile.Construction.Probe.RowFrame.rowDriver ctx.C ctx.M ctx.fields.ds
      (k+1)).cutOccupied
      Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
          ctx.fields.ds (k+1)) := by
    exact Eq.mp (congrArg (fun X => point ∈ X)
      ((Tile.Construction.Probe.TailSim.rowSim ctx.side ctx.C ctx.M ctx.fields.ds
          (k+1)).cutOccupied_eq
        Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
            ctx.fields.ds (k+1)))) hp
  rcases Finset.mem_union.mp (Tile.Construction.Probe.RowProducers.successor_occupied_has_producer
      Tile.Construction.Native.ProbeTailLawU.refP5
      ctx.C ctx.M ctx.fields.ds hds k hkv hq) with h | h
  · left
    simp only [Tile.Construction.Probe.RowLedger.probeEffect,
        Tile.Construction.Passes.Driver.Driver.passCells, List.mem_toFinset] at h
    exact probe_role_of_numeric ctx ⟨k, by have := row.isLt; omega⟩ point h
  · right
    simp only [Tile.Construction.Probe.RowLedger.resetEffectAt,
        Tile.Construction.Probe.RowLedger.scheduleEffect,
      List.mem_toFinset] at h
    exact reset_role_of_numeric ctx ⟨k, by have := row.isLt; omega⟩ point h

include hcode hseed in
/-- Every occupied need of PROBE row `0` is a cell of an actual Q6 role or CHAIN role. -/
theorem probe_zero_point (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (hrow : row.val = 0) (point : Position 3)
    (hp : point ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS ctx.side ctx.C ctx.M
        ctx.fields.ds row.val).cutOccupied
      Tile.Construction.Prefix.ProbeState.State.head true
          (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)) :
    (∃ (col : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves col).length),
      ((ctx.q6Moves col).get i).1 = ctx.place point) ∨
    (∃ i : Fin ctx.chainMoves.length, (ctx.chainMoves.get i).1 = ctx.place point) := by
  rw [hrow] at hp
  have hq : point ∈ (Tile.Construction.Probe.RowFrame.rowDriver ctx.C ctx.M ctx.fields.ds
      0).cutOccupied
      Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
          ctx.fields.ds 0) := by
    exact Eq.mp (congrArg (fun X => point ∈ X)
      ((Tile.Construction.Probe.TailSim.rowSim ctx.side ctx.C ctx.M ctx.fields.ds 0).cutOccupied_eq
        Tile.Construction.Prefix.Q6serGen.pInitial true (Tile.Construction.Probe.RowFrame.probeTail
            ctx.fields.ds 0))) hp
  rcases Tile.Construction.Probe.LedgerChainSeparation.first_occupied_initial_or_written ctx.C ctx.M
      ctx.fields.ds
      ctx.fields.probe_length point hq with hr | hw
  · left
    have hinit : point ∈ Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial.initialOccNeed
        ctx.C ctx.M ctx.fields.ds :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hr)
    rcases Tile.Construction.Prefix.ReaderChainMaterial.delivered_occ_covered
        Tile.Construction.Native.ProbeTailLawU.refP5 ctx.C ctx.M
        ctx.fields.d0 ctx.fields.d1 ctx.fields.mark ctx.fields.counter0
        ctx.fields.fields ctx.fields.body ctx.fields.ds ctx.fields.fields_length
        ctx.fields.full_length ctx.fields.probe_length point hinit with hd | ⟨pl, hpl, hpos⟩
    · exact (readCell_ne_drp _ _ _ _ hr hd).elim
    · exact q6_role_of_delivered (hcode := hcode) (hseed := hseed) ctx point pl hpl hpos
  · right
    simp only [Tile.Construction.Chain.ProbeCut.chainEffect, List.mem_toFinset] at hw
    exact chain_role_of_walk ctx point hw

/-! ### The PROBE family cover -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A permitted earlier receiver role at the need site is an actual recipe whose writer is
registered strictly before the entry. -/
theorem receiver_cover_of_before {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (R : ReceiverRole hcode hseed ctx)
    (hreg : reg.source = .receiver ctx R) (phase : ReceiverPhase ctx) (need : Need)
    (R' : ReceiverRole hcode hseed ctx) (hallowed : receiverWriter phase R')
    (hbefore : RBefore R' R) (hsite : R'.move.1 = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx phase) need) := by
  obtain ⟨a, ha, hs⟩ := entry_receiver_seen T c hc reg hedge R hreg R' hbefore
  exact ⟨{ recipe := .receiver ctx phase need R' hallowed hsite
           writer := fun s hs' => by
             change some (AuthSource.receiver ctx R') = some s at hs'
             cases hs'
             exact ⟨a, ha, hs⟩
           auxiliary := fun s hs' => by
             change s ∈ ([] : List (AuthSource code hcode hseed)) at hs'
             simp only [List.not_mem_nil] at hs' }⟩

/-- **Every PROBE-row need of an actual PROBE registration has an actual source recipe**,
with the unchanged need index. -/
theorem probe_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (row : Fin (ctx.height+1))
    (index : Fin (ctx.probeMoves hcode hseed row).length)
    (hreg : reg.source = .receiver ctx (.probe row index))
    (i : Fin (needs hcode hseed (.receiver ctx (.probe row))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx (.probe row))
      ((needs hcode hseed (.receiver ctx (.probe row))).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx (.probe row))) i
  generalize (needs hcode hseed (.receiver ctx (.probe row))).get i = need at member ⊢
  have listed : need ∈ ((Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS ctx.side ctx.C ctx.M
      ctx.fields.ds
      row.val).cutOccupied Tile.Construction.Prefix.ProbeState.State.head true
        (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val)).toList.map
          (fun point => (⟨.cut, ctx.place point⟩ : Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp listed
  have hp := Finset.mem_toList.mp hpoint
  rcases Nat.eq_zero_or_pos row.val with h0 | hpos
  · rcases probe_zero_point (hcode := hcode) (hseed := hseed) ctx row h0 point hp with ⟨col, j, hj⟩ | ⟨j, hj⟩
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.q6 col j)
        (show row.val = 0 from h0) (Or.inl (by simp only [rPhase]; omega)) hj
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.chain j)
        (show row.val = 0 from h0) (Or.inl (by simp only [rPhase]; omega)) hj
  · obtain ⟨k, hk⟩ : ∃ k, row.val = k + 1 := ⟨row.val - 1, by omega⟩
    rcases probe_succ_point ctx row k hk point hp with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.probe _ j)
        (show k + 1 = row.val by omega) (Or.inl (by simp only [rPhase]; omega)) hj
    · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.reset _ j)
        (show k + 1 = row.val by omega) (Or.inl (by simp only [rPhase]; omega)) hj

end

#check @probe_entry_cover
#print axioms probe_role_of_numeric
#print axioms reset_role_of_numeric
#print axioms chain_role_of_walk
#print axioms q6_role_of_delivered
#print axioms readCell_ne_drp
#print axioms probe_succ_point
#print axioms probe_zero_point
#print axioms receiver_cover_of_before
#print axioms probe_entry_cover

end Tile.Construction.Probe.EntryCover
