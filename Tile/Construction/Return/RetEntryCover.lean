/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Reset.EntryCover
import Tile.Construction.Intake.OwnIntakeRet
import Tile.Construction.Return.RetCutProducerJoin

/-!
# Every RET entry need has an actual earlier receiver writer

`EntryRecipeCover`, receiver stage `.ret`.  The needs are the literal RET blockers
`Tile.Construction.Return.WinnerReturnForced.blockers (M+1) h` in the RET frame, which is the
receiver lane translated by `retBase`
(`Tile.Construction.Intake.ReceiverCube.retLane_eq_retFrame_at`).  Their writers
(`Tile.Construction.Return.RetCutProducerJoin`, M3 receiver cut table):

* the claim cell: the actual claim role (`Tile.Construction.Intake.OwnIntakeRet.claim_lane`);
* `saNext` at the A anchors `a_i`, `i ≤ M`: the PROBE6 guide of station `M+1-i` of the last
  PROBE row `h` (`Tile.Construction.Probe.GuideProducer.probe_guide_mem`);
* `caCell` at `a_0`: the first head mark `(-1,25,4)` of RESET row `h-1`;
* `sbNext` at the B anchors `b_g`, `g < h`: the second head mark `(-1,21,-1)` of RESET row `g`
  (`Tile.Construction.Probe.Reset.writes_mem`);
* `cbCell`: the BACKWRITE of the actual Q6SER schedule on the delivered word
  (`Tile.Construction.Prefix.ReaderChainMaterial.delivered_cb_hit`).

All writers precede RET in the receiver source order, so receiver PathAnc registers them.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Passes.Cbp.MaterialStep
open Tile.Construction.Tower.EntryAncestry (RBefore rPhase)
open Tile.Construction.Probe.EntryCover Tile.Construction.Reset.EntryCover
open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The RET frame is the receiver lane translated by `retBase`. -/
theorem retFrame_place (ctx : ReceiverContext code) (p : Position 3) :
    (ctx.retFrame hcode hseed).ρ p = ctx.place (Position.translate
      (Tile.Construction.Prefix.ReaderRetFrame.retBase (Tile.Construction.Model.PayloadScale.r5C
          code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)) p) := by
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq,
        Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
  rw [Tile.Construction.Intake.ReceiverCube.context_centre_at,
    ← Tile.Construction.Intake.ReceiverCube.retLane_eq_retFrame_at code.tiles.length
      (Tile.Construction.Intake.ReceiverCube.hC_r5 code.tiles.length) rfl]
  rfl

theorem ctxC (ctx : ReceiverContext code) :
    ctx.C = Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
  simp only [ReceiverContext.C, Tile.Construction.Intake.ReceiverCube.receiverC_eq]

theorem ctxM (ctx : ReceiverContext code) :
    ctx.M = Tile.Construction.Model.PayloadScale.r5M code.tiles.length := by
  simp only [ReceiverContext.M, Tile.Construction.Intake.ReceiverCube.receiverM_eq]

theorem ctxH (ctx : ReceiverContext code) :
    ctx.height = Tile.Construction.Model.Scale.heightR5 code.tiles.length := by
  simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]

theorem tailLen (ctx : ReceiverContext code) (k : ℕ) :
    (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds k).length = ctx.M + 1 :=
  Tile.Construction.Probe.RowFrame.tail_length_of_coupling ctx.M ctx.fields.ds
      ctx.fields.probe_length k

/-- A head-mark cell `c` of the reset of row `k` is the site of an actual RESET role. -/
theorem reset_mark_role (ctx : ReceiverContext code) (row : Fin ctx.height)
    (c : Tile.Construction.Chain.Chain.Cell)
    (hc : c ∈ (Tile.Construction.Prefix.Q6serGen.resetHead
        (Tile.Construction.Probe.RowFrame.rowParity row.val)).map
      Tile.Construction.Chain.Chain.Entry.cell) :
    ∃ i : Fin (ctx.resetMoves hcode hseed row).length,
      ((ctx.resetMoves hcode hseed row).get i).1 = ctx.place
        (Position.translate (Tile.Construction.Probe.RowFrame.rowOffset ctx.C ctx.M ctx.fields.ds
            row.val)
          (Tile.Construction.Chain.Chain.cp (-((Tile.Construction.Probe.RowFrame.probeTail
              ctx.fields.ds row.val).length : ℤ)) c)) := by
  obtain ⟨pl, hpl, hpos⟩ := Tile.Construction.Probe.RowProducers.reset_head_cell_mem
      Tile.Construction.Native.ProbeTailLawU.refP5
    (Tile.Construction.Probe.RowFrame.rowParity row.val)
        (Tile.Construction.Probe.RowFrame.probeTail ctx.fields.ds row.val).length c hc
  apply reset_role_of_numeric ctx row
  refine List.mem_map.mpr ⟨⟨Position.translate
    (Tile.Construction.Probe.RowFrame.rowOffset ctx.C ctx.M ctx.fields.ds row.val) pl.position,
        pl.tile⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  · show Position.translate _ pl.position = _
    rw [hpos]

/-- **Static RET writer classification.** Every RET blocker site is the cell of an actual
receiver role permitted to write a RET need, of an earlier receiver phase. -/
theorem ret_point (ctx : ReceiverContext code) (cell : ℤ × ℤ × ℤ)
    (hcell : cell ∈ Tile.Construction.Return.WinnerReturnForced.blockers ctx.retWidth ctx.height) :
    ∃ R : ReceiverRole hcode hseed ctx, receiverWriter .ret R ∧
      rPhase R < 2 * ctx.height + 5 ∧
      R.move.1 = (ctx.retFrame hcode hseed).ρ (pos cell.1 cell.2.1 cell.2.2) := by
  rw [retFrame_place]
  have hC := ctxC ctx
  have hM := ctxM ctx
  have hH := ctxH ctx
  have hL := Tile.Construction.Intake.ReceiverCube.hC_r5 code.tiles.length
  have hpos1 := Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  unfold Tile.Construction.Return.WinnerReturnForced.blockers
      Tile.Construction.Return.WinnerReturnForced.blockersA
      Tile.Construction.Return.WinnerReturnForced.blockersB at hcell
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    Tile.Construction.Return.WinnerReturnForced.mem_famA,
        Tile.Construction.Return.WinnerReturnForced.mem_famB] at hcell
  rcases hcell with (hclaim | ⟨i, hi, t, rfl, rfl⟩ | hca) | ⟨g, hg, t, rfl, rfl⟩ | hcb
  · -- the claim
    subst hclaim
    refine ⟨.claim, trivial, by simp only [rPhase]; omega, ?_⟩
    rw [Tile.Construction.Intake.OwnIntakeRet.claim_lane]
    congr 1
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
        Tile.Construction.Return.Generated.claimEntry,
            Tile.Construction.Return.Generated.Entry.cell,
        ReceiverContext.retWidth, Tile.Construction.Chain.RetentionHome.hz,
            Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, hM, hH] <;> omega
  · -- the guides of the last PROBE row
    have hiM : i < ctx.M + 1 := hi
    obtain ⟨j, hj⟩ : ∃ j, j + i = ctx.M + 1 := ⟨ctx.M + 1 - i, by omega⟩
    have h := row_template_hit ctx.C ctx.M ctx.fields.ds ctx.height (pos 31 8 6) (guide_base _)
      j (by rw [tailLen]; omega)
    obtain ⟨k, hk⟩ := probe_role_of_numeric (hcode := hcode) (hseed := hseed) ctx
      ⟨ctx.height, Nat.lt_succ_self _⟩ _ h
    refine ⟨.probe _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx ctx.height
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
        Tile.Construction.Return.WinnerReturnForced.saNext,
            Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, hT, hC, hM] <;> omega
  · -- caCell at `a_0`: the first head mark of RESET row `h-1`
    subst hca
    obtain ⟨h', hh'⟩ : ∃ h', ctx.height = h' + 1 := ⟨ctx.height - 1, by omega⟩
    obtain ⟨k, hk⟩ := reset_mark_role (hcode := hcode) (hseed := hseed) ctx
      ⟨h', by omega⟩ (-1, 25, 4) (Tile.Construction.Probe.Reset.writes_mem _).2.2.1
    refine ⟨.reset _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx h'
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
        Tile.Construction.Return.WinnerReturnForced.caCell,
            Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, Tile.Construction.Chain.Chain.cp,
            Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.addCell, Tile.Construction.Chain.Chain.col, hT, hC, hM,
            hh'] <;> omega
  · -- sbNext at `b_g`: the second head mark of RESET row `g`
    obtain ⟨k, hk⟩ := reset_mark_role (hcode := hcode) (hseed := hseed) ctx
      ⟨g, hg⟩ (-1, 21, -1) (Tile.Construction.Probe.Reset.writes_mem _).2.2.2
    refine ⟨.reset _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx g
    funext a
    fin_cases a <;>
      simp [Tile.Construction.Prefix.ReaderRetFrame.retBase,
          Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.bAnchor,
        Tile.Construction.Return.WinnerReturnForced.sbNext,
            Tile.Construction.Probe.RowFrame.rowOffset, Position.translate_apply, pos,
        Tile.Construction.Return.Generated.cellPos, Tile.Construction.Chain.Chain.cp,
            Tile.Construction.Chain.Chain.cellPos,
        Tile.Construction.Chain.Chain.addCell, Tile.Construction.Chain.Chain.col, hT, hC,
            hM] <;> omega
  · -- cbCell: the Q6SER BACKWRITE
    subst hcb
    obtain ⟨pl, hpl, hpos⟩ := Tile.Construction.Prefix.ReaderChainMaterial.delivered_cb_hit
        Tile.Construction.Native.ProbeTailLawU.refP5 ctx.C ctx.M
      ctx.fields.d0 ctx.fields.d1 ctx.fields.mark ctx.fields.counter0 ctx.fields.fields
      ctx.fields.body ctx.fields.ds ctx.fields.fields_length ctx.fields.probe_length
    obtain ⟨col, k, hk⟩ := q6_role_of_delivered (hcode := hcode) (hseed := hseed) ctx _ pl hpl hpos
    refine ⟨.q6 col k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    rw [Tile.Construction.Prefix.ReaderChainMaterial.cbPos, hC, hM]
    rfl

/-! ### The RET family cover -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Every RET need of an actual RET registration has an actual source recipe**, with the
unchanged need index. -/
theorem ret_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (index : Fin (ctx.retMoves hcode hseed).length)
    (hreg : reg.source = .receiver ctx (.ret index))
    (i : Fin (needs hcode hseed (.receiver ctx .ret)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx .ret)
      ((needs hcode hseed (.receiver ctx .ret)).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx .ret)) i
  generalize (needs hcode hseed (.receiver ctx .ret)).get i = need at member ⊢
  have listed : need ∈ (Tile.Construction.Return.WinnerReturnForced.blockers ctx.retWidth
      ctx.height).map
      (fun cell => (⟨.cut, (ctx.retFrame hcode hseed).ρ (pos cell.1 cell.2.1 cell.2.2)⟩ :
                      Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp listed
  obtain ⟨R, hallowed, hphase, hsite⟩ := ret_point (hcode := hcode) (hseed := hseed) ctx cell hcell
  exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ R hallowed
    (Or.inl (by simp only [rPhase] at hphase ⊢; omega)) hsite

end

#check @ret_entry_cover
#print axioms retFrame_place
#print axioms reset_mark_role
#print axioms ret_point
#print axioms ret_entry_cover

end Tile.Construction.Return.RetEntryCover
