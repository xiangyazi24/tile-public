/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarResetEntryCover
import Tile.Section4.Round3.R5StarOwnIntakeRet
import Tile.Section4.Round3.RetCutProducerJoin

/-!
# Every RET entry need has an actual earlier receiver writer

`EntryRecipeCover`, receiver stage `.ret`.  The needs are the literal RET blockers
`PassDriverReturn.blockers (M+1) h` in the RET frame, which is the receiver lane translated by
`retBase` (`R5StarReceiverCube.retLane_eq_retFrame_at`).  Their writers
(`RetCutProducerJoin`, M3 receiver cut table):

* the claim cell: the actual claim role (`R5StarOwnIntakeRet.claim_lane`);
* `saNext` at the A anchors `a_i`, `i ≤ M`: the PROBE6 guide of station `M+1-i` of the last
  PROBE row `h` (`ProbeGuideProducer.probe_guide_mem`);
* `caCell` at `a_0`: the first head mark `(-1,25,4)` of RESET row `h-1`;
* `sbNext` at the B anchors `b_g`, `g < h`: the second head mark `(-1,21,-1)` of RESET row `g`
  (`PassDriverProbeReset.writes_mem`);
* `cbCell`: the BACKWRITE of the actual Q6SER schedule on the delivered word
  (`Q6serChainMaterial.delivered_cb_hit`).

All writers precede RET in the receiver source order, so receiver PathAnc registers them.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarRetEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarEntryAncestry (RBefore rPhase)
open R5StarProbeEntryCover R5StarResetEntryCover
open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] R5StarConstruction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The RET frame is the receiver lane translated by `retBase`. -/
theorem retFrame_place (ctx : ReceiverContext code) (p : Position 3) :
    (ctx.retFrame hcode hseed).ρ p = ctx.place (Position.translate
      (Q6serRetFrame.retBase (R5PayloadScale.r5C code.tiles.length)
        (R5PayloadScale.r5M code.tiles.length)) p) := by
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    R5StarReceiverCube.receiverM_eq, R5StarReceiverCube.receiverHeight_eq]
  rw [R5StarReceiverCube.context_centre_at,
    ← R5StarReceiverCube.retLane_eq_retFrame_at code.tiles.length
      (R5StarReceiverCube.hC_r5 code.tiles.length) rfl]
  rfl

theorem ctxC (ctx : ReceiverContext code) :
    ctx.C = R5PayloadScale.r5C code.tiles.length := by
  simp only [ReceiverContext.C, R5StarReceiverCube.receiverC_eq]

theorem ctxM (ctx : ReceiverContext code) :
    ctx.M = R5PayloadScale.r5M code.tiles.length := by
  simp only [ReceiverContext.M, R5StarReceiverCube.receiverM_eq]

theorem ctxH (ctx : ReceiverContext code) :
    ctx.height = ScaleR5.heightR5 code.tiles.length := by
  simp only [ReceiverContext.height, R5StarReceiverCube.receiverHeight_eq]

theorem tailLen (ctx : ReceiverContext code) (k : ℕ) :
    (ProbeRowFrame.probeTail ctx.fields.ds k).length = ctx.M + 1 :=
  ProbeRowFrame.tail_length_of_coupling ctx.M ctx.fields.ds ctx.fields.probe_length k

/-- A head-mark cell `c` of the reset of row `k` is the site of an actual RESET role. -/
theorem reset_mark_role (ctx : ReceiverContext code) (row : Fin ctx.height)
    (c : PassDriverChain.Cell)
    (hc : c ∈ (Q6serGen.resetHead (ProbeRowFrame.rowParity row.val)).map
      PassDriverChain.Entry.cell) :
    ∃ i : Fin (ctx.resetMoves hcode hseed row).length,
      ((ctx.resetMoves hcode hseed row).get i).1 = ctx.place
        (Position.translate (ProbeRowFrame.rowOffset ctx.C ctx.M ctx.fields.ds row.val)
          (PassDriverChain.cp (-((ProbeRowFrame.probeTail ctx.fields.ds row.val).length : ℤ)) c)) := by
  obtain ⟨pl, hpl, hpos⟩ := ProbeRowProducers.reset_head_cell_mem P5LawU.refP5
    (ProbeRowFrame.rowParity row.val) (ProbeRowFrame.probeTail ctx.fields.ds row.val).length c hc
  apply reset_role_of_numeric ctx row
  refine List.mem_map.mpr ⟨⟨Position.translate
    (ProbeRowFrame.rowOffset ctx.C ctx.M ctx.fields.ds row.val) pl.position, pl.tile⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
  · show Position.translate _ pl.position = _
    rw [hpos]

/-- **Static RET writer classification.** Every RET blocker site is the cell of an actual
receiver role permitted to write a RET need, of an earlier receiver phase. -/
theorem ret_point (ctx : ReceiverContext code) (cell : ℤ × ℤ × ℤ)
    (hcell : cell ∈ PassDriverReturn.blockers ctx.retWidth ctx.height) :
    ∃ R : ReceiverRole hcode hseed ctx, receiverWriter .ret R ∧
      rPhase R < 2 * ctx.height + 5 ∧
      R.move.1 = (ctx.retFrame hcode hseed).ρ (pos cell.1 cell.2.1 cell.2.2) := by
  rw [retFrame_place]
  have hC := ctxC ctx
  have hM := ctxM ctx
  have hH := ctxH ctx
  have hL := R5StarReceiverCube.hC_r5 code.tiles.length
  have hpos1 := R5StarOwnIntakeRet.height_pos code.tiles.length
  unfold PassDriverReturn.blockers PassDriverReturn.blockersA PassDriverReturn.blockersB at hcell
  simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    PassDriverReturn.mem_famA, PassDriverReturn.mem_famB] at hcell
  rcases hcell with (hclaim | ⟨i, hi, t, rfl, rfl⟩ | hca) | ⟨g, hg, t, rfl, rfl⟩ | hcb
  · -- the claim
    subst hclaim
    refine ⟨.claim, trivial, by simp only [rPhase]; omega, ?_⟩
    rw [R5StarOwnIntakeRet.claim_lane]
    congr 1
    funext a
    fin_cases a <;>
      simp [Q6serRetFrame.retBase, PassDriverReturn.addCell, PassDriverReturn.aAnchor,
        PassDriverReturnGenerated.claimEntry, PassDriverReturnGenerated.Entry.cell,
        ReceiverContext.retWidth, RetentionR5Home.hz, Position.translate_apply, pos,
        PassDriverReturnGenerated.cellPos, hM, hH] <;> omega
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
      simp [Q6serRetFrame.retBase, PassDriverReturn.addCell, PassDriverReturn.aAnchor,
        PassDriverReturn.saNext, ProbeRowFrame.rowOffset, Position.translate_apply, pos,
        PassDriverReturnGenerated.cellPos, hT, hC, hM] <;> omega
  · -- caCell at `a_0`: the first head mark of RESET row `h-1`
    subst hca
    obtain ⟨h', hh'⟩ : ∃ h', ctx.height = h' + 1 := ⟨ctx.height - 1, by omega⟩
    obtain ⟨k, hk⟩ := reset_mark_role (hcode := hcode) (hseed := hseed) ctx
      ⟨h', by omega⟩ (-1, 25, 4) (PassDriverProbeReset.writes_mem _).2.2.1
    refine ⟨.reset _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx h'
    funext a
    fin_cases a <;>
      simp [Q6serRetFrame.retBase, PassDriverReturn.addCell, PassDriverReturn.aAnchor,
        PassDriverReturn.caCell, ProbeRowFrame.rowOffset, Position.translate_apply, pos,
        PassDriverReturnGenerated.cellPos, PassDriverChain.cp, PassDriverChain.cellPos,
        PassDriverChain.addCell, PassDriverChain.col, hT, hC, hM, hh'] <;> omega
  · -- sbNext at `b_g`: the second head mark of RESET row `g`
    obtain ⟨k, hk⟩ := reset_mark_role (hcode := hcode) (hseed := hseed) ctx
      ⟨g, hg⟩ (-1, 21, -1) (PassDriverProbeReset.writes_mem _).2.2.2
    refine ⟨.reset _ k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    have hT := tailLen ctx g
    funext a
    fin_cases a <;>
      simp [Q6serRetFrame.retBase, PassDriverReturn.addCell, PassDriverReturn.bAnchor,
        PassDriverReturn.sbNext, ProbeRowFrame.rowOffset, Position.translate_apply, pos,
        PassDriverReturnGenerated.cellPos, PassDriverChain.cp, PassDriverChain.cellPos,
        PassDriverChain.addCell, PassDriverChain.col, hT, hC, hM] <;> omega
  · -- cbCell: the Q6SER BACKWRITE
    subst hcb
    obtain ⟨pl, hpl, hpos⟩ := Q6serChainMaterial.delivered_cb_hit P5LawU.refP5 ctx.C ctx.M
      ctx.fields.d0 ctx.fields.d1 ctx.fields.mark ctx.fields.counter0 ctx.fields.fields
      ctx.fields.body ctx.fields.ds ctx.fields.fields_length ctx.fields.probe_length
    obtain ⟨col, k, hk⟩ := q6_role_of_delivered (hcode := hcode) (hseed := hseed) ctx _ pl hpl hpos
    refine ⟨.q6 col k, trivial, by simp only [rPhase]; omega, ?_⟩
    refine hk.trans (congrArg ctx.place ?_)
    rw [Q6serChainMaterial.cbPos, hC, hM]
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
  have listed : need ∈ (PassDriverReturn.blockers ctx.retWidth ctx.height).map
      (fun cell => (⟨.cut, (ctx.retFrame hcode hseed).ρ (pos cell.1 cell.2.1 cell.2.2)⟩ : Need)) := by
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

end Tile.Section4.Round3.R5StarRetEntryCover
