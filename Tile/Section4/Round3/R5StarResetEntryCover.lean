/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarProbeEntryCover

/-!
# Every RESET-row entry need has an actual earlier receiver writer

`EntryRecipeCover`, receiver stage `.reset row`.  The needs are the literal sites
`R5StarAdm0.resetSites`: the fork `(31,1,0)` of the row, the guide `(31,8,6)` of every station
and the inherited head stop `(-1,8,4)` at the first station, all in the row frame.

* fork and guides: every PROBE6 station template contains them (`pfork_mem`,
  `ProbeGuideProducer.probe_guide_mem`), so the actual PROBE row of the same index writes them
  (`ProbeGuideProducer.passSchedule_hits`);
* head stop of row `k + 1`: the first head mark of RESET row `k`
  (`ProbeRowProducers.next_reset_headGuard_mem`);
* head stop of row `0`: a cell of the actual Q6SER schedule on the delivered word
  (`Q6serChainMaterial.delivered_occ_covered`, the DRP-stop alternative excluded by height).

The writers are registered earlier by receiver PathAnc (`R5StarEntryAncestry`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarResetEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep
open R5StarEntryAncestry (RBefore rPhase)
open R5StarProbeEntryCover
open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ### Row-frame arithmetic -/

theorem probe_origin_eq (p : Q6serGen.Parity) (j : ℕ) :
    (PassDriverProbe.probeDriver p).origin j = pos (-32 * (j : ℤ)) 0 0 := by
  funext a
  rw [PassDriver.Driver.origin_apply]
  fin_cases a <;> simp [PassDriverProbe.probeDriver, pos] <;> ring

theorem row_hit_pos (C M : ℕ) (ds : List Bool) (k j : ℕ) (c0 : Position 3) :
    Position.translate ((ProbeRowFrame.rowDriver C M ds k).origin j)
        (Position.translate (ProbeRowFrame.rowOffset C M ds k) c0) =
      Position.translate (ProbeRowFrame.rowOffset C M ds k)
        (Position.translate (pos (-32 * (j : ℤ)) 0 0) c0) := by
  rw [ProbeRowFrame.rowDriver_origin, probe_origin_eq]
  funext a
  simp only [Position.translate_apply]
  ring

/-- A cell of every PROBE6 template, in the row frame, is written at every station of the
actual numeric row. -/
theorem row_template_hit (C M : ℕ) (ds : List Bool) (k : ℕ) (c0 : Position 3)
    (hbase : ∀ s b, c0 ∈ ((PassDriverProbe.probeDriver (ProbeRowFrame.rowParity k)).template
      s b).map Prod.fst)
    (j : ℕ) (hj : j ≤ (ProbeRowFrame.probeTail ds k).length) :
    Position.translate (ProbeRowFrame.rowOffset C M ds k)
        (Position.translate (pos (-32 * (j : ℤ)) 0 0) c0) ∈
      ((ProbeRowFrame.rowDriver C M ds k).passSchedule P5LawU.refP5 Q6serGen.pInitial
        (true :: ProbeRowFrame.probeTail ds k)).map (·.position) := by
  have hc : ∀ s b, Position.translate (ProbeRowFrame.rowOffset C M ds k) c0 ∈
      ((ProbeRowFrame.rowDriver C M ds k).template s b).map Prod.fst := by
    intro s b
    obtain ⟨m, hm, hmc⟩ := List.mem_map.mp (hbase s b)
    refine List.mem_map.mpr
      ⟨Tile.Checker.FiniteSingletonTrace.translateMove (ProbeRowFrame.rowOffset C M ds k) m,
        ?_, ?_⟩
    · show _ ∈ ((PassDriverProbe.probeDriver (ProbeRowFrame.rowParity k)).template s b).map
        (Tile.Checker.FiniteSingletonTrace.translateMove (ProbeRowFrame.rowOffset C M ds k))
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    · show Position.translate _ m.1 = _
      rw [hmc]
  obtain ⟨pl, hpl, hpos⟩ := ProbeGuideProducer.passSchedule_hits
    (ProbeRowFrame.rowDriver C M ds k) P5LawU.refP5 _ hc
    (true :: ProbeRowFrame.probeTail ds k) Q6serGen.pInitial j
    (by simp only [List.length_cons]; omega)
  rw [← row_hit_pos]
  exact List.mem_map.mpr ⟨pl, hpl, hpos⟩

theorem fork_base (p : Q6serGen.Parity) (s : Q6serGen.PState) (b : Bool) :
    pos 31 1 0 ∈ ((PassDriverProbe.probeDriver p).template s b).map Prod.fst := by
  show pos 31 1 0 ∈ (PassDriverProbe.localMoves p s b).map Prod.fst
  rw [PassDriverProbe.localMoves_fst]
  exact Q6serGen.pfork_mem p s b

theorem guide_base (p : Q6serGen.Parity) (s : Q6serGen.PState) (b : Bool) :
    pos 31 8 6 ∈ ((PassDriverProbe.probeDriver p).template s b).map Prod.fst :=
  ProbeGuideProducer.probe_guide_mem p s b

/-- The head guard of row zero is not the inherited DRP stop (height `25` vs `8`). -/
theorem headGuard_ne_drp (C M : ℕ) (ds : List Bool) :
    ProbeRowsAllCuts.resetHeadGuard C M ds 0 ≠ Q6serChainMaterial.drpStop := by
  intro h
  have h1 := congrFun h 1
  simp [ProbeRowsAllCuts.resetHeadGuard, Position.translate_apply,
    PassDriver.Driver.origin_apply, PassDriverProbe.probeDriver, ProbeRowFrame.rowOffset,
    Q6serChainMaterial.drpStop, pos] at h1

/-! ### The static classification of the RESET sites -/

/-- Every RESET-row site is written by an actual PROBE role of the same row, an actual RESET
role of the preceding row, or (row `0`, head stop) an actual Q6 role. -/
theorem reset_point (ctx : ReceiverContext code) (row : Fin ctx.height) (q : Position 3)
    (hq : q ∈ resetSites ctx row) :
    (∃ i : Fin (ctx.probeMoves hcode hseed ⟨row.val, by have := row.isLt; omega⟩).length,
      ((ctx.probeMoves hcode hseed ⟨row.val, by have := row.isLt; omega⟩).get i).1 = q) ∨
    (∃ (k : Nat) (hk : row.val = k + 1)
      (i : Fin (ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).length),
      ((ctx.resetMoves hcode hseed ⟨k, by have := row.isLt; omega⟩).get i).1 = q) ∨
    (row.val = 0 ∧ ∃ (col : Fin ctx.original.bits.length) (i : Fin (ctx.q6Moves col).length),
      ((ctx.q6Moves col).get i).1 = q) := by
  have hrow : row.val < ctx.height + 1 := by have := row.isLt; omega
  unfold resetSites at hq
  obtain ⟨point, hpoint, rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton, List.not_mem_nil, or_false] at hpoint
  rcases hpoint with (hfork | ⟨column, hcol, rfl⟩) | hhead
  · left
    subst hfork
    have h := row_template_hit ctx.C ctx.M ctx.fields.ds row.val (pos 31 1 0)
      (fork_base _) 0 (Nat.zero_le _)
    have e : Position.translate (pos (-32 * ((0 : ℕ) : ℤ)) 0 0) (pos 31 1 0) = pos 31 1 0 := by
      funext a
      fin_cases a <;> simp [Position.translate_apply, pos]
    rw [e] at h
    exact probe_role_of_numeric ctx ⟨row.val, hrow⟩ _ h
  · left
    obtain ⟨col, hcl, rfl⟩ : ∃ col : ℕ,
        col ≤ (ProbeRowFrame.probeTail ctx.fields.ds row.val).length ∧ column = (col : ℤ) := by
      simpa using hcol
    exact probe_role_of_numeric ctx ⟨row.val, hrow⟩ _
      (row_template_hit ctx.C ctx.M ctx.fields.ds row.val (pos 31 8 6) (guide_base _) col
        (by omega))
  · subst hhead
    rcases Nat.eq_zero_or_pos row.val with h0 | hpos
    · right; right
      refine ⟨h0, ?_⟩
      have hg : ProbeRowsAllCuts.resetHeadGuard ctx.C ctx.M ctx.fields.ds 0 ∈
          P5DiagnosticInitialMaterial.initialOccNeed ctx.C ctx.M ctx.fields.ds :=
        Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rcases Q6serChainMaterial.delivered_occ_covered P5LawU.refP5 ctx.C ctx.M
          ctx.fields.d0 ctx.fields.d1 ctx.fields.mark ctx.fields.counter0
          ctx.fields.fields ctx.fields.body ctx.fields.ds ctx.fields.fields_length
          ctx.fields.full_length ctx.fields.probe_length _ hg with hd | ⟨pl, hpl, hpos⟩
      · exact (headGuard_ne_drp _ _ _ hd).elim
      · obtain ⟨col, i, hi⟩ := q6_role_of_delivered (hcode := hcode) (hseed := hseed)
          ctx _ pl hpl hpos
        refine ⟨col, i, hi.trans (congrArg ctx.place ?_)⟩
        rw [h0, ProbeRowsAllCuts.resetHeadGuard, probe_origin_eq]
    · right; left
      obtain ⟨k, hk⟩ : ∃ k, row.val = k + 1 := ⟨row.val - 1, by omega⟩
      refine ⟨k, hk, ?_⟩
      have hmem := ProbeRowProducers.next_reset_headGuard_mem P5LawU.refP5 ctx.C ctx.M
        ctx.fields.ds k
      simp only [ProbeRowLedger.resetEffectAt, ProbeRowLedger.scheduleEffect,
        List.mem_toFinset] at hmem
      obtain ⟨i, hi⟩ := reset_role_of_numeric (hcode := hcode) (hseed := hseed) ctx
        ⟨k, by have := row.isLt; omega⟩ _ hmem
      refine ⟨i, hi.trans (congrArg ctx.place ?_)⟩
      rw [probe_origin_eq, hk]

/-! ### The RESET family cover -/

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Every RESET-row need of an actual RESET registration has an actual source recipe**,
with the unchanged need index. -/
theorem reset_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (ctx : ReceiverContext code) (row : Fin ctx.height)
    (index : Fin (ctx.resetMoves hcode hseed row).length)
    (hreg : reg.source = .receiver ctx (.reset row index))
    (i : Fin (needs hcode hseed (.receiver ctx (.reset row))).length) :
    Nonempty (SourceCover (prevOf T c hc) (.receiver ctx (.reset row))
      ((needs hcode hseed (.receiver ctx (.reset row))).get i)) := by
  have member := List.get_mem (needs hcode hseed (.receiver ctx (.reset row))) i
  generalize (needs hcode hseed (.receiver ctx (.reset row))).get i = need at member ⊢
  have listed : need ∈ (resetSites ctx row).map (fun point => (⟨.cut, point⟩ : Need)) := by
    simpa only [needs, receiverNeeds] using member
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp listed
  rcases reset_point (hcode := hcode) (hseed := hseed) ctx row q hq with
    ⟨j, hj⟩ | ⟨k, hk, j, hj⟩ | ⟨h0, col, j, hj⟩
  · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.probe _ j)
      (show row.val = row.val from rfl) (Or.inl (by simp only [rPhase]; omega)) hj
  · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.reset _ j)
      (show k + 1 = row.val by omega) (Or.inl (by simp only [rPhase]; omega)) hj
  · exact receiver_cover_of_before T c hc reg hedge ctx _ hreg _ _ (.q6 col j)
      (show row.val = 0 from h0) (Or.inl (by simp only [rPhase]; omega)) hj

end

#check @reset_entry_cover
#print axioms probe_origin_eq
#print axioms row_hit_pos
#print axioms row_template_hit
#print axioms headGuard_ne_drp
#print axioms reset_point
#print axioms reset_entry_cover

end Tile.Section4.Round3.R5StarResetEntryCover
