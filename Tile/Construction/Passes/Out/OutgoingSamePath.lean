/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryPrefixStock
import Tile.Construction.Arm.Parents
import Tile.Construction.Passes.Out.Word
import Tile.Construction.Dispatch.RootPhysicalFields

/-! # Same-path identity of the outgoing arm (AMB-P item C, M3 §7.3)

Every outgoing occurrence `z` of the source sender `x` that satisfies `O[ρ,bay]` for a
registered dispatch root `ρ` of `x`
(`Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch`), on the chosen bay,
is a move of the arm of the source selection, hence of
`Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork`, provided the bay is productive (an
OUT exit exists; on the bond bay this is `Tile.Construction.Intake.ProductiveOut.outExit_of_bond`).

* `fr_mod`, `at_s`: `At` depends on the side index `s` only modulo `4`;
* `fr_inj`: the pass index of a leg frame is determined by the frame;
* `no_skip`: the arm iteration leaves a leg only after its last pass;
* `visit`: the iteration visits a pass at every `At` index (at the same frame);
* `piece_mem_pass`: every piece of an `At` pass is a piece (same moves) of every other `At`
  context of the same index (OUT rows by the deterministic OUT scan, keys by functionality,
  word metadata irrelevant);
* **`outgoing_mem_arm`**, **`outgoing_mem_pre`**, **`registered_outgoing_mem_pre`**. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingSamePath
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame
  SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt len tdnOff)
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)
open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)
open Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.Construction.Arm.Passes

/-! ## 1. Frames -/

theorem fr_mod {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' : ℕ} (h : s % 4 = s' % 4) (idx i : ℕ) :
    fr n ρ bay s idx i = fr n ρ bay s' idx i := by
  unfold fr legFrame
  congr 1
  · funext k
    simp only [Tile.Construction.Chain.RetentionHome.place, Tile.Construction.Model.Scale.rot, h]
  · ext
    simp only
    omega

theorem clause_s {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' idx i : ℕ} {ctx : RunContext}
    {f : NativeFrame} (h : s % 4 = s' % 4) :
    ∀ g, Clause n ρ bay s idx i ctx f g → Clause n ρ bay s' idx i ctx f g := by
  intro g hc
  cases g <;> simp only [Clause] at hc ⊢ <;> simpa only [fr_mod h] using hc

theorem at_s {n : ℕ} {ρ : Root} {bay : Fin 3} {s s' idx i : ℕ} {ctx : RunContext}
    {f : NativeFrame} (h : s % 4 = s' % 4) (hA : At n ρ bay s idx i ctx f) :
    At n ρ bay s' idx i ctx f :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, clause_s h _ hA.2.2.2.2⟩

/-- `At` fixes the frame (DELAY: entry frame and generation). -/
theorem at_frame_eq {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ}
    {ctx : RunContext} {f : NativeFrame} (hA : At n ρ bay s idx i ctx f) :
    f = fr n ρ bay s idx i := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run, hctx, hf, hF, hg, -, -, -⟩ := hcl
    obtain ⟨-, hdz, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s (legAt n bay idx)
            0 := by
      rw [hF]; unfold fr; simp
    rw [hf, Tile.Construction.Passes.Out.OutgoingFrames.delay_frame n run hF0 hdz, hg]
    rfl

theorem rot_injective (s : ℕ) : Function.Injective
    (fun u : Tile.Construction.Model.Scale.Pt => Tile.Construction.Model.Scale.rot u s) := by
  intro u v he
  have hv := congrArg Tile.Construction.Chain.RetentionHome.vec he
  simp only at hv
  rw [Tile.Construction.Passes.Out.OutgoingFrames.vec_rot,
      Tile.Construction.Passes.Out.OutgoingFrames.vec_rot] at hv
  have hw := QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow (s % 4)) hv
  have hp := congrArg Tile.Construction.Passes.Out.OutgoingFrames.ptOf hw
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  simpa [Tile.Construction.Passes.Out.OutgoingFrames.ptOf,
      Tile.Construction.Chain.RetentionHome.vec] using hp

/-- **The frame determines the pass** of a leg. -/
theorem fr_inj {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx a b : ℕ}
    (he : fr n ρ bay s idx a = fr n ρ bay s idx b) : a = b := by
  have h1 := congrArg NativeFrame.origin he
  simp only [fr, legFrame] at h1
  have h2 : ∀ k, Tile.Construction.Chain.RetentionHome.vec
      (Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (a : ℤ) (0, 0, 0)) s) k =
      Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Model.Scale.rot
          ((legAt n bay idx).place (b : ℤ) (0, 0, 0)) s) k := by
    intro k
    have := congrFun h1 k
    simp only [Tile.Construction.Chain.RetentionHome.place] at this
    simpa using this
  have h3 : Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (a : ℤ) (0, 0, 0)) s =
      Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (b : ℤ) (0, 0, 0)) s := by
    have hp := congrArg Tile.Construction.Passes.Out.OutgoingFrames.ptOf (funext h2)
    generalize Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (a : ℤ) (0, 0, 0)) s =
        p at hp
    generalize Tile.Construction.Model.Scale.rot ((legAt n bay idx).place (b : ℤ) (0, 0, 0)) s =
        q at hp
    rcases p with ⟨px, py, pz⟩
    rcases q with ⟨qx, qy, qz⟩
    simpa [Tile.Construction.Passes.Out.OutgoingFrames.ptOf,
        Tile.Construction.Chain.RetentionHome.vec] using hp
  have h4 := rot_injective s h3
  simp only [Tile.Construction.Chain.RetentionHome.Leg.place] at h4
  simp only [Prod.mk.injEq, add_right_inj] at h4
  have h5 := rot_injective _ (Prod.ext h4.1 (Prod.ext h4.2.1 h4.2.2))
  simp only [Prod.mk.injEq, add_zero, add_right_inj] at h5
  have h6 := h5.2.1
  omega

/-! ## 2. The last pass of a leg -/

section Iter
variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

/-- The pass index of a standard leg is at most its last pass. -/
theorem at_le_hi {idx i : ℕ} {ctx : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) (hd : ∀ j, segAt bay idx ≠ .dly j) :
    (i : ℤ) ≤ (legAt n bay idx).hi := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg).2.1, hcl.1]; simp
  | lift =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg).2.1]
    rcases hcl.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  | trv j =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg).2.1]
    exact_mod_cast hcl.2.1
  | dly j => exact absurd hseg (hd j)
  | tdm j =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg).1]
    obtain ⟨-, h3, -⟩ := hcl
    omega
  | tdn =>
    rw [hseg] at hcl
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg).2.1]
    obtain ⟨-, h3, -⟩ := hcl
    omega

theorem travelReceiver_frame (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (fr0 : NativeFrame) {c : RunContext}
        {f' : NativeFrame}
    (h : travelReceiver w p key fr0 = .outgoing c f') : f' = fr0 := by
  unfold travelReceiver at h
  split at h <;> simp only [HandoffTarget.outgoing.injEq] at h <;> exact h.2.symm

/-- On a standard leg every outgoing handoff advances the frame by the leg step. -/
theorem handoff_frame {idx i : ℕ} {P : SourcePiece} {f f' : NativeFrame} {ctx' : RunContext}
    (hA : At n ρ bay s idx i P.context f) (hd : ∀ j, segAt bay idx ≠ .dly j)
    (h : P.handoff f = some (.outgoing ctx' f')) :
    f' = f.shift (Tile.Checker.TreeStock.pos 0 17 (legAt n bay idx).dz) := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  cases P with
  | bterm w side odd ex =>
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    have hseg : segAt bay idx = .out := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [← h.2, (Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg).2.2]
  | lift1 w p key live =>
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    have hseg : segAt bay idx = .lift := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [← h.2, (Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg).2.2]
  | copy w p pass mode =>
    have hseg : segAt bay idx = .lift := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg).2.2]
    simp only [SourcePiece.handoff] at h
    split_ifs at h <;> simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h <;>
      exact h.2.symm
  | travelRoute w p mode key live =>
    have hseg : ∃ j, segAt bay idx = .trv j := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    obtain ⟨j, hseg⟩ := hseg
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg).2.2]
    simp only [SourcePiece.handoff, Option.some.injEq] at h
    exact travelReceiver_frame _ _ _ _ h
  | tdmRoute w pass mode p =>
    have hseg : ∃ j, segAt bay idx = .tdm j := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    obtain ⟨j, hseg⟩ := hseg
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg).2]
    simp only [SourcePiece.handoff] at h
    split_ifs at h <;> simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h <;>
      exact h.2.symm
  | tdnRoute w pass p =>
    have hseg : segAt bay idx = .tdn := by
      cases hs : segAt bay idx <;> rw [hs] at hcl <;> simp_all [Clause, SourcePiece.context]
    rw [(Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg).2.2]
    simp only [SourcePiece.handoff] at h
    split_ifs at h
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      exact h.2.symm
    · simp at h
  | delayIdle run ph key =>
    exfalso
    cases hs : segAt bay idx with
    | dly j => exact hd j hs
    | _ => rw [hs] at hcl; simp_all [Clause, SourcePiece.context]
  | delayTail run dep cont =>
    exfalso
    cases hs : segAt bay idx with
    | dly j => exact hd j hs
    | _ => rw [hs] at hcl; simp_all [Clause, SourcePiece.context]
  | delayNew run dep =>
    exfalso
    cases hs : segAt bay idx with
    | dly j => exact hd j hs
    | _ => rw [hs] at hcl; simp_all [Clause, SourcePiece.context]
  | _ => simp [SourcePiece.handoff] at h

/-- **No skip**: a handoff to the next leg leaves the current leg at its last pass. -/
theorem no_skip {idx i i' : ℕ} {P : SourcePiece} {f f1 f' : NativeFrame} {ctx1 ctx' : RunContext}
    (hA : At n ρ bay s idx i P.context f) (h : P.handoff f = some (.outgoing ctx1 f1))
    (hB : At n ρ bay s (idx + 1) 0 ctx1 f1) (hC : At n ρ bay s idx i' ctx' f') : i' ≤ i := by
  by_cases hd : ∀ j, segAt bay idx ≠ .dly j
  · have hf1 := handoff_frame hA hd h
    have hf := at_frame_eq hA
    have hf1' := at_frame_eq hB
    have hhi := at_le_hi hA hd
    have hhi' := at_le_hi hC hd
    have hm : (legAt n bay idx).hi = (((legAt n bay idx).hi.toNat : ℕ) : ℤ) := by omega
    have hseam := seam' n ρ bay s hB.1 hd hm rfl
    rw [fr_succ n ρ bay s idx _ rfl] at hseam
    have hstep := fr_succ n ρ bay s idx i (rfl : (legAt n bay idx).dz = _)
    rw [← hf, ← hf1, hf1', ← hseam] at hstep
    have := fr_inj hstep
    omega
  · push Not at hd
    obtain ⟨j, hseg⟩ := hd
    have hcl := hA.2.2.2.2
    rw [hseg] at hcl
    obtain ⟨run, hctx, -, -, hg, -, hw, hG⟩ := hcl
    have hcl' := hC.2.2.2.2
    rw [hseg] at hcl'
    obtain ⟨run', -, -, -, hg', -, hw', hG'⟩ := hcl'
    obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_dly bay hA.1 hseg
    have hcl1 := hB.2.2.2.2
    rw [hsegn] at hcl1
    obtain ⟨-, -, ⟨p1, hk1⟩, -⟩ := hcl1
    have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
      rw [hw]; exact stoppable_of_render _ _
    have hlast : Tile.Construction.Passes.Delay.Generation.lastGeneration run'.original.bits =
        Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
            rw [hw, hw']
    cases P with
    | delayIdle run0 ph key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk1
      simp at hk1
    | delayTail run0 dep cont =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      rw [← h.1] at hk1
      simp at hk1
    | delayNew run0 dep =>
      have hr : run0 = run := by
        simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
        exact hctx.2
      subst hr
      simp only [SourcePiece.handoff] at h
      split at h
      next phase b f0 hk =>
        by_contra hlt
        push Not at hlt
        have hgl : run0.generation < Tile.Construction.Passes.Delay.Generation.lastGeneration
            run0.original.bits := by
          rw [hg]; rw [hlast] at hG'; omega
        obtain ⟨ph, hk' | ⟨b', f', hk'⟩⟩ :=
          (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hgl
        · rw [← Tile.Construction.Passes.Delay.Generation.run_key_eq, hk] at hk'; cases hk'
        · rw [← Tile.Construction.Passes.Delay.Generation.run_key_eq, hk] at hk'; cases hk'
      next => simp at h
    | _ => simp [SourcePiece.context] at hctx <;> simp [SourcePiece.handoff] at h

theorem rank_lt_of_lt {B idx idx' i i' : ℕ} (h : idx < idx') (hi : i < B) :
    idx * B + i < idx' * B + i' := by
  have : (idx + 1) * B ≤ idx' * B := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  omega

theorem rank_le_imp {B idx idx' i i' : ℕ} (h : idx * B + i ≤ idx' * B + i') (hi' : i' < B) :
    idx ≤ idx' := by
  by_contra hc
  push Not at hc
  have := rank_lt_of_lt (i' := i) hc hi'
  omega

/-- **The iteration visits every `At` pass** at or after its start (at the same frame). -/
theorem visit (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) :
    ∀ (k : ℕ) {idx i : ℕ} {ctx : RunContext} {f : NativeFrame},
      At n ρ bay s idx i ctx f → (segAt bay idx = .out → OutLive ctx) →
      (len bay - idx) * passBound n - i ≤ k →
      ∀ {idx' i' : ℕ} {ctx' : RunContext} {f' : NativeFrame},
        At n ρ bay s idx' i' ctx' f' → idx * passBound n + i ≤ idx' * passBound n + i' →
        ∃ ctx'', At n ρ bay s idx' i' ctx'' f' ∧ (segAt bay idx' = .out → OutLive ctx'') ∧
          ∀ P ∈ passPieces ctx'', (P, f') ∈ armFrom k ctx f := by
  intro k
  induction k with
  | zero =>
      intro idx i ctx f hA _ hk
      exfalso
      have hi := at_lt hA
      have hidx := hA.1
      have h1 : passBound n ≤ (len bay - idx) * passBound n :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  | succ k ih =>
      intro idx i ctx f hA hout hk idx' i' ctx' f' hT hle
      have hi := at_lt hA
      have hi' := at_lt hT
      have hidx' := rank_le_imp hle hi'
      by_cases heq : idx = idx' ∧ i = i'
      · obtain ⟨rfl, rfl⟩ := heq
        have hff : f' = f := (at_frame_eq hT).trans (at_frame_eq hA).symm
        subst hff
        refine ⟨ctx, hA, hout, fun P hP => ?_⟩
        simp only [armFrom]
        exact List.mem_append_left _ (List.mem_map_of_mem hP)
      · have hcase : idx < idx' ∨ (idx = idx' ∧ i < i') := by
          rcases Nat.lt_or_eq_of_le hidx' with h | h
          · exact Or.inl h
          · subst h
            right; refine ⟨rfl, ?_⟩
            have : i ≠ i' := fun h => heq ⟨rfl, h⟩
            omega
        obtain ⟨P, hP, hlast⟩ := pass_last hcb hA hout
        have hPc := pass_context ctx (fun run hk => at_delay hA run hk) P (List.mem_of_getLast? hP)
        have hAP : At n ρ bay s idx i P.context f := by rw [hPc]; exact hA
        rcases hlast with ⟨ctx1, f1, hh⟩ | ⟨hsegt, h11, w, p, rfl⟩
        · obtain ⟨idx1, i1, hadv, hA1⟩ := adv_at hcb hAP hh
          have hout1 : segAt bay idx1 = .out → OutLive ctx1 := by
            intro hs
            obtain ⟨h0, h0'⟩ := at_out hA1 hs
            exfalso
            rcases hadv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · omega
            · omega
          have hidx := hA.1
          have hk' : (len bay - idx1) * passBound n - i1 ≤ k := by
            rcases hadv with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
              generalize (len bay - idx) * passBound n = M at hk ⊢
              omega
            · rw [h1, h2]
              have hm : (len bay - (idx + 1)) * passBound n + passBound n =
                  (len bay - idx) * passBound n := by
                rw [← Nat.succ_mul]; congr 1; omega
              generalize (len bay - (idx + 1)) * passBound n = M' at hm ⊢
              generalize (len bay - idx) * passBound n = M at hm hk
              omega
          have hle1 : idx1 * passBound n + i1 ≤ idx' * passBound n + i' := by
            have hi1 := at_lt hA1
            rcases hadv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hcase with h | ⟨rfl, h⟩
              · exact le_of_lt (rank_lt_of_lt h hi1)
              · omega
            · rcases hcase with h | ⟨rfl, h⟩
              · have : (idx + 1) * passBound n ≤ idx' * passBound n := Nat.mul_le_mul_right _ h
                omega
              · exact absurd (no_skip hAP hh hA1 hT) (by omega)
          obtain ⟨ctx'', h1, h2, h3⟩ := ih hA1 hout1 hk' hT hle1
          refine ⟨ctx'', h1, h2, fun Q hQ => ?_⟩
          rw [armFrom_go k hP hh]
          exact List.mem_append_right _ (h3 Q hQ)
        · exfalso
          have hl := (Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hA.1 hsegt).1
          have hidx'l := hT.1
          rcases hcase with h | ⟨rfl, h⟩
          · omega
          · have hcl := hT.2.2.2.2
            rw [hsegt] at hcl
            obtain ⟨-, h3, -⟩ := hcl
            omega

end Iter

/-! ## 3. Two `At` contexts of one pass have the same pieces -/

/-- **OUT rows are determined** by the word and column on an active word (the installed OUT
tables are deterministic on the active closure, `OutPrefixEffectFact`). -/
theorem out_row_eq {side : Fin 4} {odd : Bool} {W W' : List Bool} (hW : W = W')
    (hact : Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
        (Tile.Construction.Passes.Out.Word.outTable side odd).base.data 1 W)
    {c : Fin W.length} {c' : Fin W'.length} (hc : c.val = c'.val)
    (t : OutColumn side odd W c) (t' : OutColumn side odd W' c') : t.row = t'.row := by
  subst hW
  obtain rfl : c = c' := Fin.ext hc
  have M := Tile.Construction.Passes.Out.Word.outTable_machine side odd
  have hps := (Tile.Construction.Passes.Out.Word.outTable_fact side odd).path_scan
  have hrd := (Tile.Construction.Passes.Out.Word.outTable_fact side odd).row_det
  rw [Tile.Construction.Passes.Out.Word.outTable_start] at hps hrd
  have p1 := M.outputPath t.path
  have p2 := M.outputPath t'.path
  have h1 := hps _ _ _ p1
  have h2 := hps _ _ _ p2
  have hst : t.state = t'.state := (Prod.mk.inj (h1.symm.trans h2)).1
  have hsplit : W = W.take c.val ++ (W[c.val]'c.isLt :: W.drop (c.val + 1)) := by
    rw [← List.drop_eq_getElem_cons c.isLt, List.take_append_drop]
  have hact' := hact
  rw [hsplit, Tile.Construction.Passes.Out.PrefixEffect.activeRun_append, h1] at hact'
  have hk := hact'.2.1
  have hr1 := hrd _ _ _ p1 hk t.row (M.rows_eq ▸ t.row_mem) t.source_eq
  have hr2 := hrd _ _ _ p2 (hst ▸ hk) t'.row (M.rows_eq ▸ t'.row_mem) t'.source_eq
  have hb : t'.row.b = t.row.b := t'.read_eq.trans t.read_eq.symm
  rw [hb, ← hst] at hr2
  have hbp := (Prod.mk.inj (hr1.trans hr2.symm)).1
  exact (Tile.Construction.Select.Select.Data.row_eq_of_opts _
      (Tile.Construction.Arm.Parents.cbp_optsFun side odd)
    t.row t'.row t.row_mem t'.row_mem (by rw [t.source_eq, t'.source_eq, hst]) hb
    hbp.symm).symm

theorem parity_eq {p q : Tile.Construction.Passes.Delay.Control.Parity} (h : p.toBool = q.toBool) :
    p = q := by
  cases p <;> cases q <;> first | rfl | (simp [Tile.Construction.Passes.Delay.Control.Parity.toBool]
                                          at h)

/-- A non-DELAY piece is a piece (with the same moves) of every context with the same kind and
bits; OUT needs an exit of the target word and an active OUT scan. -/
theorem std_piece_mem {P : SourcePiece} {w w' : WordVersion} {k : RunKind}
    (hP : P.context = ⟨w, k⟩) (hbw : w.bits = w'.bits) (hk : ∀ run, k ≠ .delay run)
    (hout : ∀ side odd, k = .out side odd →
      Nonempty (OutExit w' side odd) ∧
        Tile.Construction.Passes.Out.PrefixEffect.ActiveRun
            (Tile.Construction.Passes.Out.Word.outTable side odd).base.data 1 w.bits)
    (j : Fin 4) : ∀ m ∈ P.moves j, ∃ Q ∈ passPieces ⟨w', k⟩, m ∈ Q.moves j := by
  classical
  obtain ⟨snd, anc, job, ver, bits⟩ := w
  obtain ⟨snd', anc', job', ver', bits'⟩ := w'
  simp only at hbw
  subst hbw
  intro m hm
  cases P with
  | outStation w0 side odd c trace =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨⟨ex⟩, hact⟩ := hout side odd rfl
    have hne : Nonempty (OutExit ⟨snd', anc', job', ver', bits⟩ side odd) := ⟨ex⟩
    refine ⟨.outStation ⟨snd', anc', job', ver', bits⟩ side odd c
      (outTrace (Classical.choice hne) c), ?_, ?_⟩
    · show _ ∈ outPieces _ side odd
      unfold outPieces
      rw [dif_pos hne]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
    · have hrow := out_row_eq (W := bits) rfl hact (c := c) (c' := c) rfl trace
        (outTrace (Classical.choice hne) c)
      simp only [SourcePiece.moves] at hm ⊢
      rw [← hrow]
      exact hm
  | outExtra w0 side odd ex0 =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨⟨ex⟩, -⟩ := hout side odd rfl
    have hne : Nonempty (OutExit ⟨snd', anc', job', ver', bits⟩ side odd) := ⟨ex⟩
    refine ⟨.outExtra ⟨snd', anc', job', ver', bits⟩ side odd (Classical.choice hne), ?_, ?_⟩
    · show _ ∈ outPieces _ side odd
      unfold outPieces
      rw [dif_pos hne]
      exact List.mem_append_right _ (List.mem_cons_self)
    · simp only [SourcePiece.moves] at hm ⊢
      rw [ex0.live] at hm
      rw [(Classical.choice hne).live]
      exact hm
  | bterm w0 side odd ex0 =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨⟨ex⟩, -⟩ := hout side odd rfl
    have hne : Nonempty (OutExit ⟨snd', anc', job', ver', bits⟩ side odd) := ⟨ex⟩
    refine ⟨.bterm ⟨snd', anc', job', ver', bits⟩ side odd (Classical.choice hne), ?_, hm⟩
    show _ ∈ outPieces _ side odd
    unfold outPieces
    rw [dif_pos hne]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | lift1 w0 p key live =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have h : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 (⟨snd', anc', job', ver', bits⟩ : WordVersion).bits) = some key :=
      ⟨key, live⟩
    have hkey : h.choose = key := Option.some.inj (h.choose_spec.symm.trans live)
    refine ⟨.lift1 ⟨snd', anc', job', ver', bits⟩ p h.choose h.choose_spec, ?_, ?_⟩
    · show _ ∈ liftPieces _ p
      unfold liftPieces
      rw [dif_pos h]
      exact List.mem_singleton_self _
    · simp only [SourcePiece.moves] at hm ⊢
      rw [hkey]
      exact hm
  | copy w0 p pass mode =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨.copy ⟨snd', anc', job', ver', bits⟩ p pass mode, List.mem_singleton_self _, hm⟩
  | travelStation w0 p mode c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    refine ⟨.travelStation ⟨snd', anc', job', ver', bits⟩ p mode c, ?_, hm⟩
    show _ ∈ travelPieces _ p mode
    unfold travelPieces
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | travelRoute w0 p mode key live =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    have h : ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode)
        (⟨snd', anc', job', ver', bits⟩ : WordVersion).bits) = some (.live key) := ⟨key, live⟩
    have hkey : h.choose = key := by
      have := h.choose_spec.symm.trans live
      simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] at this
      exact this
    refine ⟨.travelRoute ⟨snd', anc', job', ver', bits⟩ p mode h.choose h.choose_spec, ?_, ?_⟩
    · show _ ∈ travelPieces _ p mode
      unfold travelPieces
      rw [dif_pos h]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp only [SourcePiece.moves] at hm ⊢
      rw [hkey]
      exact hm
  | tdmStation w0 pass mode p c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    refine ⟨.tdmStation ⟨snd', anc', job', ver', bits⟩ pass mode p c, ?_, hm⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | tdmRoute w0 pass mode p =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨.tdmRoute ⟨snd', anc', job', ver', bits⟩ pass mode p,
      List.mem_append_right _ (List.mem_singleton_self _), hm⟩
  | tdnStation w0 pass p c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    refine ⟨.tdnStation ⟨snd', anc', job', ver', bits⟩ pass p c, ?_, hm⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | tdnRoute w0 pass p =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    exact ⟨.tdnRoute ⟨snd', anc', job', ver', bits⟩ pass p,
      List.mem_append_right _ (List.mem_singleton_self _), hm⟩
  | delayStation run c =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)
  | delayIdle run ph key =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)
  | delayNew run dep =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)
  | delayTail run dep cont =>
    simp only [SourcePiece.context, RunContext.mk.injEq] at hP
    exact absurd hP.2.symm (hk run)

/-- A DELAY piece is a piece (same moves) of every run with the same original bits, mode,
entry parity and generation. -/
theorem delay_piece_mem {P : SourcePiece} {run run' : DelayRun}
    (hP : P.context = ⟨run.word, .delay run⟩) (hb : run.original.bits = run'.original.bits)
    (hmo : run.mode = run'.mode) (hpar : run.entryParity = run'.entryParity)
    (hg : run.generation = run'.generation) (j : Fin 4) :
    ∀ m ∈ P.moves j, ∃ Q ∈ passPieces ⟨run'.word, .delay run'⟩, m ∈ Q.moves j := by
  obtain ⟨⟨snd, anc, job, ver, bits⟩, F, md, ep, g⟩ := run
  obtain ⟨⟨snd', anc', job', ver', bits'⟩, F', md', ep', g'⟩ := run'
  simp only at hb hmo hpar hg
  subst hb hmo hpar hg
  intro m hm
  cases P with
  | delayStation run0 c =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    refine ⟨.delayStation ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ c, ?_, hm⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange _, rfl⟩)
  | delayIdle run0 ph key =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    refine ⟨.delayIdle ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ ph key, ?_, hm⟩
    apply List.mem_append_right
    unfold delayEnd
    split
    next ph' h' =>
      have := key.symm.trans h'
      simp only [Tile.Construction.Passes.Delay.Control.DKey.idle.injEq] at this
      subst this
      exact List.mem_singleton_self _
    next ph' b' f' fin h' => have := key.symm.trans h'; cases this
    next h' => have := key.symm.trans h'; cases this
  | delayNew run0 dep =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    obtain ⟨ph, b, f0, fin, hk⟩ := dep
    refine ⟨.delayNew ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ ⟨ph, b, f0, fin, hk⟩, ?_, hm⟩
    apply List.mem_append_right
    unfold delayEnd
    split
    next ph' h' => have := hk.symm.trans h'; cases this
    next ph' b' f' fin' h' =>
      have := hk.symm.trans h'
      simp only [Tile.Construction.Passes.Delay.Control.DKey.deposit.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      exact List.mem_cons_self
    next h' => have := hk.symm.trans h'; cases this
  | delayTail run0 dep cont =>
    simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hP
    obtain ⟨-, rfl⟩ := hP
    obtain ⟨ph, b, f0, fin, hk⟩ := dep
    refine ⟨.delayTail ⟨⟨snd', anc', job', ver', bits⟩, F', md, ep, g⟩ ⟨ph, b, f0, fin, hk⟩ cont,
      ?_, hm⟩
    apply List.mem_append_right
    unfold delayEnd
    split
    next ph' h' => have := hk.symm.trans h'; cases this
    next ph' b' f' fin' h' =>
      have := hk.symm.trans h'
      simp only [Tile.Construction.Passes.Delay.Control.DKey.deposit.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      apply List.mem_cons_of_mem
      split_ifs with hc
      · exact List.mem_singleton_self _
      · exact absurd cont hc
    next h' => have := hk.symm.trans h'; cases this
  | _ => simp [SourcePiece.context] at hP

section Main
variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s : ℕ}

/-- Under `At`, a context of a standard leg is not a DELAY context. -/
theorem at_not_delay {idx i : ℕ} {ctx : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) (hd : ∀ j, segAt bay idx ≠ .dly j) :
    ∀ run, ctx.kind ≠ .delay run := by
  intro run hr
  have hcl := hA.2.2.2.2
  cases hs : segAt bay idx with
  | out => rw [hs] at hcl; rw [hcl.2.2.1] at hr; cases hr
  | lift =>
    rw [hs] at hcl
    rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
      rw [hp] at hr <;> cases hr
  | trv j => rw [hs] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hr; cases hr
  | dly j => exact hd j hs
  | tdm j => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hr; cases hr
  | tdn => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hr; cases hr

/-- Under `At`, an OUT context is the OUT pass of the root on the word `wOut`. -/
theorem at_out_kind {idx i : ℕ} {ctx : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) {side : Fin 4} {odd : Bool} (hk : ctx.kind = .out side odd) :
    segAt bay idx = .out ∧ side = ρ.side ∧ odd = !ρ.fanParity ∧ ctx.word.bits = wOut ρ bay := by
  have hcl := hA.2.2.2.2
  cases hs : segAt bay idx with
  | out =>
    rw [hs] at hcl
    rw [hcl.2.2.1] at hk
    simp only [RunKind.out.injEq] at hk
    exact ⟨rfl, hk.1.symm, hk.2.symm, hcl.2.2.2⟩
  | lift =>
    rw [hs] at hcl
    rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
      rw [hp] at hk <;> cases hk
  | trv j => rw [hs] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | dly j =>
    rw [hs] at hcl; obtain ⟨run, hctx, -⟩ := hcl; rw [hctx] at hk; cases hk
  | tdm j => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hs] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

/-- Two `At` contexts of one standard pass have the same kind and bits. -/
theorem std_kind_eq {idx i : ℕ} {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hA : At n ρ bay s idx i ctx f) (hB : At n ρ bay s idx i ctx' f')
    (hd : ∀ j, segAt bay idx ≠ .dly j) :
    ctx.kind = ctx'.kind ∧ ctx.word.bits = ctx'.word.bits := by
  obtain ⟨-, -, -, hbit, hcl⟩ := hA
  obtain ⟨-, -, -, hbit', hcl'⟩ := hB
  have hφ := hbit.trans hbit'.symm
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl hcl'
    exact ⟨hcl.2.2.1.trans hcl'.2.2.1.symm, hcl.2.2.2.trans hcl'.2.2.2.symm⟩
  | lift =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, hc⟩ := hcl
    obtain ⟨-, hc'⟩ := hcl'
    rcases hc with ⟨rfl, ⟨p, hk⟩, hb⟩ | ⟨rfl, ⟨p, hk⟩, hb⟩ | ⟨rfl, ⟨p, hk⟩, hb⟩ <;>
    rcases hc' with ⟨hi, ⟨p', hk'⟩, hb'⟩ | ⟨hi, ⟨p', hk'⟩, hb'⟩ | ⟨hi, ⟨p', hk'⟩, hb'⟩ <;>
    first
      | omega
      | (rw [hk, hk'] at hφ ⊢
         simp only [runBit] at hφ
         rw [parity_eq hφ]
         exact ⟨rfl, hb.trans hb'.symm⟩)
  | trv j =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, -, ⟨p, hk⟩, hb⟩ := hcl
    obtain ⟨-, -, ⟨p', hk'⟩, hb'⟩ := hcl'
    rw [hk, hk'] at hφ ⊢
    simp only [runBit] at hφ
    rw [parity_eq hφ]
    exact ⟨rfl, hb.trans hb'.symm⟩
  | dly j => exact absurd hseg (hd j)
  | tdm j =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, h3, p, hk, hb⟩ := hcl
    obtain ⟨-, h3', p', hk', hb'⟩ := hcl'
    rw [hk, hk'] at hφ ⊢
    simp only [runBit] at hφ
    subst hφ
    exact ⟨rfl, hb.trans hb'.symm⟩
  | tdn =>
    rw [hseg] at hcl hcl'
    obtain ⟨-, h3, p, hk, hb⟩ := hcl
    obtain ⟨-, h3', p', hk', hb'⟩ := hcl'
    rw [hk, hk'] at hφ ⊢
    simp only [runBit] at hφ
    subst hφ
    exact ⟨rfl, hb.trans hb'.symm⟩

/-- **Every piece of an `At` pass is a piece of every other `At` context of the same pass**
(same frame), up to identical moves. -/
theorem piece_mem_pass {idx i : ℕ} {P : SourcePiece} {ctx' : RunContext} {f : NativeFrame}
    (hA : At n ρ bay s idx i P.context f) (hB : At n ρ bay s idx i ctx' f)
    (hlive : segAt bay idx = .out → OutLive ctx') :
    ∀ m ∈ P.moves f.turn, ∃ Q ∈ passPieces ctx', m ∈ Q.moves f.turn := by
  by_cases hd : ∀ j, segAt bay idx ≠ .dly j
  · obtain ⟨hk, hb⟩ := std_kind_eq hA hB hd
    obtain ⟨w', k'⟩ := ctx'
    simp only at hk hb
    refine std_piece_mem (w := P.context.word) (k := k') ?_ hb ?_ ?_ f.turn
    · rw [← hk]
    · intro run hr
      exact at_not_delay hA hd run (hk.trans hr)
    · intro side odd hko
      obtain ⟨hs, hside, hodd, hbits⟩ := at_out_kind hA (hk.trans hko)
      refine ⟨hlive hs side odd hko, ?_⟩
      rw [hbits, hside, hodd]
      exact Tile.Construction.Passes.Out.Word.word_active _ _ (cK ρ bay) ρ.framed _
          (by unfold Tile.Construction.Passes.Out.CarriedWord.stage; split <;> rfl)
  · push Not at hd
    obtain ⟨j, hseg⟩ := hd
    obtain ⟨-, -, -, hbit, hcl⟩ := hA
    obtain ⟨-, -, -, hbit', hcl'⟩ := hB
    rw [hseg] at hcl hcl'
    obtain ⟨run, hctx, -, -, hg, hm, hw, -⟩ := hcl
    obtain ⟨run', hctx', -, -, hg', hm', hw', -⟩ := hcl'
    rw [hctx] at hbit
    rw [hctx'] at hbit' ⊢
    simp only [runBit] at hbit hbit'
    exact delay_piece_mem hctx (hw.trans hw'.symm) (hm.trans hm'.symm)
      (parity_eq (hbit.trans hbit'.symm)) (hg.trans hg'.symm) f.turn

/-- **Every `At` occurrence of the chain is a move of the iteration** started at its OUT entry,
with enough fuel. -/
theorem outgoing_mem_armFrom (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {ctx0 : RunContext}
    {f0 : NativeFrame} (hA0 : At n ρ bay s 0 0 ctx0 f0) (hlive : OutLive ctx0) (k : ℕ)
    (hk : len bay * passBound n ≤ k) (z : Occurrence) {idx i : ℕ}
    (hz : At n ρ bay s idx i z.source.context z.frame) :
    (z.position, z.tile) ∈
      (armFrom k ctx0 f0).flatMap (fun x => Tile.Construction.Intake.DeliveryMoves.placed x.2
          (x.1.moves x.2.turn)) := by
  obtain ⟨ctx'', hB, hlv, hmem⟩ := visit hcb k hA0 (fun _ => hlive) (by simpa using hk) hz
    (by simp)
  obtain ⟨Q, hQ, hm⟩ := piece_mem_pass hz hB hlv z.localMove
    (by unfold Occurrence.localMove; exact List.getElem_mem _)
  refine List.mem_flatMap.mpr ⟨(Q, z.frame), hmem Q hQ, ?_⟩
  exact List.mem_map.mpr ⟨z.localMove, hm, rfl⟩

end Main

section Registered
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **Same-path identity on the chosen bay** (AMB-P item C, membership form). An outgoing
occurrence `z` of the selection's sender `x` with `O[ρ,bay]` for a registered dispatch root `ρ`
lies in the prescribed delivery prefix `pre sel bay fork`, if the bay has an OUT exit. -/
theorem outgoing_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
        (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hsrc : (cert.ancestry.registration src).source = .dispatch d)
    (z : Occurrence) (bay : Fin 3) (hO : O_at code hcode hseed d.source.root bay z)
    (hown : z.owner = x) (fork : EntryRef)
    (hex : Nonempty (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    (z.position, z.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  obtain ⟨ha, hc, sz, hsz, idx, i, hz⟩ := hO
  have howner : d.source.root.word.sender = sel.root.word.sender := by
    rw [sel.root_sender, ← hown]
    exact hz.2.1.symm
  have hPE := Tile.Construction.Dispatch.RootPhysicalFields.registered_prospective_physical_program
      cert sel src d
    hsrc howner
  have hside :=
      (Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program
      cert sel
    src d hsrc howner).2.1
  obtain ⟨s, hs, hA0⟩ := out_at ha hc bay fork
  have hz' := at_s (hsz.symm.trans hs) hz
  have hA1 : At code.tiles.length d.source.root bay s 0 0 (outCtx sel.root bay fork)
      (sel.root.bayFrame bay) := by
    obtain ⟨h0, -, h2, h3, h4⟩ := hA0
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · show (sel.root.bayWord bay fork).sender = d.source.root.word.sender
      exact howner.symm
    · show (sel.root.bayWord bay fork).bits.length = _
      rw [← hPE.bayWordBits bay fork fork]
      exact h2
    · show (!sel.root.fanParity) = _
      rw [← hPE.fanParity]
      exact h3
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero] at h4 ⊢
      simp only [Clause] at h4 ⊢
      obtain ⟨h40, h41, -, h43⟩ := h4
      refine ⟨h40, ?_, ?_, ?_⟩
      · rw [← hPE.bayFrame bay]; exact h41
      · show RunKind.out sel.root.side (!sel.root.fanParity) =
          RunKind.out d.source.root.side (!d.source.root.fanParity)
        rw [hside, hPE.fanParity]
      · show (sel.root.bayWord bay fork).bits = _
        rw [← hPE.bayWordBits bay fork fork]
        exact h43
  have hlive : OutLive (outCtx sel.root bay fork) := by
    intro side odd hk
    simp only [outCtx, RunKind.out.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact hex
  have hn : sel.root.content.n = code.tiles.length := canonical_n sel.canonical
  have hmem := outgoing_mem_armFrom (canonical_cb hc) hA1 hlive (armFuel sel.root.content.n bay)
    (by unfold armFuel; simp [hn]) z hz'
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre
  exact List.mem_append_right _ hmem

/-- `outgoing_mem_pre` with the binders of the registered old occurrence `o`: its source is an
outgoing occurrence of owner `x`, with a registered dispatch `d` whose root carries it on `bay`
(`Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch`, case `b = bay`). -/
theorem registered_outgoing_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (o : cert.history.NonseedOccurrence) (z : Occurrence)
    (hreg : (cert.ancestry.registration o).source = .outgoing z)
    (hown : (cert.ancestry.registration o).source.owner = x)
    (src : cert.history.NonseedOccurrence)
        (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hsrc : (cert.ancestry.registration src).source = .dispatch d)
    (bay : Fin 3) (hO : O_at code hcode hseed d.source.root bay z) (fork : EntryRef)
    (hex : Nonempty (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    (cert.ancestry.registration o).source.move ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre
        sel bay fork := by
  rw [hreg] at hown ⊢
  exact outgoing_mem_pre cert sel src d hsrc z bay hO hown fork hex

end Registered

end Tile.Construction.Passes.Out.OutgoingSamePath

open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms visit
open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms piece_mem_pass
open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms outgoing_mem_armFrom
open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms outgoing_mem_pre
open Tile.Construction.Passes.Out.OutgoingSamePath in
#print axioms registered_outgoing_mem_pre

