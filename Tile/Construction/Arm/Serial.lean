/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.CopyHandoffSeams
import Tile.Construction.Travel.HandoffSeams
import Tile.Construction.Passes.Delay.TravelSeam
import Tile.Construction.Passes.Out.LiftSeam
import Tile.Construction.Travel.CopyTravelSeam
import Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams
import Tile.Construction.Passes.Delay.ContinuationSeams

/-! Seriality of the complete original arm, assembled from the checked
within-pass chains and actual scheduled interpass handoffs. -/
set_option autoImplicit false
namespace Tile.Construction.Arm.Serial

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
  (WordVersion NativeFrame RunContext RunKind SourcePiece HandoffTarget Engine)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Passes.Fup.Links (Seam)
open Tile.Construction.Intake.DeliveryLinks (Serial)
noncomputable section

/-- Compare the produced actual target with the same source's outgoing
handoff; no new assumption about the future receiver is involved. -/
private theorem seam_of_target {ctx next target : RunContext}
    {f nf tf : NativeFrame}
    (hp : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing next nf) ∧
      Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P =>
          placed f (P.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces next).flatMap fun P =>
            placed nf (P.moves nf.turn)))
    (ht : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  have he := hp.1.symm.trans ht
  simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact hp.2

/-- The actual route chosen in travelPieces is pinned to the same observed
live key. The prefix stations remain unchanged. -/
private theorem travel_last_piece (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
      some (.live key)) :
    (Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).getLast? =
      some (.travelRoute w p mode key hk) := by
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces]
  split
  · rename_i h
    have he : h.choose = key := by
      simpa only [Option.some.injEq,Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] using
        h.choose_spec.symm.trans hk
    cases he
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
  · rename_i h
    exact False.elim (h ⟨key,hk⟩)

/-- All non-DELAY scheduled handoffs use already checked complete-pass
seams. DELAY's continuing/final split is assembled separately. -/
private theorem non_delay_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (ctx : RunContext) (f : NativeFrame)
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val = s % 4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (hnd : ∀ run, ctx.kind ≠ .delay run)
    (target : RunContext) (tf : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd =>
      exact Tile.Construction.Passes.Out.LiftSeam.out_lift_at w side odd f hcb hs hA target tf hnext
  | lift1 p =>
      exact Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_copy0_at w p f hcb hA target tf
          hnext
  | copy p j mode =>
      fin_cases j
      · exact Tile.Construction.Passes.Lift.CopyHandoffSeams.copy0_copy1_at w p mode f hA target tf
          hnext
      · exact seam_of_target (Tile.Construction.Travel.CopyTravelSeam.copy1_travel_at w p mode f hA)
          hnext
  | travel p mode =>
      obtain ⟨key,hk,hh,-,-,hseam⟩ :=
        Tile.Construction.Travel.HandoffSeams.travel_at_actual_next_seam w p mode f hcb hA
      have ht : Tile.Construction.Arm.Passes.passNext ⟨w,.travel p mode⟩ f =
          some (.outgoing (Tile.Construction.Travel.HandoffSeams.actualNextCtx
            (w.write (SourcePiece.travelRoute w p mode key hk).output) p key
            (f.shift (pos 0 17 0))) (f.shift (pos 0 17 0))) := by
        simpa only [Tile.Construction.Arm.Passes.passNext,travel_last_piece w p mode key hk,
          Option.bind_some] using hh
      exact seam_of_target ⟨ht,hseam⟩ hnext
  | delay run => exact False.elim (hnd run rfl)
  | tdm j mode p =>
      by_cases hj : j.val < 2
      · let j0 : Fin 2 := ⟨j.val,hj⟩
        exact seam_of_target
          (Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams.scheduled_tdm_interpass w j0 mode
              p f hA) hnext
      · have he : j = (2 : Fin 3) := by
          apply Fin.ext
          change j.val = 2
          omega
        subst j
        exact seam_of_target
          (Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams.scheduled_tdm2_delay_seam w mode p
              f hA) hnext
  | tdn j p =>
      by_cases hj : j.val < 11
      · let j0 : Fin 11 := ⟨j.val,hj⟩
        exact seam_of_target
          (Tile.Construction.Passes.Tdm.NegativeShearHandoffSeams.scheduled_tdn_interpass w j0 p f
              hA) hnext
      · have hl : (Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).getLast? =
            some (.tdnRoute w j p) := by
          simp only [Tile.Construction.Arm.Passes.passPieces,List.getLast?_append,
            List.getLast?_singleton,Option.some_or]
        simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some,
          SourcePiece.handoff,dif_neg hj] at hnext
        cases hnext

/-- A final DELAY deposit's actual last piece is the emitted repaired
new path, so its checked handoff controls the complete pass seam. -/
private theorem final_delay_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (ph : Nat) (bit first : Bool) (hk : run.key = .deposit ph bit first true)
    (target : RunContext) (tf : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
      fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  let P := SourcePiece.delayNew run ⟨ph,bit,first,true,hk⟩
  have he : Tile.Construction.Arm.Passes.delayEnd run = [P] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split
    · rename_i ph' hcase
      cases (hk.symm.trans hcase)
    · rename_i ph' b' first' fin' hcase
      have hh := hk.symm.trans hcase
      cases hh
      simp [hk,Tile.Construction.Passes.Delay.West.continuing,P]
    · rename_i hcase
      cases (hk.symm.trans hcase)
  have hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? = some P := by
    simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,he,
      List.getLast?_append,List.getLast?_singleton,Option.some_or]
  obtain ⟨next,nf,hh,hseam⟩ :=
    Tile.Construction.Passes.Delay.TravelSeam.scheduled_delay_travel_seam run f hA ph bit first hk
  apply seam_of_target (next := next) (nf := nf) ⟨?_,hseam⟩ hnext
  simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hh

/-- A dormant DELAY pass can emit stations, but none of those source pieces
has an outgoing handoff. No later pass is skipped behind an empty list. -/
private theorem dormant_next_none (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun)
    (f : NativeFrame) (hk : run.key = .dormant) :
    Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f = none := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = [] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all
  unfold Tile.Construction.Arm.Passes.passNext
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => rfl
  | some P =>
    have hm := List.mem_of_getLast? hl
    simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,he,
      List.append_nil,List.mem_map,List.mem_finRange,true_and] at hm
    obtain ⟨c,rfl⟩ := hm
    rfl

/-- Every actual scheduled outgoing handoff joins the two complete
original passes. All branch metadata comes from At and the source handoff. -/
theorem pass_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (ctx : RunContext) (f : NativeFrame)
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val = s % 4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (target : RunContext) (tf : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing target tf)) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces target).flatMap fun P =>
          placed tf (P.moves tf.turn)) := by
  classical
  by_cases hd : ∃ run, ctx.kind = .delay run
  · obtain ⟨run,hk⟩ := hd
    have he := Tile.Construction.Arm.Passes.at_delay hA run hk
    subst ctx
    cases hk : run.key with
    | idle ph =>
        exact Tile.Construction.Passes.Delay.ContinuationSeams.scheduled_delay_continuing_of_next
            run f hA
          (by simp only [hk,Tile.Construction.Passes.Delay.West.continuing]) target tf hnext
    | deposit ph bit first final =>
        cases final with
        | false =>
            exact
                Tile.Construction.Passes.Delay.ContinuationSeams.scheduled_delay_continuing_of_next
                run f hA
              (by simp only [hk,Tile.Construction.Passes.Delay.West.continuing]) target tf hnext
        | true => exact final_delay_next_seam run f hA ph bit first hk target tf hnext
    | dormant =>
        rw [dormant_next_none run f hk] at hnext
        cases hnext
  · exact non_delay_next_seam ctx f hcb hs hA (fun run hk => hd ⟨run,hk⟩)
      target tf hnext

private def block (ctx : RunContext) (f : NativeFrame) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  (Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P => placed f (P.moves f.turn)

private def whole (k : Nat) (ctx : RunContext) (f : NativeFrame) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  (Tile.Construction.Arm.Passes.armFrom k ctx f).flatMap fun x => placed x.2 (x.1.moves x.2.turn)

private theorem block_ne_nil_of_piece (ctx : RunContext) (f : NativeFrame)
    (P : SourcePiece) (hmem : P ∈ Tile.Construction.Arm.Passes.passPieces ctx)
    (hne : placed f (P.moves f.turn) ≠ []) : block ctx f ≠ [] := by
  intro he
  cases hm : placed f (P.moves f.turn) with
  | nil => exact hne hm
  | cons a tail =>
      have ha : a ∈ block ctx f := List.mem_flatMap.mpr
        ⟨P,hmem,by rw [hm]; simp⟩
      rw [he] at ha
      cases ha

/-- Every scheduled productive pass has an actual emitted move. The OUT
condition is carried only at its initial activation and impossible later. -/
private theorem scheduled_block_ne_nil {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} {ctx : RunContext} {f : NativeFrame}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .out →
        Tile.Construction.Arm.Passes.OutLive ctx) :
    block ctx f ≠ [] := by
  classical
  have hw := Tile.Construction.Arm.Parents.at_bits_nonempty hA
  have hL : 0 < ctx.word.bits.length := List.length_pos_of_ne_nil hw
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd =>
      have he : Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit w side odd) := by
        by_contra hn
        obtain ⟨P,hP,-⟩ := Tile.Construction.Arm.Passes.pass_last hcb hA hout
        simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
            dif_neg hn,
          List.getLast?_nil,reduceCtorEq] at hP
      let ex := Classical.choice he
      apply block_ne_nil_of_piece _ f (.bterm w side odd ex)
      · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
          dif_pos he]
        apply List.mem_append_right
        simp [ex]
      · rw [Tile.Construction.Arm.Parents.bterm_source]
        change Tile.Construction.Return.KeyedReturnLinks.placed f
            (Tile.Construction.Arm.Passes.toCbp ex).returnMoves ≠ []
        rw [Tile.Construction.Return.KeyedReturnLinks.placed_returnMoves]
        obtain ⟨rest,hr⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (w.bits.length-1)
        simp [hr]
  | lift1 p =>
      have he := Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_key_of_at w p f hcb hA
      apply block_ne_nil_of_piece _ f (.lift1 w p he.choose he.choose_spec)
      · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
          dif_pos he,
          List.mem_singleton]
      · obtain ⟨b,tail,hbits⟩ := List.exists_cons_of_ne_nil hw
        have hn0 (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
            Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits ≠ [] := by
          rw [hbits]
          exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
              (Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head p key b tail)
        have hn := hn0 he.choose
        intro hz
        have hl := congrArg List.length hz
        simp only [placed,SourcePiece.moves,List.length_map,List.length_nil] at hl
        have hp := List.length_pos_of_ne_nil hn
        omega
  | copy p j mode =>
      apply block_ne_nil_of_piece _ f (.copy w p j mode)
      · simp only [Tile.Construction.Arm.Passes.passPieces,List.mem_singleton]
      · obtain ⟨b,tail,hbits⟩ := List.exists_cons_of_ne_nil hw
        have hn : Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mode w.bits ≠ [] := by
          rw [hbits]
          exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
              (Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_head p j mode b tail)
        intro hz
        have hl := congrArg List.length hz
        simp only [placed,SourcePiece.moves,List.length_map,List.length_nil] at hl
        have hp := List.length_pos_of_ne_nil hn
        omega
  | travel p mode =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.travelStation w p mode c)
      · change SourcePiece.travelStation w p mode c ∈
          (List.finRange w.bits.length).map (SourcePiece.travelStation w p mode) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.travelStation_head w p mode c f)
  | delay run =>
      have he := Tile.Construction.Arm.Passes.at_delay hA run rfl
      have hew : w = run.word := congrArg RunContext.word he
      subst w
      let c : Fin run.word.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.delayStation run c)
      · change SourcePiece.delayStation run c ∈
          (List.finRange run.word.bits.length).map (SourcePiece.delayStation run) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.delayStation_head run c f)
  | tdm j mode p =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.tdmStation w j mode p c)
      · change SourcePiece.tdmStation w j mode p c ∈
          (List.finRange w.bits.length).map (SourcePiece.tdmStation w j mode p) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.tdmStation_head w j mode p c f)
  | tdn j p =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.tdnStation w j p c)
      · change SourcePiece.tdnStation w j p c ∈
          (List.finRange w.bits.length).map (SourcePiece.tdnStation w j p) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
          (Tile.Construction.Arm.Parents.tdnStation_head w j p c f)

private theorem whole_succ (k : Nat) (ctx : RunContext) (f : NativeFrame) :
    whole (k+1) ctx f =
      block ctx f ++
        match Tile.Construction.Arm.Passes.passNext ctx f with
        | some (.outgoing ctx' f') => whole k ctx' f'
        | _ => [] := by
  cases hn : Tile.Construction.Arm.Passes.passNext ctx f with
  | none => simp [whole,block,Tile.Construction.Arm.Passes.armFrom,hn,List.flatMap_map,
      Function.comp_def]
  | some target =>
      cases target <;> simp [whole,block,Tile.Construction.Arm.Passes.armFrom,hn,List.flatMap_map,
          Function.comp_def]

/-- Every recursive OUT is impossible after a strict handoff advance.
    This is the same arithmetic argument as armFrom_last, no new invariant. -/
private theorem no_new_out
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f)
    (hnext : Tile.Construction.Arm.Passes.passNext ctx f =
      some (.outgoing ctx' f')) :
    ∃ idx' i', Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx' i' ctx' f' ∧
      (Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx' = .out →
        Tile.Construction.Arm.Passes.OutLive ctx') := by
  unfold Tile.Construction.Arm.Passes.passNext at hnext
  obtain ⟨P,hP,hh⟩ := Option.bind_eq_some_iff.mp hnext
  have hPc := Tile.Construction.Arm.Passes.pass_context ctx
    (fun run hk => Tile.Construction.Arm.Passes.at_delay hA run hk)
    P (List.mem_of_getLast? hP)
  have hAP : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i P.context f := by
    rw [hPc]
    exact hA
  obtain ⟨idx',i',hadv,hA'⟩ :=
    Tile.Construction.Arm.Passes.adv_at hcb hAP hh
  refine ⟨idx',i',hA',?_⟩
  intro hseg
  obtain ⟨hidx0,hi0⟩ :=
    Tile.Construction.Arm.Passes.at_out hA' hseg
  rcases hadv with ⟨hidx,hi⟩ | ⟨hidx,hi⟩ <;> omega


/-- Simultaneous seriality and first-move preservation prevents a vacant
seam from skipping an empty intermediate pass. -/
private theorem whole_serial_head
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val = s % 4) :
    ∀ (k : Nat) {idx i : Nat} {ctx : RunContext}
      {f : NativeFrame},
      Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx f →
      (Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .out →
        Tile.Construction.Arm.Passes.OutLive ctx) →
      Serial (whole k ctx f) ∧
      (k ≠ 0 → (whole k ctx f).head? = (block ctx f).head?)
  | 0, _, _, _, _, _, _ =>
      ⟨Tile.Construction.Intake.DeliveryLinks.serial_nil,by
        intro hk
        exact (hk rfl).elim⟩
  | k+1, idx, i, ctx, f, hA, hout => by
      have hb : Serial (block ctx f) :=
        Tile.Construction.Arm.Parents.pass_at_serial ctx f hcb hs hA
      have hp : block ctx f ≠ [] := scheduled_block_ne_nil hcb hA hout
      cases hnext : Tile.Construction.Arm.Passes.passNext ctx f with
      | none =>
          have hh : whole (k+1) ctx f = block ctx f := by
            rw [whole_succ,hnext]
            simp
          refine ⟨by rw [hh]; exact hb,?_⟩
          intro _
          rw [hh]
      | some target =>
        cases target with
        | q6 w p f' =>
            have hh : whole (k+1) ctx f = block ctx f := by
              rw [whole_succ,hnext]
              simp
            refine ⟨by rw [hh]; exact hb,?_⟩
            intro _
            rw [hh]
        | outgoing ctx' f' =>
            obtain ⟨idx',i',hA',hout'⟩ :=
              no_new_out hcb hA hnext
            obtain ⟨ht,htHead⟩ :=
              whole_serial_head hcb hs
                k hA' hout'
            have hj : Seam (block ctx f) (whole k ctx' f') := by
              by_cases hk : k=0
              · subst k
                intro a b ha hb'
                simp [whole,Tile.Construction.Arm.Passes.armFrom] at hb'
              · exact Tile.Construction.Passes.Fup.Links.seam_congr
                  (pass_next_seam ctx f hcb hs hA ctx' f' hnext) rfl (htHead hk)
            have hserial : Serial
                (block ctx f ++ whole k ctx' f') :=
              Tile.Construction.Passes.Fup.Links.serial_append_of_seam hb ht hj
            have hhead :
                (block ctx f ++ whole k ctx' f').head? =
                  (block ctx f).head? :=
              Tile.Construction.Intake.DeliveryPrefixParents.head_append_nonempty
                (block ctx f) (whole k ctx' f') hp
            refine ⟨?_,?_⟩
            · simpa only [whole_succ,hnext] using hserial
            · intro _
              simpa only [whole_succ,hnext] using hhead


/-- The complete actual outgoing arm is serial for its anchored canonical
root. A nonproductive initial OUT emits no arm; no exit premise is added. -/
theorem armMoves_serial
    {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {root : Root}
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    Serial (Tile.Construction.Arm.Passes.armMoves root bay fork) := by
  classical
  by_cases hex : Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit
      (root.bayWord bay fork) root.side (!root.fanParity))
  · obtain ⟨s,hs,hA⟩ := Tile.Construction.Arm.Passes.out_at ha hc bay fork
    have hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay 0 = .out →
        Tile.Construction.Arm.Passes.OutLive (Tile.Construction.Arm.Passes.outCtx root bay
            fork) := by
      intro _ side odd hk
      simp only [Tile.Construction.Arm.Passes.outCtx,RunKind.out.injEq] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact hex
    change Serial (whole (Tile.Construction.Arm.Passes.armFuel root.content.n bay)
      (Tile.Construction.Arm.Passes.outCtx root bay fork) (root.bayFrame bay))
    exact (whole_serial_head (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb hc) hs _ hA
        hout).1
  · cases hk : Tile.Construction.Arm.Passes.armFuel root.content.n bay with
    | zero => simpa only [Tile.Construction.Arm.Passes.armMoves,Tile.Construction.Arm.Passes.arm,hk,
        Tile.Construction.Arm.Passes.armFrom,List.flatMap_nil] using
            Tile.Construction.Intake.DeliveryLinks.serial_nil
    | succ k =>
        have he : Tile.Construction.Arm.Passes.passPieces (Tile.Construction.Arm.Passes.outCtx root
            bay fork) = [] := by
          simp only [Tile.Construction.Arm.Passes.outCtx,Tile.Construction.Arm.Passes.passPieces,
            Tile.Construction.Arm.Passes.outPieces,dif_neg hex]
        have hn : Tile.Construction.Arm.Passes.passNext (Tile.Construction.Arm.Passes.outCtx root
            bay fork)
            (root.bayFrame bay) = none := by
          simp only [Tile.Construction.Arm.Passes.passNext,he,List.getLast?_nil,Option.bind_none]
        simpa only [Tile.Construction.Arm.Passes.armMoves,Tile.Construction.Arm.Passes.arm,hk,
          Tile.Construction.Arm.Passes.armFrom,he,hn,List.map_nil,List.nil_append,List.flatMap_nil]
          using Tile.Construction.Intake.DeliveryLinks.serial_nil

#print axioms scheduled_block_ne_nil
#print axioms pass_next_seam
#print axioms armMoves_serial
#check @armMoves_serial

end
end Tile.Construction.Arm.Serial
