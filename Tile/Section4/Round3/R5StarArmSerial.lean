/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarLiftCopyHandoffSeams
import Tile.Section4.Round3.R5StarTravelHandoffSeams
import Tile.Section4.Round3.R5StarDelayTravelSeam
import Tile.Section4.Round3.R5StarOutLiftSeam
import Tile.Section4.Round3.R5StarCopyTravelSeam
import Tile.Section4.Round3.R5StarNegativeShearHandoffSeams
import Tile.Section4.Round3.R5StarDelayContinuationSeams

/-! Seriality of the complete original arm, assembled from the checked
within-pass chains and actual scheduled interpass handoffs. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarArmSerial

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Section4.U4
open R5StarOutgoingSource
  (WordVersion NativeFrame RunContext RunKind SourcePiece HandoffTarget Engine)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarDeliveryMoves (placed)
open R5StarFupLinks (Seam)
open R5StarDeliveryLinks (Serial)
noncomputable section

/-- Compare the produced actual target with the same source's outgoing
handoff; no new assumption about the future receiver is involved. -/
private theorem seam_of_target {ctx next target : RunContext}
    {f nf tf : NativeFrame}
    (hp : R5StarArmPasses.passNext ctx f = some (.outgoing next nf) ∧
      Seam ((R5StarArmPasses.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
        ((R5StarArmPasses.passPieces next).flatMap fun P => placed nf (P.moves nf.turn)))
    (ht : R5StarArmPasses.passNext ctx f = some (.outgoing target tf)) :
    Seam ((R5StarArmPasses.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces target).flatMap fun P => placed tf (P.moves tf.turn)) := by
  have he := hp.1.symm.trans ht
  simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact hp.2

/-- The actual route chosen in travelPieces is pinned to the same observed
live key. The prefix stations remain unchanged. -/
private theorem travel_last_piece (w : WordVersion) (p : DelayStructuralControl.Parity)
    (mode : TravelTrvR5Key.Mode) (key : TravelTrvR5Key.Key)
    (hk : TravelTrvR5Control.finalKey (Engine.finalState (.travel mode) w.bits) =
      some (.live key)) :
    (R5StarArmPasses.passPieces ⟨w,.travel p mode⟩).getLast? =
      some (.travelRoute w p mode key hk) := by
  simp only [R5StarArmPasses.passPieces,R5StarArmPasses.travelPieces]
  split
  · rename_i h
    have he : h.choose = key := by
      simpa only [Option.some.injEq,TravelTrvR5Control.FinalKey.live.injEq] using
        h.choose_spec.symm.trans hk
    cases he
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
  · rename_i h
    exact False.elim (h ⟨key,hk⟩)

/-- All non-DELAY scheduled handoffs use already checked complete-pass
seams. DELAY's continuing/final split is assembled separately. -/
private theorem non_delay_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (ctx : RunContext) (f : NativeFrame)
    (hcb : root.content.cb = MacroSeedR5Word.seedCB n)
    (hs : root.frame.turn.val = s % 4)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ctx f)
    (hnd : ∀ run, ctx.kind ≠ .delay run)
    (target : RunContext) (tf : NativeFrame)
    (hnext : R5StarArmPasses.passNext ctx f = some (.outgoing target tf)) :
    Seam ((R5StarArmPasses.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces target).flatMap fun P => placed tf (P.moves tf.turn)) := by
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd =>
      exact R5StarOutLiftSeam.out_lift_at w side odd f hcb hs hA target tf hnext
  | lift1 p =>
      exact R5StarLiftCopyHandoffSeams.lift1_copy0_at w p f hcb hA target tf hnext
  | copy p j mode =>
      fin_cases j
      · exact R5StarLiftCopyHandoffSeams.copy0_copy1_at w p mode f hA target tf hnext
      · exact seam_of_target (R5StarCopyTravelSeam.copy1_travel_at w p mode f hA) hnext
  | travel p mode =>
      obtain ⟨key,hk,hh,-,-,hseam⟩ :=
        R5StarTravelHandoffSeams.travel_at_actual_next_seam w p mode f hcb hA
      have ht : R5StarArmPasses.passNext ⟨w,.travel p mode⟩ f =
          some (.outgoing (R5StarTravelHandoffSeams.actualNextCtx
            (w.write (SourcePiece.travelRoute w p mode key hk).output) p key
            (f.shift (pos 0 17 0))) (f.shift (pos 0 17 0))) := by
        simpa only [R5StarArmPasses.passNext,travel_last_piece w p mode key hk,
          Option.bind_some] using hh
      exact seam_of_target ⟨ht,hseam⟩ hnext
  | delay run => exact False.elim (hnd run rfl)
  | tdm j mode p =>
      by_cases hj : j.val < 2
      · let j0 : Fin 2 := ⟨j.val,hj⟩
        exact seam_of_target
          (R5StarNegativeShearHandoffSeams.scheduled_tdm_interpass w j0 mode p f hA) hnext
      · have he : j = (2 : Fin 3) := by
          apply Fin.ext
          change j.val = 2
          omega
        subst j
        exact seam_of_target
          (R5StarNegativeShearHandoffSeams.scheduled_tdm2_delay_seam w mode p f hA) hnext
  | tdn j p =>
      by_cases hj : j.val < 11
      · let j0 : Fin 11 := ⟨j.val,hj⟩
        exact seam_of_target
          (R5StarNegativeShearHandoffSeams.scheduled_tdn_interpass w j0 p f hA) hnext
      · have hl : (R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).getLast? =
            some (.tdnRoute w j p) := by
          simp only [R5StarArmPasses.passPieces,List.getLast?_append,
            List.getLast?_singleton,Option.some_or]
        simp only [R5StarArmPasses.passNext,hl,Option.bind_some,
          SourcePiece.handoff,dif_neg hj] at hnext
        cases hnext

/-- A final DELAY deposit's actual last piece is the emitted repaired
new path, so its checked handoff controls the complete pass seam. -/
private theorem final_delay_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (run : R5StarOutgoingSource.DelayRun) (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (ph : Nat) (bit first : Bool) (hk : run.key = .deposit ph bit first true)
    (target : RunContext) (tf : NativeFrame)
    (hnext : R5StarArmPasses.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing target tf)) :
    Seam ((R5StarArmPasses.passPieces ⟨run.word,.delay run⟩).flatMap
      fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces target).flatMap fun P => placed tf (P.moves tf.turn)) := by
  let P := SourcePiece.delayNew run ⟨ph,bit,first,true,hk⟩
  have he : R5StarArmPasses.delayEnd run = [P] := by
    unfold R5StarArmPasses.delayEnd
    split
    · rename_i ph' hcase
      cases (hk.symm.trans hcase)
    · rename_i ph' b' first' fin' hcase
      have hh := hk.symm.trans hcase
      cases hh
      simp [hk,DelayStructuralWest.continuing,P]
    · rename_i hcase
      cases (hk.symm.trans hcase)
  have hl : (R5StarArmPasses.passPieces ⟨run.word,.delay run⟩).getLast? = some P := by
    simp only [R5StarArmPasses.passPieces,R5StarArmPasses.delayPieces,he,
      List.getLast?_append,List.getLast?_singleton,Option.some_or]
  obtain ⟨next,nf,hh,hseam⟩ :=
    R5StarDelayTravelSeam.scheduled_delay_travel_seam run f hA ph bit first hk
  apply seam_of_target (next := next) (nf := nf) ⟨?_,hseam⟩ hnext
  simpa only [R5StarArmPasses.passNext,hl,Option.bind_some] using hh

/-- A dormant DELAY pass can emit stations, but none of those source pieces
has an outgoing handoff. No later pass is skipped behind an empty list. -/
private theorem dormant_next_none (run : R5StarOutgoingSource.DelayRun)
    (f : NativeFrame) (hk : run.key = .dormant) :
    R5StarArmPasses.passNext ⟨run.word,.delay run⟩ f = none := by
  have he : R5StarArmPasses.delayEnd run = [] := by
    unfold R5StarArmPasses.delayEnd
    split <;> simp_all
  unfold R5StarArmPasses.passNext
  cases hl : (R5StarArmPasses.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => rfl
  | some P =>
    have hm := List.mem_of_getLast? hl
    simp only [R5StarArmPasses.passPieces,R5StarArmPasses.delayPieces,he,
      List.append_nil,List.mem_map,List.mem_finRange,true_and] at hm
    obtain ⟨c,rfl⟩ := hm
    rfl

/-- Every actual scheduled outgoing handoff joins the two complete
original passes. All branch metadata comes from At and the source handoff. -/
theorem pass_next_seam {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (ctx : RunContext) (f : NativeFrame)
    (hcb : root.content.cb = MacroSeedR5Word.seedCB n)
    (hs : root.frame.turn.val = s % 4)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ctx f)
    (target : RunContext) (tf : NativeFrame)
    (hnext : R5StarArmPasses.passNext ctx f = some (.outgoing target tf)) :
    Seam ((R5StarArmPasses.passPieces ctx).flatMap fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces target).flatMap fun P => placed tf (P.moves tf.turn)) := by
  classical
  by_cases hd : ∃ run, ctx.kind = .delay run
  · obtain ⟨run,hk⟩ := hd
    have he := R5StarArmPasses.at_delay hA run hk
    subst ctx
    cases hk : run.key with
    | idle ph =>
        exact R5StarDelayContinuationSeams.scheduled_delay_continuing_of_next run f hA
          (by simp only [hk,DelayStructuralWest.continuing]) target tf hnext
    | deposit ph bit first final =>
        cases final with
        | false =>
            exact R5StarDelayContinuationSeams.scheduled_delay_continuing_of_next run f hA
              (by simp only [hk,DelayStructuralWest.continuing]) target tf hnext
        | true => exact final_delay_next_seam run f hA ph bit first hk target tf hnext
    | dormant =>
        rw [dormant_next_none run f hk] at hnext
        cases hnext
  · exact non_delay_next_seam ctx f hcb hs hA (fun run hk => hd ⟨run,hk⟩)
      target tf hnext

private def block (ctx : RunContext) (f : NativeFrame) : List R5StarDeliveryLinks.Move :=
  (R5StarArmPasses.passPieces ctx).flatMap fun P => placed f (P.moves f.turn)

private def whole (k : Nat) (ctx : RunContext) (f : NativeFrame) : List R5StarDeliveryLinks.Move :=
  (R5StarArmPasses.armFrom k ctx f).flatMap fun x => placed x.2 (x.1.moves x.2.turn)

private theorem block_ne_nil_of_piece (ctx : RunContext) (f : NativeFrame)
    (P : SourcePiece) (hmem : P ∈ R5StarArmPasses.passPieces ctx)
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
    (hcb : root.content.cb = MacroSeedR5Word.seedCB n)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ctx f)
    (hout : R5StarOutgoingLegs.segAt bay idx = .out → R5StarArmPasses.OutLive ctx) :
    block ctx f ≠ [] := by
  classical
  have hw := R5StarArmParents.at_bits_nonempty hA
  have hL : 0 < ctx.word.bits.length := List.length_pos_of_ne_nil hw
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd =>
      have he : Nonempty (R5StarOutgoingSource.OutExit w side odd) := by
        by_contra hn
        obtain ⟨P,hP,-⟩ := R5StarArmPasses.pass_last hcb hA hout
        simp only [R5StarArmPasses.passPieces,R5StarArmPasses.outPieces,dif_neg hn,
          List.getLast?_nil,reduceCtorEq] at hP
      let ex := Classical.choice he
      apply block_ne_nil_of_piece _ f (.bterm w side odd ex)
      · simp only [R5StarArmPasses.passPieces,R5StarArmPasses.outPieces,dif_pos he]
        apply List.mem_append_right
        simp [ex]
      · rw [R5StarArmParents.bterm_source]
        change R5StarKeyedReturnLinks.placed f (R5StarArmPasses.toCbp ex).returnMoves ≠ []
        rw [R5StarKeyedReturnLinks.placed_returnMoves]
        obtain ⟨rest,hr⟩ := R5StarKeyedReturnLinks.bodyM_cons (w.bits.length-1)
        simp [hr]
  | lift1 p =>
      have he := R5StarLiftCopyHandoffSeams.lift1_key_of_at w p f hcb hA
      apply block_ne_nil_of_piece _ f (.lift1 w p he.choose he.choose_spec)
      · simp only [R5StarArmPasses.passPieces,R5StarArmPasses.liftPieces,dif_pos he,
          List.mem_singleton]
      · obtain ⟨b,tail,hbits⟩ := List.exists_cons_of_ne_nil hw
        have hn0 (key : LiftLft1R5Route.RouteKey) :
            LiftLft1R5Shear.shearedPass p key w.bits ≠ [] := by
          rw [hbits]
          exact R5StarFupLinks.ne_nil_of_head? (G10PaintLiftPass.lift1_pass_head p key b tail)
        have hn := hn0 he.choose
        intro hz
        have hl := congrArg List.length hz
        simp only [placed,SourcePiece.moves,List.length_map,List.length_nil] at hl
        have hp := List.length_pos_of_ne_nil hn
        omega
  | copy p j mode =>
      apply block_ne_nil_of_piece _ f (.copy w p j mode)
      · simp only [R5StarArmPasses.passPieces,List.mem_singleton]
      · obtain ⟨b,tail,hbits⟩ := List.exists_cons_of_ne_nil hw
        have hn : LiftCopyR5Family.shearedPass p j mode w.bits ≠ [] := by
          rw [hbits]
          exact R5StarFupLinks.ne_nil_of_head? (G10PaintLiftCopy.copy_pass_head p j mode b tail)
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
      · exact R5StarFupLinks.ne_nil_of_head? (R5StarArmParents.travelStation_head w p mode c f)
  | delay run =>
      have he := R5StarArmPasses.at_delay hA run rfl
      have hew : w = run.word := congrArg RunContext.word he
      subst w
      let c : Fin run.word.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.delayStation run c)
      · change SourcePiece.delayStation run c ∈
          (List.finRange run.word.bits.length).map (SourcePiece.delayStation run) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact R5StarFupLinks.ne_nil_of_head? (R5StarArmParents.delayStation_head run c f)
  | tdm j mode p =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.tdmStation w j mode p c)
      · change SourcePiece.tdmStation w j mode p c ∈
          (List.finRange w.bits.length).map (SourcePiece.tdmStation w j mode p) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact R5StarFupLinks.ne_nil_of_head? (R5StarArmParents.tdmStation_head w j mode p c f)
  | tdn j p =>
      let c : Fin w.bits.length := ⟨0,hL⟩
      apply block_ne_nil_of_piece _ f (.tdnStation w j p c)
      · change SourcePiece.tdnStation w j p c ∈
          (List.finRange w.bits.length).map (SourcePiece.tdnStation w j p) ++ _
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
      · exact R5StarFupLinks.ne_nil_of_head? (R5StarArmParents.tdnStation_head w j p c f)

private theorem whole_succ (k : Nat) (ctx : RunContext) (f : NativeFrame) :
    whole (k+1) ctx f =
      block ctx f ++
        match R5StarArmPasses.passNext ctx f with
        | some (.outgoing ctx' f') => whole k ctx' f'
        | _ => [] := by
  cases hn : R5StarArmPasses.passNext ctx f with
  | none => simp [whole,block,R5StarArmPasses.armFrom,hn,List.flatMap_map,Function.comp_def]
  | some target =>
      cases target <;> simp [whole,block,R5StarArmPasses.armFrom,hn,List.flatMap_map,Function.comp_def]

/-- Every recursive OUT is impossible after a strict handoff advance.
    This is the same arithmetic argument as armFrom_last, no new invariant. -/
private theorem no_new_out
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hcb : root.content.cb = MacroSeedR5Word.seedCB n)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ctx f)
    (hnext : R5StarArmPasses.passNext ctx f =
      some (.outgoing ctx' f')) :
    ∃ idx' i', R5StarOutgoingEnvelope.At n root bay s idx' i' ctx' f' ∧
      (R5StarOutgoingLegs.segAt bay idx' = .out →
        R5StarArmPasses.OutLive ctx') := by
  unfold R5StarArmPasses.passNext at hnext
  obtain ⟨P,hP,hh⟩ := Option.bind_eq_some_iff.mp hnext
  have hPc := R5StarArmPasses.pass_context ctx
    (fun run hk => R5StarArmPasses.at_delay hA run hk)
    P (List.mem_of_getLast? hP)
  have hAP : R5StarOutgoingEnvelope.At n root bay s idx i P.context f := by
    rw [hPc]
    exact hA
  obtain ⟨idx',i',hadv,hA'⟩ :=
    R5StarArmPasses.adv_at hcb hAP hh
  refine ⟨idx',i',hA',?_⟩
  intro hseg
  obtain ⟨hidx0,hi0⟩ :=
    R5StarArmPasses.at_out hA' hseg
  rcases hadv with ⟨hidx,hi⟩ | ⟨hidx,hi⟩ <;> omega


/-- Simultaneous seriality and first-move preservation prevents a vacant
seam from skipping an empty intermediate pass. -/
private theorem whole_serial_head
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    (hcb : root.content.cb = MacroSeedR5Word.seedCB n)
    (hs : root.frame.turn.val = s % 4) :
    ∀ (k : Nat) {idx i : Nat} {ctx : RunContext}
      {f : NativeFrame},
      R5StarOutgoingEnvelope.At n root bay s idx i ctx f →
      (R5StarOutgoingLegs.segAt bay idx = .out →
        R5StarArmPasses.OutLive ctx) →
      Serial (whole k ctx f) ∧
      (k ≠ 0 → (whole k ctx f).head? = (block ctx f).head?)
  | 0, _, _, _, _, _, _ =>
      ⟨R5StarDeliveryLinks.serial_nil,by
        intro hk
        exact (hk rfl).elim⟩
  | k+1, idx, i, ctx, f, hA, hout => by
      have hb : Serial (block ctx f) :=
        R5StarArmParents.pass_at_serial ctx f hcb hs hA
      have hp : block ctx f ≠ [] := scheduled_block_ne_nil hcb hA hout
      cases hnext : R5StarArmPasses.passNext ctx f with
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
                simp [whole,R5StarArmPasses.armFrom] at hb'
              · exact R5StarFupLinks.seam_congr
                  (pass_next_seam ctx f hcb hs hA ctx' f' hnext) rfl (htHead hk)
            have hserial : Serial
                (block ctx f ++ whole k ctx' f') :=
              R5StarFupLinks.serial_append_of_seam hb ht hj
            have hhead :
                (block ctx f ++ whole k ctx' f').head? =
                  (block ctx f).head? :=
              R5StarDeliveryPrefixParents.head_append_nonempty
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
    (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : R5StarOutgoingSource.EntryRef) :
    Serial (R5StarArmPasses.armMoves root bay fork) := by
  classical
  by_cases hex : Nonempty (R5StarOutgoingSource.OutExit
      (root.bayWord bay fork) root.side (!root.fanParity))
  · obtain ⟨s,hs,hA⟩ := R5StarArmPasses.out_at ha hc bay fork
    have hout : R5StarOutgoingLegs.segAt bay 0 = .out →
        R5StarArmPasses.OutLive (R5StarArmPasses.outCtx root bay fork) := by
      intro _ side odd hk
      simp only [R5StarArmPasses.outCtx,RunKind.out.injEq] at hk
      obtain ⟨rfl,rfl⟩ := hk
      exact hex
    change Serial (whole (R5StarArmPasses.armFuel root.content.n bay)
      (R5StarArmPasses.outCtx root bay fork) (root.bayFrame bay))
    exact (whole_serial_head (R5StarOutgoingEnvelope.canonical_cb hc) hs _ hA hout).1
  · cases hk : R5StarArmPasses.armFuel root.content.n bay with
    | zero => simpa only [R5StarArmPasses.armMoves,R5StarArmPasses.arm,hk,
        R5StarArmPasses.armFrom,List.flatMap_nil] using R5StarDeliveryLinks.serial_nil
    | succ k =>
        have he : R5StarArmPasses.passPieces (R5StarArmPasses.outCtx root bay fork) = [] := by
          simp only [R5StarArmPasses.outCtx,R5StarArmPasses.passPieces,
            R5StarArmPasses.outPieces,dif_neg hex]
        have hn : R5StarArmPasses.passNext (R5StarArmPasses.outCtx root bay fork)
            (root.bayFrame bay) = none := by
          simp only [R5StarArmPasses.passNext,he,List.getLast?_nil,Option.bind_none]
        simpa only [R5StarArmPasses.armMoves,R5StarArmPasses.arm,hk,
          R5StarArmPasses.armFrom,he,hn,List.map_nil,List.nil_append,List.flatMap_nil]
          using R5StarDeliveryLinks.serial_nil

#print axioms scheduled_block_ne_nil
#print axioms pass_next_seam
#print axioms armMoves_serial
#check @armMoves_serial

end
end Tile.Section4.Round3.R5StarArmSerial
