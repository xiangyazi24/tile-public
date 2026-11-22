/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Parents
import Tile.Construction.Passes.Delay.ReturnParents
import Tile.Construction.Passes.Delay.TravelSeam
import Tile.Construction.Passes.Out.OutgoingEnvelope
import Tile.Construction.Tower.PredSeams

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ContinuationSeams

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos zm zp)
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece RunContext NativeFrame)
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Intake.DeliveryLinks (Move SLink)
open Tile.Construction.Passes.Fup.Links (Seam)

noncomputable section

private def finalHeadIndex : Fin (headPoints (-1) 0).length :=
  ⟨50, by rw [Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega⟩

private def emittedHeadLast (run : DelayRun) : Move :=
  (run.frame.place (pos (-1) 18 0),
    Tile.Construction.Passes.Out.OutgoingSource.delayTile run.frame.turn
      (headTile run.mode run.parity run.key
        (nextLaunch run.mode run.parity run.key) (-1) 0 finalHeadIndex))

/-- The *actual* common last raw head move, before native placement. -/
private theorem headPiece_last (μ : Mode) (p : Parity) (k : DKey) :
    (headPiece μ p k (nextLaunch μ p k) (-1) 0).getLast? =
      some (pos (-1) 18 0,
        headTile μ p k (nextLaunch μ p k) (-1) 0 finalHeadIndex) := by
  have hL : 0 < (headPoints (-1) 0).length := by
    rw [Tile.Construction.Passes.Delay.HeadGeometry.head_length]; omega
  have hi : ¬ finalHeadIndex.val + 1 < (headPoints (-1) 0).length := by
    simp [finalHeadIndex, Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  have hp := (Tile.Construction.Passes.Delay.HeadGeometry.head_final_geometry finalHeadIndex hi).1
  unfold headPiece
  rw [List.getLast?_map, Tile.Construction.Arm.Parents.finRange_last hL]
  have he : (⟨(headPoints (-1) 0).length - 1, by omega⟩ :
    Fin (headPoints (-1) 0).length) = finalHeadIndex := by
    apply Fin.ext
    simp [finalHeadIndex, Tile.Construction.Passes.Delay.HeadGeometry.head_length]
  rw [he]
  simp only [Option.map_some]
  apply congrArg some
  apply Prod.ext
  · exact hp
  · rfl

/-- Both continuing original returns have precisely this last *full move*.
    The tail's old prefix is genuinely deleted before taking its last. -/
private theorem idle_last (run : DelayRun) (ph : Nat)
    (hk : run.key = .idle ph) :
    (placed run.frame
      ((SourcePiece.delayIdle run ph hk).moves run.frame.turn)).getLast? =
      some (emittedHeadLast run) := by
  simp only [placed,SourcePiece.moves,List.getLast?_map]
  unfold continuingPiece
  rw [List.getLast?_append]
  simp only [zero_sub,zero_add]
  rw [headPiece_last run.mode run.parity (.idle ph)]
  simp only [Option.some_or,Option.map_some,emittedHeadLast,hk]

private theorem tail_last (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    (placed run.frame
      ((SourcePiece.delayTail run dep hc).moves run.frame.turn)).getLast? =
      some (emittedHeadLast run) := by
  simp only [placed,SourcePiece.moves,List.getLast?_map]
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
  rw [List.getLast?_append]
  simp only [zero_sub,zero_add]
  rw [headPiece_last run.mode run.parity run.key]
  simp only [Option.some_or,Option.map_some]
  rfl

/-- Next source generation advances one exact 17-cell row, with the same
    source word, entry frame, mode and outer turn. -/
private theorem shift_shift (frame : NativeFrame) (a b : Position 3) :
    (frame.shift a).shift b=frame.shift (a+b) :=
  congrArg (fun origin => (⟨origin,frame.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place frame a b)

private theorem next_frame (run : DelayRun) :
    run.next.frame=run.frame.shift (pos 0 17 0) := by
  change run.entryFrame.shift (pos 0 (17*((run.generation+1:Nat):ℤ)) 0)=
    (run.entryFrame.shift (pos 0 (17*(run.generation:ℤ)) 0)).shift (pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext i
  fin_cases i <;> simp [pos] <;> ring

private theorem next_parity (run : DelayRun) :
    run.next.parity = run.parity.flip := by
  rcases run with ⟨w,f,μ,p,g⟩
  have h : g%2=0 ∨ g%2=1 := by omega
  rcases h with h | h
  · have hn : (g+1)%2=1 := by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]
  · have hn : (g+1)%2=0 := by omega
    cases p <;> simp [DelayRun.next,DelayRun.parity,Parity.flip,h,hn]

private theorem next_word_length (run : DelayRun) :
    run.next.word.bits.length = run.word.bits.length := by
  change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
      (run.generation+1)).length =
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length
  rw [Tile.Construction.Passes.Delay.Word.stageRow_length,
      Tile.Construction.Passes.Delay.Word.stageRow_length]

/-- Checked stage_keys retains the exact generation phase on both
output and idle branches of the original nonfinal stage. -/
private theorem continuing_phase (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation <
      Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits) :
    phaseOf run.key = run.generation % 32 := by
  obtain ⟨hdep,hidle⟩ := Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2
  have hkey := Tile.Construction.Passes.Delay.Generation.run_key_eq run
  by_cases hout : Tile.Construction.Passes.Delay.Transducer.phasePass
      (Tile.Construction.Passes.Delay.Word.outsBefore run.generation)=run.generation
  · have hm : Tile.Construction.Passes.Delay.Word.outsBefore run.generation <
      run.original.bits.length := by
      have hb := Tile.Construction.Passes.Delay.Word.outsBefore_le_last run.original.bits
          run.generation hg.le
      have hsize := hw.2
      omega
    have hk := hdep _ hm
    rw [hout] at hk
    rw [hkey,hk]
    rfl
  · rw [hkey,hidle run.generation hg.le hout]
    rfl

private theorem next_control (run : DelayRun)
    (hp : phaseOf run.key = run.generation % 32) :
    nextState run.key = run.next.initial := by
  have hm :
      (run.generation % 32 + 1) % 32 =
        (run.generation + 1) % 32 := by omega
  change startOf ((phaseOf run.key + 1) % 32) false =
    (if run.generation + 1 = 0 then initial
     else startOf ((run.generation+1) % 32) false)
  rw [hp,hm]
  simp

/-- The actual next-pass reader LU is at column zero and carries the
    complete original DELAY source tile, independent of its read bit. -/
private theorem next_full_first (run : DelayRun)
    (hL : 0 < run.next.word.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces
      ⟨run.next.word,.delay run.next⟩).flatMap fun P =>
        placed run.next.frame (P.moves run.next.frame.turn)).head? =
    some (run.next.frame.place (pos (-1) 1 1),
      Tile.Construction.Passes.Out.OutgoingSource.delayTile run.next.frame.turn
        (Tile.Construction.Passes.Delay.Reader.readerTile
          run.mode run.next.parity run.next.initial
          (run.next.word.bits[0]'hL) .lu)) := by
  have h0 := Tile.Construction.Arm.Parents.delayStation_head run.next
    (⟨0,hL⟩ : Fin run.next.word.bits.length) run.next.frame
  have hc : Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.next.word.bits.length
      0=0 := by
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hL]
    simp [pos]
  have hfirst : (placed run.next.frame
      ((SourcePiece.delayStation run.next (⟨0,hL⟩ :
        Fin run.next.word.bits.length)).moves run.next.frame.turn)).head? =
      some (run.next.frame.place (pos (-1) 1 1),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile run.next.frame.turn
          (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
              run.next.initial
            (run.next.word.bits[0]'hL) .lu)) := by
    have hs : Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt (.delay run.next.initial)
        run.next.word.bits 0=run.next.initial := rfl
    have hm : run.next.mode = run.mode := rfl
    simpa only [Fin.val_zero,hc,hs,hm,Position.translate,zero_add] using h0
  have hh := Tile.Construction.Passes.Fup.Links.head?_flatMap hL
    (fun c : Fin run.next.word.bits.length =>
      placed run.next.frame ((SourcePiece.delayStation run.next c).moves
        run.next.frame.turn)) hfirst
  simpa only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,
    List.flatMap_append,List.flatMap_map] using
      Tile.Construction.Passes.Fup.Links.head?_append_of hh

/-- One-frame source match of two *actual fully rendered DELAY* tiles.
    The exceptional gate renderer is preserved; the face here is north LO. -/
private theorem head_next_sLink (run : DelayRun)
    (hp : phaseOf run.key = run.generation % 32)
    (hL : 0 < run.next.word.bits.length) :
    SLink (emittedHeadLast run)
      (run.next.frame.place (pos (-1) 1 1),
        Tile.Construction.Passes.Out.OutgoingSource.delayTile run.next.frame.turn
          (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
            run.next.initial (run.next.word.bits[0]'hL) .lu)) := by
  have hf := next_frame run
  have hpar := next_parity run
  have hs := next_control run hp
  have hraw :
      (headTile run.mode run.parity run.key
        (nextLaunch run.mode run.parity run.key) (-1) 0
        finalHeadIndex) zp =
      some (nextLaunch run.mode run.parity run.key) := by
    exact Tile.Construction.Passes.Delay.HeadConsumer.head_final_output
      run.mode run.parity run.key finalHeadIndex
      (by simp [finalHeadIndex,Tile.Construction.Passes.Delay.HeadGeometry.head_length])
  have hin :
      (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
        run.next.initial (run.next.word.bits[0]'hL) .lu) zm =
      some (nextLaunch run.mode run.parity run.key) := by
    rw [hpar,←hs]
    rfl
  have hbond := Tile.Construction.Passes.Delay.StationParents.delay_frame_sLink
    run.frame (pos (-1) 18 0) (pos (-1) 18 1)
    (headTile run.mode run.parity run.key
      (nextLaunch run.mode run.parity run.key) (-1) 0 finalHeadIndex)
    (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.next.parity
      run.next.initial (run.next.word.bits[0]'hL) .lu)
    zp (by decide) (nextLaunch run.mode run.parity run.key) hraw
    (by simpa only [show zp.opposite=zm from by decide] using hin)
  have hpos : run.next.frame.place (pos (-1) 1 1)=run.frame.place (pos (-1) 18 1) := by
    rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext e
    fin_cases e <;> rfl
  have hturn : run.next.frame.turn=run.frame.turn := by rw [hf];rfl
  rw [hpos,hturn]
  exact hbond

private theorem idle_end (run : DelayRun) (ph : Nat) (hk : run.key=.idle ph) :
    Tile.Construction.Arm.Passes.delayEnd run=[SourcePiece.delayIdle run ph hk] := by
  unfold Tile.Construction.Arm.Passes.delayEnd
  split
  · rename_i ph' hcase
    have he : ph'=ph := DKey.idle.inj (hcase.symm.trans hk)
    subst ph'
    rfl
  · rename_i ph' bit first final hcase
    cases hcase.symm.trans hk
  · rename_i hcase
    cases hcase.symm.trans hk

private theorem tail_end (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first false)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) :
    Tile.Construction.Arm.Passes.delayEnd run=
      [SourcePiece.delayNew run ⟨ph,bit,first,false,hk⟩,
       SourcePiece.delayTail run ⟨ph,bit,first,false,hk⟩ hc] := by
  unfold Tile.Construction.Arm.Passes.delayEnd
  split <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
  rename_i ph' hcase
  have hbad := hk.symm.trans hcase
  cases hbad

/-- The original continuation metadata in each actual continuing branch. -/
private theorem continuing_passNext (run : DelayRun) (f : NativeFrame)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) :
    Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f=
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame) := by
  cases hk : run.key with
  | idle ph =>
    simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
        Tile.Construction.Arm.Passes.delayPieces,
      idle_end run ph hk,List.getLast?_append,List.getLast?_singleton,Option.some_or,
          Option.bind_some]
    rfl
  | deposit ph bit first final =>
    cases final with
    | false =>
      simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
          Tile.Construction.Arm.Passes.delayPieces,
        tail_end run ph bit first hk hc,List.getLast?_append,List.getLast?_cons_cons,
        List.getLast?_singleton,Option.some_or,Option.bind_some]
      rfl
    | true => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true] at hc
  | dormant => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true]
                  at hc

/-- The whole old generation ends at the emitted head, including after
actual deletion of the old prefix in the repaired deposit tail. -/
private theorem continuing_full_last (run : DelayRun)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
      placed run.frame (P.moves run.frame.turn)).getLast?=some (emittedHeadLast run) := by
  cases hk : run.key with
  | idle ph =>
    simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,
        idle_end run ph hk,
      List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.getLast?_append,
      idle_last run ph hk,Option.some_or]
  | deposit ph bit first final =>
    cases final with
    | false =>
      simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.delayPieces,
          tail_end run ph bit first hk hc,
        List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.getLast?_append,tail_last run ⟨ph,bit,first,false,hk⟩ hc,Option.some_or]
    | true => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true] at hc
  | dormant => simp only [hk,Tile.Construction.Passes.Delay.West.continuing,Bool.false_eq_true]
                  at hc

/-- The original At clause supplies the two exact scheduler facts. -/
private theorem scheduled_run_data
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
    {s idx i : Nat} (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨run.word,.delay run⟩ f) :
    f = run.frame ∧
      Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits ∧
      run.generation ≤
        Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
  have hcl := hA.2.2.2.2
  cases hs : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | dly j =>
      rw [hs] at hcl
      obtain ⟨r,hctx,hframe,_,_,_,hw,hG⟩ := hcl
      have hr : r = run := by
        have hk := congrArg RunContext.kind hctx
        simpa only [RunContext.kind,
          Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq] using hk.symm
      subst r
      refine ⟨hframe,?_,hG⟩
      rw [hw]
      exact Tile.Construction.Passes.Out.OutgoingEnvelope.stoppable_of_render _ _
  | out =>
      rw [hs] at hcl
      cases hcl.2.2.1
  | lift =>
      rw [hs] at hcl
      rcases hcl.2 with ⟨_,⟨p,hk⟩,_⟩ |
        ⟨_,⟨p,hk⟩,_⟩ | ⟨_,⟨p,hk⟩,_⟩ <;>
        cases hk
  | trv j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,⟨p,hk⟩,_⟩
      cases hk
  | tdm j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk
  | tdn =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk

/-- **Requested original complete-list seam**, for precisely an actual
    idle or nonfinal-deposit/tail scheduled generation. Key branches are
    identified by the *original* continuing Boolean; this is not an added
    port, header, geometry or future-registration premise. -/
theorem scheduled_delay_continuing_interpass
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
    {s idx i : Nat} (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨run.word,.delay run⟩ f)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
        some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame) ∧
      Seam
        ((Tile.Construction.Arm.Passes.passPieces
          ⟨run.word,.delay run⟩).flatMap fun P =>
            placed f (P.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces
          ⟨run.next.word,.delay run.next⟩).flatMap fun P =>
            placed run.next.frame (P.moves run.next.frame.turn)) := by
  obtain ⟨hf,hw,hG⟩ := scheduled_run_data run f hA
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hG hc
  have hp := continuing_phase run hw hlt
  have hL : 0 < run.next.word.bits.length := by
    rw [next_word_length]
    have hlen := hA.2.2.1
    have hscale := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change run.word.bits.length = _ at hlen
    omega
  refine ⟨continuing_passNext run f hc,?_⟩
  subst f
  intro a b ha hb
  rw [continuing_full_last run hc] at ha
  rw [next_full_first run hL] at hb
  cases ha
  cases hb
  exact head_next_sLink run hp hL

/-- The continuing branch of an actual original handoff, with the same
arbitrary successor object used by the arm recursion. -/
theorem scheduled_delay_continuing_of_next
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
        {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key=true)
    (ctx' : RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f=some
        (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  have h := scheduled_delay_continuing_interpass run f hA hc
  have hn := h.1.symm.trans hnext
  simp only
      [Option.some.injEq,Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
      at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact h.2

#check @scheduled_delay_continuing_interpass
#print axioms scheduled_delay_continuing_interpass
#check @scheduled_delay_continuing_of_next
#print axioms scheduled_delay_continuing_of_next

end
end Tile.Construction.Passes.Delay.ContinuationSeams