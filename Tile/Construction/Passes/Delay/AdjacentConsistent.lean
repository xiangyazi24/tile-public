/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Delay.DepositRepairGeometry
import Tile.Construction.Passes.Delay.StageGeometry
import Tile.Construction.Passes.Delay.Cube
import Tile.Construction.Arm.Parents
import Tile.Construction.Progress.ColoredOneStep
import Tile.Construction.Passes.Lift.CopyConsistent
import Tile.Construction.Passes.Delay.Generation
import Tile.Construction.Passes.Delay.Stage
import Tile.Construction.Arm.Passes
import Tile.Construction.Tower.PredSeams
import Tile.Construction.Passes.Delay.CrossConsistent
import Tile.Construction.Passes.Delay.ReturnParents

/-! Whole-pass position separation for original DELAY generations joined by
one or two actual source handoffs. The original passPieces, complete tiles
and native frames are retained. Source At and passNext produce the length,
control, continuation and frame facts used by the sharp repaired-prefix
bounds and the retained old-atlas membership adapters. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.AdjacentConsistent

open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.DepositRepairGeometry
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Fan.StructuralGuide (Pt)
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Out.OutgoingSource

/-! PART A. The two narrow source-corner lemmas.
    Only two flags and literal fixed corner constructors are split. -/

/-- Without the first-pass cap, the OLD source's excursion corners
    start at y=-1 or higher, for every legal positive offset. -/
private theorem old_nonfirst_y_lower (v : Int) (bit final : Bool)
    (hv : 1 ≤ v) :
    ∀ q ∈ excursionCorners 31 0 v bit false final, -1 ≤ q.2.1 := by
  cases bit <;> cases final <;>
    simp [excursionCorners] <;> omega

/-- The complete REPAIRED nonfirst corner list, including the inserted
    detour and the retained tail, has y>=2. -/
private theorem nonfirst_corners_y_lower (v : Int) (bit final : Bool)
    (hv : 1 ≤ v) :
    ∀ q ∈ corners v bit false final, 2 ≤ q.2.1 := by
  have hold :
      ∀ q ∈ (excursionCorners 31 0 v bit false final).map
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate, 2 ≤ q.2.1 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have hy := old_nonfirst_y_lower v bit final hv r hr
    simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
    omega
  have hhead :
      ∀ q ∈ ([(31,2,0),(32,2,0)] : List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤
          q.2.1 := by
    decide
  have hdet :
      ∀ q ∈
        (if final then
          [(51,v+4,3),(51,v+4+1,3),(51,v+4+1,1),(51,v+4,1)]
        else [(46,v+4+1,3),(46,v+4+1,1),(46,v+4,1)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤ q.2.1 := by
    cases final <;> simp <;> omega
  have htl :
      ∀ q ∈
        (if final then [] else
          [(31,5,1),(31,2,1),(31,2,5),(32,2,5),(32,8,5)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤ q.2.1 := by
    cases final <;> decide
  intro q hq
  simp only [corners,repairedExcursionCorners,List.mem_append] at hq
  rcases hq with (h0 | hm) | ht
  · exact hhead q h0
  · rcases hm with (hpre | hdetour) | hpost
    · exact hold q (List.mem_of_mem_take hpre)
    · exact hdet q hdetour
    · exact hold q (List.mem_of_mem_drop hpost)
  · exact htl q ht

/-- Sharp LOWER bound for the ACTUAL repaired prefix, at every source
    deposit with first=false; independent of parity, bit and final flag. -/
theorem repaired_points_nonfirst_y_lower
    (s : DState) (ph : Nat) (bit final : Bool)
    (hk : keyOf s = .deposit ph bit false final) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit false final,
      2 ≤ q.2.1 := by
  obtain ⟨hv0,hv1,_,_⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      s ph bit false final hk
  intro q hq
  unfold Tile.Construction.Passes.Delay.DepositRepairGeometry.points at hq
  let v : Int := depositOffset ph
  have hc :
      ∀ r ∈ corners v bit false final, 2 ≤ r.2.1 :=
    nonfirst_corners_y_lower v bit final hv0
  have hp :
      ∀ r ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
          (cleanCorners (corners v bit false final)),
        31 ≤ r.1 ∧ r.1 ≤ 52 ∧ 2 ≤ r.2.1 ∧ r.2.1 ≤ 24 := by
    apply Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds
    intro r hr
    have hc0 : r ∈ corners v bit false final :=
      Tile.Construction.Passes.Delay.Cube.mem_cleanCorners _ hr
    have hb := Tile.Construction.Passes.Delay.Cube.repaired_box v bit false final
      ⟨hv0,hv1⟩ (by intro hf; cases hf) r hc0
    exact ⟨hb.1,hb.2.1,hc r hc0,hb.2.2.2.1⟩
  exact (hp q hq).2.2.1

/-- The OLD source excursion (first=false,final=false) never rises
    beyond y=3 when its original offset v<=2. This is a constructor
    calculation; NOT an application of excursion_upper at U=5. -/
private theorem old_early_y_upper (v : Int) (bit : Bool) (hv : v ≤ 2) :
    ∀ q ∈ excursionCorners 31 0 v bit false false,
      q.2.1 ≤ 3 := by
  cases bit <;> simp [excursionCorners] <;> omega

/-- New detour reaches y=v+5<=7, restored tail y<=8,
    and translated original corners y<=6. -/
private theorem early_corners_y_upper (v : Int) (bit : Bool) (hv : v ≤ 2) :
    ∀ q ∈ corners v bit false false, q.2.1 ≤ 8 := by
  have hold :
      ∀ q ∈ (excursionCorners 31 0 v bit false false).map
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate, q.2.1 ≤ 8 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have hy := old_early_y_upper v bit hv r hr
    simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
    omega
  have hhead :
      ∀ q ∈ ([(31,2,0),(32,2,0)] : List Tile.Construction.Passes.Fan.StructuralGuide.Pt), q.2.1 ≤
          8 := by
    decide
  have hdet :
      ∀ q ∈
        ([(46,v+4+1,3),(46,v+4+1,1),(46,v+4,1)] :
            List Tile.Construction.Passes.Fan.StructuralGuide.Pt),
          q.2.1 ≤ 8 := by
    simp
    omega
  have htl :
      ∀ q ∈
        ([(31,5,1),(31,2,1),(31,2,5),(32,2,5),(32,8,5)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), q.2.1 ≤ 8 := by
    decide
  intro q hq
  simp only [corners,repairedExcursionCorners,List.mem_append] at hq
  rcases hq with (h0 | hm) | ht
  · exact hhead q h0
  · rcases hm with (hpre | hdetour) | hpost
    · exact hold q (List.mem_of_mem_take hpre)
    · exact hdet q (by simpa using hdetour)
    · exact hold q (List.mem_of_mem_drop hpost)
  · exact htl q (by simpa using ht)

/-- Sharp UPPER bound for the ACTUAL repaired continuing deposit prefix.
    The source-valid key excludes the exceptional first-pass cap when v<=2. -/
theorem repaired_points_early_y_upper
    (s : DState) (ph : Nat) (bit first : Bool)
    (hk : keyOf s = .deposit ph bit first false)
    (hv : depositOffset ph ≤ 2) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first false,
      q.2.1 ≤ 8 := by
  obtain ⟨hv0,hv1,hfirst,_⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      s ph bit first false hk
  have hf : first = false := by
    cases h : first with
    | false => rfl
    | true =>
        have he : depositOffset ph = 17 := hfirst h
        omega
  subst first
  intro q hq
  unfold Tile.Construction.Passes.Delay.DepositRepairGeometry.points at hq
  let v : Int := depositOffset ph
  have hc :
      ∀ r ∈ corners v bit false false, r.2.1 ≤ 8 :=
    early_corners_y_upper v bit hv
  have hp :
      ∀ r ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
          (cleanCorners (corners v bit false false)),
        31 ≤ r.1 ∧ r.1 ≤ 52 ∧ -12 ≤ r.2.1 ∧ r.2.1 ≤ 8 := by
    apply Tile.Construction.Passes.Delay.StageGeometry.polyline_xy_bounds
    intro r hr
    have hc0 : r ∈ corners v bit false false :=
      Tile.Construction.Passes.Delay.Cube.mem_cleanCorners _ hr
    have hb := Tile.Construction.Passes.Delay.Cube.repaired_box v bit false false
      ⟨hv0,hv1⟩ (by intro hf; cases hf) r hc0
    exact ⟨hb.1,hb.2.1,hb.2.2.1,hc r hc0⟩
  exact (hp q hq).2.2.2

/-! PART B. Stronger original-run semantic adapters.
    They use the actual passStart/stageRow/delta; there is NO extra
    header, independent word, or guessed state machine run. -/

private def statePhase (s : DState) : Nat :=
  match s.val with
  | .idle ph => ph.val
  | .output ph _ _ _ => ph.val

private def stateFirst (s : DState) : Bool :=
  match s.val with
  | .idle _ => false
  | .output _ first _ _ => first

private theorem delta_info (s : DState) (b : Bool) :
    statePhase (delta s b).2 = statePhase s ∧
    stateFirst (delta s b).2 = stateFirst s := by
  rcases s with ⟨v,hv⟩
  cases v <;> exact ⟨rfl,rfl⟩

private theorem run_info (s : DState) :
    ∀ w : List Bool,
      statePhase (Tile.Construction.Passes.Delay.Word.run s w).2 = statePhase s ∧
      stateFirst (Tile.Construction.Passes.Delay.Word.run s w).2 = stateFirst s
  | [] => ⟨rfl,rfl⟩
  | b :: w => by
      have hi := run_info (delta s b).2 w
      have hd := delta_info s b
      exact ⟨hi.1.trans hd.1, hi.2.trans hd.2⟩

private theorem start_phase (ph : Nat) (first : Bool) :
    statePhase (startOf ph first) = ph % 32 := by
  unfold startOf
  dsimp only
  split <;> rfl

private theorem start_first_false (ph : Nat) :
    stateFirst (startOf ph false) = false := by
  unfold startOf
  dsimp only
  split <;> simp [stateFirst]

private theorem passStart_phase (g : Nat) :
    statePhase (Tile.Construction.Passes.Delay.Word.passStart g) = g % 32 := by
  by_cases hg : g = 0
  · subst g
    exact start_phase 0 true
  · simp only [Tile.Construction.Passes.Delay.Word.passStart,hg,if_false]
    rw [start_phase,Nat.mod_mod]

private theorem passStart_first_false (g : Nat) (hg : 0 < g) :
    stateFirst (Tile.Construction.Passes.Delay.Word.passStart g) = false := by
  have hn : g ≠ 0 := by omega
  simp only [Tile.Construction.Passes.Delay.Word.passStart,hn,if_false]
  exact start_first_false (g % 32)

private theorem deposit_fields (s : DState)
    (ph : Nat) (bit first final : Bool)
    (hk : keyOf s = .deposit ph bit first final) :
    ph = statePhase s ∧ first = stateFirst s := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle q => simp [keyOf] at hk
  | output q f held seen =>
      simp only [keyOf] at hk
      split at hk
      · cases hk
      · cases hk
        exact ⟨rfl,rfl⟩

/-- Exact actual run phase, AND its later-generation first flag.
    This works even for malformed mathematical words; it does NOT
    claim a next run is scheduled or active. -/
theorem actual_run_deposit_info
    (run : DelayRun) (ph : Nat) (bit first final : Bool)
    (hk : run.key = .deposit ph bit first final) :
    ph = run.generation % 32 ∧
      (0 < run.generation → first = false) := by
  have hk' := hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at hk'
  change keyOf (Tile.Construction.Passes.Delay.Word.run
    (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).2 =
      .deposit ph bit first final at hk'
  have hf := deposit_fields _ ph bit first final hk'
  have hi := run_info (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)
  refine ⟨hf.1.trans (hi.1.trans (passStart_phase run.generation)),?_⟩
  intro hpos
  exact hf.2.trans
    (hi.2.trans (passStart_first_false run.generation hpos))

/-- Two ORIGINAL consecutive deposit runs imply the earlier original
    deposit excursion offset is <=2. This is the source 32-phase theorem
    plus phase preservation, NOT a 32-phase calculation in this file. -/
theorem actual_consecutive_deposit_offset
    (run : DelayRun)
    (ph ph' : Nat) (bit first bit' first' final' : Bool)
    (hk : run.key = .deposit ph bit first false)
    (hk' : run.next.key = .deposit ph' bit' first' final') :
    depositOffset ph ≤ 2 := by
  obtain ⟨hph,hout⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_phase
      run.finalState ph bit first false hk
  obtain ⟨hph',hout'⟩ :=
    Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_phase
      run.next.finalState ph' bit' first' final' hk'
  have h0 := (actual_run_deposit_info run ph bit first false hk).1
  have h1 := (actual_run_deposit_info run.next ph' bit' first' final' hk').1
  have hstep : ph' = (ph + 1) % 32 := by
    calc
      ph' = run.next.generation % 32 := h1
      _ = (run.generation + 1) % 32 := rfl
      _ = (run.generation % 32 + 1) % 32 := by omega
      _ = (ph + 1) % 32 := by rw [h0]
  have hnextOut : outputPhase
      (⟨(ph + 1) % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) = true := by
    have he : (⟨(ph + 1) % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) =
      ⟨ph',hph'⟩ := Fin.ext hstep.symm
    rw [he]
    exact hout'
  exact Tile.Construction.Passes.Delay.StageGeometry.consecutive_output_offset
    ⟨ph,hph⟩ hout hnextOut

/-- The original At clause supplies the exact run frame, generation, original
word length and stopping bound; none is an independent caller premise. -/
theorem at_delay_source_data
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
    {s idx i : Nat} (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨run.word,.delay run⟩ f) :
    f = run.frame ∧ run.generation = i ∧
      run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n ∧
      Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits ∧
      run.generation ≤
        Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
  have hcl := hA.2.2.2.2
  cases hs : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | dly j =>
      rw [hs] at hcl
      obtain ⟨r,hctx,hframe,_,hg,_,hw,hG⟩ := hcl
      have hr : r = run := by
        have hk := congrArg RunContext.kind hctx
        simpa only [RunContext.kind,
          Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq] using hk.symm
      subst r
      have hlen := hA.2.2.1
      change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
          run.generation).length = _ at hlen
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length] at hlen
      refine ⟨hframe,hg,hlen,?_,hG⟩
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


/-- Source frames of consecutive generations differ by exactly the native row pitch. -/
theorem next_frame (run : DelayRun) :
    run.next.frame = run.frame.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  have shift_shift (f : NativeFrame) (a b : Position 3) :
      (f.shift a).shift b = f.shift (a+b) :=
    congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
      (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)
  change run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*((run.generation+1:Nat):Int)) 0) =
    (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*(run.generation:Int)) 0)).shift
      (Tile.Checker.TreeStock.pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext k
  fin_cases k <;> simp [Tile.Checker.TreeStock.pos] <;> ring


/-- A physical source handoff between two DELAY contexts is exactly the
original generation successor; final deposits hand off to TRAVEL instead. -/
private theorem delay_source_next
    (piece : SourcePiece) (run run' : DelayRun) (f f' : NativeFrame)
    (hk : piece.context.kind = .delay run)
    (hn : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    run' = run.next ∧ f' = run.next.frame := by
  cases piece
  case delayIdle r ph key =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq,
      RunContext.mk.injEq,RunKind.delay.injEq] at hn
    exact ⟨hn.1.2.symm,hn.2.symm⟩
  case delayTail r dep cont =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq,
      RunContext.mk.injEq,RunKind.delay.injEq] at hn
    exact ⟨hn.1.2.symm,hn.2.symm⟩
  case delayNew r dep =>
    simp only [SourcePiece.handoff] at hn
    split at hn <;> simp at hn
  all_goals first
    | (simp [SourcePiece.context] at hk; done)
    | (simp [SourcePiece.handoff] at hn; done)

/-- The actual last-piece handoff pins the next DELAY run and its frame.
This is an implication from the retained source edge, not a successor-existence
claim for arbitrary runs. -/
theorem delay_next_eq
    (run run' : DelayRun) (f f' : NativeFrame)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    run' = run.next ∧ f' = run.frame.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_none] at hn; cases hn
  | some piece =>
    have hmem := List.mem_of_getLast? hl
    have hp := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) piece hmem
    have hh : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hn
    obtain ⟨hr,hf⟩ := delay_source_next piece run run' f f'
      (congrArg RunContext.kind hp) hh
    exact ⟨hr,hf.trans (next_frame run)⟩

#check delay_next_eq
#print axioms delay_next_eq
#check at_delay_source_data
#check next_frame
#print axioms at_delay_source_data
#print axioms next_frame
#check repaired_points_nonfirst_y_lower
#check repaired_points_early_y_upper
#check actual_run_deposit_info
#check actual_consecutive_deposit_offset
#print axioms repaired_points_nonfirst_y_lower
#print axioms repaired_points_early_y_upper
#print axioms actual_run_deposit_info
#print axioms actual_consecutive_deposit_offset


/-- Only the source idle/tail handoffs stay in DELAY. -/
private theorem delay_source_continuing
    (piece : SourcePiece) (run run' : DelayRun) (f f' : NativeFrame)
    (hk : piece.context.kind = .delay run)
    (hn : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    Tile.Construction.Passes.Delay.West.continuing run.key = true := by
  cases piece
  case delayIdle r ph key =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    rw [key]
    rfl
  case delayTail r dep cont =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    exact cont
  case delayNew r dep =>
    simp only [SourcePiece.handoff] at hn
    split at hn <;> simp at hn
  all_goals first
    | (simp [SourcePiece.context] at hk; done)
    | (simp [SourcePiece.handoff] at hn; done)

/-- An actual next-DELAY edge produces continuing, rather than assuming it. -/
theorem continuing_of_delay_next
    (run run' : DelayRun) (f f' : NativeFrame)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    Tile.Construction.Passes.Delay.West.continuing run.key = true := by
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_none] at hn; cases hn
  | some piece =>
    have hp := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) piece (List.mem_of_getLast? hl)
    have hh : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hn
    exact delay_source_continuing piece run run' f f' (congrArg RunContext.kind hp) hh

namespace LegacyAtlas

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StageGeometry
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.Construction.Arm.Passes

private abbrev LMove :=
  Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label
private abbrev SMove := Tile.Construction.Passes.Out.OutgoingSource.StringMove

/-- Source-only normalization, precisely one change of x origin.
    It is NOT another word, source emitter, or full-tile transformation. -/
def atlasSite (run : DelayRun) (p : Position 3) : Position 3 :=
  Position.translate
    (Tile.Construction.Passes.Delay.Stage.ofs (-32 * ((run.word.bits.length - 1 : Nat) : Int))
           (17 * (run.generation : Int))) p

private theorem source_length (run : DelayRun) :
    run.word.bits.length = run.original.bits.length := by
  exact Tile.Construction.Passes.Delay.Word.stageRow_length run.original.bits run.generation

private theorem source_key (run : DelayRun) :
    run.key =
      Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation :=
  Tile.Construction.Passes.Delay.Generation.run_key_eq run

private theorem source_parity (run : DelayRun) :
    run.parity = Tile.Construction.Passes.Delay.Stage.par run.entryParity run.generation := rfl

private theorem origin_coords (L : Nat) (c : Fin L) :
    columnOrigin L c.val = pos (32 * (c.val : Int)) 0 0 := by
  exact Tile.Construction.Dispatch.Cube.columnOrigin_coords L c.val c.isLt

/-- The actual forward column c, normalized in the old suffix atlas.
    A single coordinate identity, with L positive because c : Fin L. -/
private theorem station_coordinate (run : DelayRun)
    (c : Fin run.word.bits.length) (q : Position 3) :
    atlasSite run (Position.translate
       (columnOrigin run.word.bits.length c.val) q) =
      Position.translate
        (Tile.Construction.Passes.Delay.Stage.ofs (-32 * ((run.original.bits.length - 1 - c.val :
            Nat) : Int))
          (17 * (run.generation : Int))) q := by
  rw [origin_coords]
  have hl := source_length run
  have hc := c.isLt
  dsimp [atlasSite]
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, Tile.Construction.Passes.Delay.Stage.ofs, pos] <;> omega

/-- Actual source output at c is delta(stateAt(current prefix),read[c]).
    This is a generic arbitrary-list induction, not phase enumeration. -/
private theorem bitRun_at {State : Type}
    (δ : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool) (c : Nat) (hc : c < w.length),
    (bitRun δ s w).1[c]? =
      some (δ (Tile.Construction.Passes.Out.OutgoingSource.controlAt δ s w c) (w[c]'hc)).1 := by
  intro s w
  induction w generalizing s with
  | nil =>
      intro c hc
      simp at hc
  | cons b bs ih =>
      intro c hc
      cases c with
      | zero => simp [bitRun, Tile.Construction.Passes.Out.OutgoingSource.controlAt]
      | succ c =>
          have hc' : c < bs.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hc
          have hh := ih (δ s b).2 c hc'
          simpa [bitRun, Tile.Construction.Passes.Out.OutgoingSource.controlAt, List.take_succ_cons]
              using hh

/-- The next-stage row, at *this actual column*, is precisely the
    installed transition's written bit. No free output agreement. -/
private theorem stage_written_at (run : DelayRun)
    (c : Fin run.word.bits.length) :
    ((Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1))[c.val]?).getD false =
      (delta
        (Engine.stateAt (.delay run.initial) run.word.bits c.val)
        (run.word.bits[c.val]'c.isLt)).1 := by
  have hrun :
      Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1) =
        Engine.output (.delay run.initial) run.word.bits := by
    change
      (Tile.Construction.Passes.Delay.Word.run run.initial run.word.bits).1 =
        (bitRun delta run.initial run.word.bits).1
    rw [Tile.Construction.Passes.Delay.Generation.bitRun_delay_eq]
  rw [hrun]
  have ht := bitRun_at delta run.initial run.word.bits c.val c.isLt
  have he :
      (Engine.output (.delay run.initial) run.word.bits)[c.val]? =
        some (delta
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
          (run.word.bits[c.val]'c.isLt)).1 := by
    exact ht
  rw [he]
  rfl

private theorem station_read_write (run : DelayRun)
    (c : Fin run.word.bits.length) :
    Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits run.generation
         (run.original.bits.length - 1 - c.val) =
        run.word.bits[c.val]'c.isLt ∧
    Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits (run.generation+1)
         (run.original.bits.length - 1 - c.val) =
      (delta
        (Engine.stateAt (.delay run.initial) run.word.bits c.val)
        (run.word.bits[c.val]'c.isLt)).1 := by
  have hl := source_length run
  have hi : run.original.bits.length - 1 -
      (run.original.bits.length - 1 - c.val) = c.val := by omega
  constructor
  · unfold Tile.Construction.Passes.Delay.Stage.rowBit
    rw [hi]
    change ((run.word.bits[c.val]?).getD false) = _
    rw [List.getElem?_eq_getElem c.isLt, Option.getD_some]
  · unfold Tile.Construction.Passes.Delay.Stage.rowBit
    rw [hi]
    exact stage_written_at run c

/-- EXACT actual source station's move membership -> old StCell.
    Tiles remain the original `delayTile`; only fst is projected. -/
theorem station_to_StCell
    (run : DelayRun) (c : Fin run.word.bits.length)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayStation run c).moves j) :
    Tile.Construction.Passes.Delay.Stage.StCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  have hpos : u.1 ∈
      Tile.Construction.Passes.Delay.Positions.stationPositions run.parity b (delta s b).1 := by
    have hmem : u.1 ∈
        ((Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b).map
            Prod.fst) :=
      List.mem_map_of_mem hu
    have he := Tile.Construction.Passes.Delay.Positions.localMoves_positions run.mode run.parity s b
    change (Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b).map
        Prod.fst = _ at he
    rw [he] at hmem
    exact hmem
  obtain ⟨br,bw⟩ := station_read_write run c
  refine ⟨run.original.bits.length - 1 - c.val, by
      have hc := c.isLt
      rw [← source_length run] <;> omega,
    u.1, ?_, ?_⟩
  · change u.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions
      (Tile.Construction.Passes.Delay.Stage.par run.entryParity run.generation)
      (Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits run.generation
          (run.original.bits.length-1-c.val))
      (Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits (run.generation+1)
          (run.original.bits.length-1-c.val))
    rw [← source_parity run,br,bw]
    exact hpos
  · exact station_coordinate run c u.1

/-- Position-only translation for any old source move. -/
private theorem mem_translated
    (xs : List LMove) (v : Position 3)
    (m : LMove)
    (hm : m ∈ xs.map (Tile.Checker.FiniteSingletonTrace.translateMove v)) :
    ∃ q ∈ xs.map Prod.fst, m.1 = Position.translate v q := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact ⟨u.1, List.mem_map_of_mem hu, rfl⟩

/-- One algebraic normalization, reused for prefix/fork/segment/head.
    The expression is source x, not a moved tile label. -/
private theorem shift_to_atlas (run : DelayRun) (a k : Nat)
    (ha : a + k = run.word.bits.length - 1)
    (q : Position 3) :
    atlasSite run (Position.translate (pos (32*(a : Int)) 0 0) q) =
       Position.translate (Tile.Construction.Passes.Delay.Stage.ofs (-32*(k : Int))
          (17*(run.generation : Int))) q := by
  have hn := source_length run
  dsimp [atlasSite, Tile.Construction.Passes.Delay.Stage.ofs]
  funext d
  fin_cases d <;>
    simp [pos, Position.translate_apply] <;>
    omega

/-- The old route's original prefix (only when emitted by delayIdle),
    using the actual original prefixPiece_shift theorem. -/
private theorem old_prefix_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈ prefixPiece run.mode run.parity run.key
      (32*(run.word.bits.length : Int)-1) 0) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) := by
  have hh := Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift
    run.mode run.parity run.key
    (32*(run.word.bits.length : Int)-1)
  have he : (32*(run.word.bits.length : Int)-1)-31 =
      32*((run.word.bits.length - 1 : Nat) : Int) := by
    omega
  rw [hh, he] at hm
  obtain ⟨q,hq,hpos⟩ := mem_translated _ _ _ hm
  refine ⟨q, ?_, ?_⟩
  · change q ∈ prefixGeom (Tile.Construction.Passes.Delay.Word.passKey run.original.bits
       run.generation)
    rw [← source_key run]
    simp only [prefixGeom, hcont, ↓reduceIte,
      List.mem_append]
    left
    simpa only [Tile.Construction.Passes.Delay.StageGeometry.prefixPiece_positions] using hq
  · rw [hpos]
    simpa using shift_to_atlas run (run.word.bits.length-1) 0
      (by omega) q

/-- The fork actually emitted between original prefix and old segment 0. -/
private theorem old_fork_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
      (atlasSite run (pos (32*(run.word.bits.length : Int)-1) 8 5)) := by
  refine ⟨pos 31 8 5, ?_, ?_⟩
  · change pos 31 8 5 ∈
      prefixGeom (Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation)
    rw [← source_key run]
    simp [prefixGeom,hcont]
  · have hx : 32*(run.word.bits.length : Int)-1 =
        32*((run.word.bits.length - 1 : Nat) : Int)+31 := by
      omega
    rw [hx]
    funext d
    fin_cases d <;> simp [atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
                        Position.translate_apply,pos] <;> omega

/-- Source segment at j=i+1, in the old retained reversed index sequence.
    Its old first flag is exactly the atlas i=0 flag. -/
private theorem old_segment_atlas (run : DelayRun) (i : Nat)
    (hi : i < run.word.bits.length)
    (m : LMove)
    (hm : m ∈ segmentPiece run.mode run.parity run.key
      (decide (i+1=run.word.bits.length)) (32*((i+1 : Nat) : Int)-1) 0) :
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
      (atlasSite run m.1) := by
  have hshift := Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift
    run.mode run.parity run.key
    (decide (i+1=run.word.bits.length))
    (32*((i+1 : Nat) : Int)-1)
  have hx : (32*((i+1 : Nat) : Int)-1)-31 = 32*(i : Int) := by omega
  rw [hshift,hx] at hm
  obtain ⟨q,hq,hpos⟩ := mem_translated _ _ _ hm
  refine ⟨run.original.bits.length-1-i, ?_, q, ?_, ?_⟩
  · rw [← source_length run]
    omega
  · have hq' : q ∈ segmentPositions (decide (i+1=run.word.bits.length)) := by
      rw [← Tile.Construction.Passes.Delay.SegmentGeometry.segmentPiece_positions]
      exact hq
    change q ∈ (if run.original.bits.length-1-i=0 then segGeomF else segGeomM)
    rw [← source_length run]
    by_cases hf : i+1=run.word.bits.length
    · have hz : run.word.bits.length-1-i=0 := by omega
      simpa only [hf,decide_true,if_pos hz] using hq'
    · have hz : run.word.bits.length-1-i≠0 := by omega
      simpa only [hf,decide_false,if_neg hz] using hq'
  · rw [hpos]
    rw [← source_length run]
    exact shift_to_atlas run i (run.word.bits.length-1-i)
      (by omega) q

/-- The head remains the actual original headPiece at x=-1. -/
private theorem old_head_atlas (run : DelayRun)
    (m : LMove)
    (hm : m ∈ headPiece run.mode run.parity run.key
      (nextLaunch run.mode run.parity run.key) (-1) 0) :
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
      (atlasSite run m.1) := by
  have hq : m.1 ∈ headGeom := by
    rw [← Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions]
    exact List.mem_map_of_mem hm
  refine ⟨m.1,hq,?_⟩
  dsimp [atlasSite, Tile.Construction.Passes.Delay.Stage.ofs]
  rw [source_length]

/-- The LITERAL source fork + reversed segments + head from
    Tile.Construction.Passes.Delay.Cube.drop_continuing; no fabricated successor or gate. -/
private theorem old_rest_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈
      ([(pos (32*(run.word.bits.length : Int)-1) 8 5,
          tailForkTile run.mode run.parity run.key)] ++
      ((List.range run.word.bits.length).reverse.flatMap fun i =>
        segmentPiece run.mode run.parity run.key
          (decide (i+1=run.word.bits.length))
          (32*((i+1 : Nat) : Int)-1) 0) ++
      headPiece run.mode run.parity run.key
        (nextLaunch run.mode run.parity run.key) (-1) 0)) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
        (atlasSite run m.1) := by
  simp only [List.mem_append,List.mem_singleton] at hm
  rcases hm with (rfl | hm) | hm
  · exact Or.inl (old_fork_atlas run hL hcont)
  · obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hm
    have hi' : i < run.word.bits.length :=
      List.mem_range.mp (List.mem_reverse.mp hi)
    exact Or.inr (Or.inl (old_segment_atlas run i hi' m hs))
  · exact Or.inr (Or.inr (old_head_atlas run m hm))

/-- The source has a true prefix and a legal route key, as given by
    the incoming actual At in the public theorem. -/
private theorem continue_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈ continuingPiece run.mode run.parity run.key
      0 0 run.word.bits.length) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
        (atlasSite run m.1) := by
  rcases Tile.Construction.Passes.Delay.Cube.mem_continuing run.mode run.parity
      run.key run.word.bits.length hm with hp | hr
  · exact Or.inl (old_prefix_atlas run hL hcont m (by
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hp))
  · exact old_rest_atlas run hL hcont m (by simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
                                              using hr)

/-- The *entire actual idle route* is included in the old atlas.
    This is not a claim about any repaired deposit prefix. -/
theorem delayIdle_to_RoundCell
    (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayIdle run phase key).moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  have hlt : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits :=
    Tile.Construction.Passes.Delay.Generation.lt_of_idle run hw hg key
  have hc : Tile.Construction.Passes.Delay.West.continuing run.key = true := by
    rw [key]; rfl
  simp only [SourcePiece.moves] at hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  have hu' : u ∈ continuingPiece run.mode run.parity run.key
      0 0 run.word.bits.length := by
    rw [key]
    exact hu
  have hL : 0 < run.word.bits.length := by rw [source_length]; have := hw.2; omega
  have hh := continue_atlas run hL hc u hu'
  right; left
  exact ⟨hlt,hh⟩

/-- The *actual retained tail*, after the original prefix deletion.
    Uses the checked drop_continuing lemma. -/
theorem delayTail_to_RoundCell
    (run : DelayRun)
    (deposit : ∃ ph bit first final,
      run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayTail run deposit continuing).moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  have hlt : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits :=
    Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg continuing
  simp only [SourcePiece.moves] at hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hu
  have hL : 0 < run.word.bits.length := by rw [source_length]; have := hw.2; omega
  have hh := old_rest_atlas run hL continuing u (by simpa
                                                      [sub_eq_add_neg,add_comm,add_left_comm,
                                                      add_assoc] using hu)
  right; left
  exact ⟨hlt,hh⟩

/-- The predicate does not create an alternate emitted list; it simply
    distinguishes old constructors of an actual member of delayPieces.
    delayNew fails this predicate. -/
def OldConstructor : SourcePiece → Prop
  | .delayStation _ _ | .delayIdle _ _ _ | .delayTail _ _ _ => True
  | _ => False

/-- The public entry is membership in the ACTUAL emitted delayPieces,
    not a free atlas-membership premise. -/
theorem emitted_old_to_round
    (run : DelayRun) (P : SourcePiece)
    (hP : P ∈ delayPieces run) (hOld : OldConstructor P)
    (j : Fin 4) (m : SMove) (hm : m ∈ P.moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  unfold delayPieces at hP
  rcases List.mem_append.mp hP with hs | he
  · obtain ⟨c,hc,hP⟩ := List.mem_map.mp hs
    subst P
    exact Or.inl (station_to_StCell run c j m hm)
  · unfold delayEnd at he
    split at he
    · simp only [List.mem_singleton] at he
      subst P
      exact delayIdle_to_RoundCell run _ _ j m hm hw hg
    · rcases List.mem_cons.mp he with hnew | htail
      · subst P; cases hOld
      · split at htail
        · simp only [List.mem_singleton] at htail
          subst P
          exact delayTail_to_RoundCell run _ _ j m hm hw hg
        · simp at htail
    · simp at he


#check station_to_StCell
#check delayIdle_to_RoundCell
#check delayTail_to_RoundCell
#check emitted_old_to_round
#print axioms station_to_StCell
#print axioms delayIdle_to_RoundCell
#print axioms delayTail_to_RoundCell
#print axioms emitted_old_to_round


private theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

/-- Rebase a physical collision in two genuine consecutive source frames
into a collision in the same old stage atlas. No tile is changed. -/
private theorem next_atlas_eq (run : DelayRun) (m t : SMove)
    (he : run.frame.place m.1 = run.next.frame.place t.1) :
    atlasSite run m.1 = atlasSite run.next t.1 := by
  change (run.entryFrame.shift (pos 0 (17*(run.generation:Int)) 0)).place m.1 =
    (run.entryFrame.shift (pos 0 (17*((run.generation+1:Nat):Int)) 0)).place t.1 at he
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place,
      Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj run.entryFrame he
  have hlen : run.next.word.bits.length = run.word.bits.length := by
    rw [source_length,source_length]
    rfl
  unfold atlasSite
  rw [hlen]
  funext d
  have hd := congrFun hp d
  fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Stage.ofs,pos,Position.translate_apply,DelayRun.next]
        at * <;> omega

/-- Retained old components of two actual consecutive DELAY passes are
position-disjoint. The original edge, At and exact emitted memberships supply
all atlas hypotheses. Repaired deposit prefixes are intentionally excluded. -/
theorem adjacent_old_positions_ne
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run run' : DelayRun) (f f' : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hn : passNext ⟨run.word,.delay run⟩ f = some (.outgoing ⟨run'.word,.delay run'⟩ f'))
    (P Q : SourcePiece) (hP : P ∈ delayPieces run) (hQ : Q ∈ delayPieces run')
    (hoP : OldConstructor P) (hoQ : OldConstructor Q)
    (m t : SMove) (hm : m ∈ P.moves f.turn) (ht : t ∈ Q.moves f'.turn) :
    f.place m.1 ≠ f'.place t.1 := by
  obtain ⟨hf,_,_,hw,hg⟩ := at_delay_source_data run f hA
  have hc := continuing_of_delay_next run run' f f' hn
  obtain ⟨hr,hfr⟩ := delay_next_eq run run' f f' hn
  subst run'
  have hfr' : f' = run.next.frame := hfr.trans (next_frame run).symm
  subst f
  subst f'
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg hc
  have hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := by
    change run.generation+1 ≤ _
    exact hlt
  have hw' : Tile.Construction.Passes.Delay.Generation.Stoppable run.next.original.bits := hw
  have ha := emitted_old_to_round run P hP hoP _ m hm hw hg
  have hb := emitted_old_to_round run.next Q hQ hoQ _ t ht hw' hg'
  intro he
  have he' := next_atlas_eq run m t (by simpa only [next_frame] using he)
  rw [← he'] at hb
  exact Tile.Construction.Passes.Delay.Stage.round_apart hw.1 hw.2
      (by change run.generation < run.generation+1; omega)
    hg' ha hb

#check adjacent_old_positions_ne
#print axioms adjacent_old_positions_ne

end LegacyAtlas


/-- The existing old atlas has no cell below its ordinary row bound on a
noninitial original generation. -/
private theorem round_y_lower (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (hpos : 0 < run.generation) (c : Position 3)
    (hc : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.generation c) :
    17*(run.generation:Int)-1 ≤ c 1 := by
  have tr (k : Nat) (q : Position 3)
      (he : c = Position.translate (Tile.Construction.Passes.Delay.Stage.ofs (-32*(k:Int))
        (17*(run.generation:Int))) q) (hy : -1 ≤ q 1) :
      17*(run.generation:Int)-1 ≤ c 1 := by
    have hh := congrFun he (1 : Fin 3)
    simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
        Position.translate_apply] at hh
    omega
  rcases hc with hs | hr
  · obtain ⟨k,hk,q,hq,he⟩ := hs
    exact tr k q he (Tile.Construction.Passes.Delay.Stage.st_bound _ _ _ q hq).2.2.1
  · rcases hr with ⟨hlt,hpre | hseg | hhead⟩ | ⟨hlast,hz⟩
    · obtain ⟨q,hq,he⟩ := hpre
      have hb := Tile.Construction.Passes.Delay.StageGeometry.prefix_bound
        (Tile.Construction.Passes.Delay.Stage.passState run.original.bits run.generation) q hq
      have hy := Tile.Construction.Passes.Delay.Stage.pre_ylo hw.1 hw.2 hg (by omega)
      have hqlo := hb.2.2.1
      change (if (Tile.Construction.Passes.Delay.Word.passKey run.original.bits
          run.generation).first
        then (-15:Int) else -1) ≤ q 1 at hqlo
      exact tr 0 q he (hy.trans hqlo)
    · obtain ⟨k,hk,q,hq,he⟩ := hseg
      have hb : Tile.Construction.Passes.Delay.StageGeometry.Bounded (-1)
          (if k=0 then segGeomF else segGeomM) := by
        split
        · exact (Tile.Construction.Passes.Delay.Stage.route_bound).1
        · exact (Tile.Construction.Passes.Delay.Stage.route_bound).2.1
      exact tr k q he (hb q hq).2.2.1
    · obtain ⟨q,hq,he⟩ := hhead
      exact tr (run.original.bits.length-1) q he
        ((Tile.Construction.Passes.Delay.Stage.route_bound).2.2 q hq).2.2.1
    · obtain ⟨q,hq,he⟩ := hz
      have hb := Tile.Construction.Passes.Delay.StageGeometry.gate_bound
        (Tile.Construction.Passes.Delay.Stage.passState run.original.bits run.generation) q hq
      exact tr 0 q he hb.2.2.1

/-- The repaired prefix of a noninitial original generation has y>=2.
Its original key and installed point-list membership produce the bound. -/
private theorem new_move_nonfirst_y_lower (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hg : 0 < run.generation) (hL : 0 < run.word.bits.length)
    (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) : 2 ≤ m.1 1 := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ph,bit,first,final,hkey⟩ := dep
  have hf := (actual_run_deposit_info run ph bit first final hkey).2 hg
  subst first
  have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (depositParams run ⟨ph,bit,false,final,hkey⟩) =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit false final := by
    have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key
        (depositParams run ⟨ph,bit,false,final,hkey⟩) = .deposit ph bit false final := hkey
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hk']
  let q := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
    (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (depositParams run ⟨ph,bit,false,final,hkey⟩)) i
  have hq0 : q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (depositParams run ⟨ph,bit,false,final,hkey⟩) := List.getElem_mem i.isLt
  have hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit false final :=
    Eq.mp (congrArg (fun xs => q ∈ xs) hpts) hq0
  have hy := repaired_points_nonfirst_y_lower run.finalState ph bit final hkey q hq
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simpa only [q,Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,Position.translate_apply,
    Tile.Checker.TreeStock.pos,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,
    Matrix.cons_val_zero,zero_add] using hy

/-- Every actual emitted piece of a later generation lies above y=-1.
The old atlas handles S/B; the actual repaired-prefix bound handles N. -/
private theorem later_piece_y_lower (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (hpos : 0 < run.generation) (P : SourcePiece)
    (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run) (j : Fin 4)
    (m : StringMove) (hm : m ∈ P.moves j) : -1 ≤ m.1 1 := by
  by_cases ho : LegacyAtlas.OldConstructor P
  · have ha := LegacyAtlas.emitted_old_to_round run P hP ho j m hm hw hg
    have hy := round_y_lower run hw hg hpos _ ha
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
      Tile.Checker.TreeStock.pos,Position.translate_apply] at hy
    omega
  · have hctx := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) P hP
    have hk := congrArg RunContext.kind hctx
    cases P
    case delayNew r dep =>
      simp only [SourcePiece.context,RunKind.delay.injEq] at hk
      subst r
      have hL : 0 < run.word.bits.length := by
        rw [LegacyAtlas.source_length]
        have := hw.2
        omega
      have hy := new_move_nonfirst_y_lower run dep hpos hL j m hm
      omega
    all_goals first
      | (simp [LegacyAtlas.OldConstructor] at ho; done)
      | (simp [SourcePiece.context] at hk; done)



/-- Two real DELAY continuation edges separate every source move of the
first and third original generations. Both repaired prefixes and retained
old components are included, with their complete source tiles unchanged. -/
theorem gap_two_piece_positions_ne
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame))
    (hn' : Tile.Construction.Arm.Passes.passNext ⟨run.next.word,.delay run.next⟩ run.next.frame =
      some (.outgoing ⟨run.next.next.word,.delay run.next.next⟩ run.next.next.frame))
    (P Q : SourcePiece) (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run)
    (hQ : Q ∈ Tile.Construction.Arm.Passes.delayPieces run.next.next)
    (m t : StringMove) (hm : m ∈ P.moves f.turn)
    (ht : t ∈ Q.moves run.next.next.frame.turn) :
    f.place m.1 ≠ run.next.next.frame.place t.1 := by
  obtain ⟨hf,_,_,hw,hg⟩ := at_delay_source_data run f hA
  have hc := continuing_of_delay_next run run.next f run.next.frame hn
  have hc' := continuing_of_delay_next run.next run.next.next run.next.frame run.next.next.frame hn'
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg hc
  have hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := hlt
  have hlt' := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run.next hw hg' hc'
  have hg'' : run.next.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := hlt'
  have hly := later_piece_y_lower run.next.next hw hg''
    (by change 0 < run.generation+1+1; omega) Q hQ _ t ht
  have hL : 1 ≤ run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hctx := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
    (by intro r hr; cases RunKind.delay.inj hr; rfl) P hP
  have hb := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run
      (congrArg RunContext.kind hctx) hL _ hm
  have huy : m.1 1 ≤ 25 := hb.2.2.2.1
  intro he
  rw [hf] at he
  change (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*(run.generation:Int)) 0)).place
      m.1 =
    (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*((run.generation+1+1:Nat):Int))
        0)).place t.1 at he
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place,
      Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := LegacyAtlas.place_inj run.entryFrame he
  have hy := congrFun hp (1 : Fin 3)
  simp [Tile.Checker.TreeStock.pos] at hy
  omega

#check gap_two_piece_positions_ne
#print axioms gap_two_piece_positions_ne


/-- The exact complete emitted pass lists two real DELAY generations apart
have disjoint positions, including both repaired N and retained S/B pieces. -/
theorem gap_two_positions_disjoint
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame))
    (hn' : Tile.Construction.Arm.Passes.passNext ⟨run.next.word,.delay run.next⟩ run.next.frame =
      some (.outgoing ⟨run.next.next.word,.delay run.next.next⟩ run.next.next.frame)) :
    List.Disjoint
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.next.next.word,.delay run.next.next⟩).flatMap
          fun Q =>
        Tile.Construction.Intake.DeliveryMoves.placed run.next.next.frame
          (Q.moves run.next.next.frame.turn)).map Prod.fst) := by
  intro x hx hx'
  simp only [List.map_flatMap,Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,
    Function.comp_def,List.mem_flatMap,List.mem_map] at hx hx'
  obtain ⟨P,hP,m,hm,he⟩ := hx
  obtain ⟨Q,hQ,t,ht,he'⟩ := hx'
  exact gap_two_piece_positions_ne run f hA hn hn' P Q hP hQ m t hm ht
    (he.trans he'.symm)

#check gap_two_positions_disjoint
#print axioms gap_two_positions_disjoint


/-! The mixed-prefix comparison uses only the east boundary of the original
station shapes and the first original reset segment. Interior station rows,
word widths and generation phases remain symbolic. -/
private theorem station_east_y (p : Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w,
      q 0 = 31 → 1 ≤ q 1 ∧ q 1 ≤ 9 := by
  have hr : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.readerPositions b, q 0 ≤ 7 := by
    cases b <;> decide
  have hs : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.nativeStorePositions p b w, q 0 ≤ 7 := by
    cases p <;> cases b <;> cases w <;> decide
  have ht : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.nativeReturnPositions p w, q 0 ≤ 7 := by
    cases p <;> cases w <;> decide
  have hg : ∀ q ∈ Tile.Construction.Passes.Delay.Positions.guidePositions, 1 ≤ q 1 ∧ q 1 ≤ 9 := by
    decide
  intro q hq hx
  simp only [Tile.Construction.Passes.Delay.Positions.stationPositions,List.mem_append,
      List.mem_singleton,
    or_assoc] at hq
  rcases hq with hq | hq | hq | hq | hq
  · have := hr q hq; omega
  · have := hs q hq; omega
  · have := ht q hq; omega
  · exact hg q hq
  · subst q; decide

private theorem first_segment_y_upper :
    ∀ q ∈ Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions true,
      q 1 ≤ 18 := by
  decide

/-- The idle phase does not change the original tail's position list. -/
private theorem idle_prefix_bounds (ph : Nat) (q : Position 3)
    (hq : q ∈ prefixGeom (.idle ph)) : q 0 ≤ 32 ∧ 2 ≤ q 1 := by
  have h : ∀ q ∈ prefixGeom (.idle 0), q 0 ≤ 32 ∧ 2 ≤ q 1 := by decide
  exact h q hq

/-- In the rightmost source strip, retained old components of a nonfinal
generation lie below y=19. The old final gate is excluded by the actual bound. -/
private theorem round_right_y_upper (run : DelayRun)
    (hg : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (c : Position 3)
    (hc : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.generation c)
    (hx : 31 ≤ c 0) : c 1 ≤ 17*(run.generation:Int)+18 := by
  have tr (k : Nat) (q : Position 3)
      (he : c = Position.translate (Tile.Construction.Passes.Delay.Stage.ofs (-32*(k:Int))
        (17*(run.generation:Int))) q) (hy : q 1 ≤ 18) :
      c 1 ≤ 17*(run.generation:Int)+18 := by
    have hh := congrFun he (1 : Fin 3)
    simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
        Position.translate_apply] at hh
    omega
  rcases hc with hs | hr
  · obtain ⟨k,hk,q,hq,he⟩ := hs
    have hb := Tile.Construction.Passes.Delay.StageBoxes.station_rect _ _ _ q hq
    simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
        Tile.Construction.Passes.Delay.StageBoxes.stationRect] at hb
    have hcx := congrFun he (0 : Fin 3)
    simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
        Position.translate_apply] at hcx
    have heast : q 0 = 31 := by omega
    have hy := station_east_y _ _ _ q hq heast
    exact tr k q he (by omega)
  · rcases hr with ⟨hlt,hpre | hseg | hhead⟩ | ⟨hlast,hz⟩
    · obtain ⟨q,hq,he⟩ := hpre
      have hy := Tile.Construction.Passes.Delay.StagePrefixNear.continuing_prefix_upper
        (Tile.Construction.Passes.Delay.Stage.passState run.original.bits run.generation) q hq
      exact tr 0 q he hy
    · obtain ⟨k,hk,q,hq,he⟩ := hseg
      have hb := Tile.Construction.Passes.Delay.StageBoxes.segment_rect (decide (k=0)) q
        (by by_cases hk0 : k=0 <;> simpa [hk0,segGeomF,segGeomM] using hq)
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hb
      have hcx := congrFun he (0 : Fin 3)
      simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
          Position.translate_apply] at hcx
      have hk0 : k=0 := by omega
      subst k
      have hq' : q ∈ Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions true := by
          simpa using hq
      exact tr 0 q he (first_segment_y_upper q hq')
    · obtain ⟨q,hq,he⟩ := hhead
      have hb := Tile.Construction.Passes.Delay.StageBoxes.head_rect q hq
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.headRect] at hb
      have hcx := congrFun he (0 : Fin 3)
      simp [Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
          Position.translate_apply] at hcx
      omega
    · omega

#print axioms station_east_y
#print axioms first_segment_y_upper


/-- Transfer a point-y fact through the original repaired emitter. Its
last-column translation has zero y offset; the full tile is retained. -/
private theorem new_move_y_transfer (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hL : 0 < run.word.bits.length) (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) (P : Int → Prop)
    (h : ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams run dep),
        P q.2.1) :
    P (m.1 1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have hb := h _ (List.getElem_mem i.isLt)
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simpa only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,Position.translate_apply,
    Tile.Checker.TreeStock.pos,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,
    Matrix.cons_val_zero,zero_add] using hb

private theorem new_move_y_upper (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hL : 0 < run.word.bits.length) (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) : m.1 1 ≤ 24 := by
  apply new_move_y_transfer run dep hL j m hm (fun y => y ≤ 24)
  obtain ⟨ph,bit,first,final,hkey⟩ := dep
  have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (depositParams run ⟨ph,bit,first,final,hkey⟩) =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
    have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key
        (depositParams run ⟨ph,bit,first,final,hkey⟩) = .deposit ph bit first final := hkey
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hk']
  rw [hpts]
  obtain ⟨hv0,hv1,hfirst,_⟩ := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
    run.finalState ph bit first final hkey
  have hb : ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final,
      Tile.Construction.Passes.Delay.Cube.InBox 31 52 (-12) 24 (-3) 5 q :=
    Tile.Construction.Passes.Delay.Cube.polyline_box _ (fun q hq =>
      Tile.Construction.Passes.Delay.Cube.repaired_box _ bit first final ⟨hv0,hv1⟩ hfirst q
        (Tile.Construction.Passes.Delay.Cube.mem_cleanCorners _ hq))
  intro q hq
  exact (hb q hq).2.2.2.1

private theorem new_move_early_y_upper (run : DelayRun)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key = .deposit ph bit first false)
    (hv : depositOffset ph ≤ 2)
    (hL : 0 < run.word.bits.length) (j : Fin 4) (m : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves j) : m.1 1 ≤ 8 := by
  apply new_move_y_transfer run dep hL j m hm (fun y => y ≤ 8)
  have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams run dep) =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first false := by
    have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key (depositParams run dep) =
        .deposit ph bit first false := hk
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hk']
  rw [hpts]
  exact repaired_points_early_y_upper run.finalState ph bit first hk hv



/-- Retained old components cannot meet a repaired prefix one real source
generation later: the right strip is below 19 while the later N starts at 19. -/
private theorem old_next_new_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (m : StringMove)
    (ha : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.generation
      (LegacyAtlas.atlasSite run m.1))
    (dep : ∃ ph bit first final, run.next.key = .deposit ph bit first final)
    (t : StringMove) (ht : t ∈ (SourcePiece.delayNew run.next dep).moves run.next.frame.turn) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  have hlen : run.next.word.bits.length = run.word.bits.length := by
    rw [LegacyAtlas.source_length,LegacyAtlas.source_length]
    rfl
  have hL : 0 < run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hL' : 0 < run.next.word.bits.length := by omega
  have hs := Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices run.next dep _ hL' t
      ht
  have hyN := new_move_nonfirst_y_lower run.next dep
    (by change 0 < run.generation+1; omega) hL' _ t ht
  intro he
  have he' := LegacyAtlas.next_atlas_eq run m t he
  have hcX : 31 ≤ LegacyAtlas.atlasSite run m.1 0 := by
    rw [he']
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
      Position.translate_apply]
    have hsX := hs.1
    rw [hlen] at hsX
    omega
  have hb := round_right_y_upper run hg _ ha hcX
  have hy := congrFun he' (1 : Fin 3)
  simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
    Position.translate_apply,DelayRun.next] at hy hb
  omega



/-- Against a later idle round, N is separated from stations and the old
prefix by its two left slices, and from segments/head by y<=24 versus y>=25. -/
private theorem new_next_idle_old_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (ph' : Nat) (hk' : run.next.key = .idle ph')
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (m : StringMove) (hm : m ∈ (SourcePiece.delayNew run dep).moves run.frame.turn)
    (t : StringMove)
    (hb : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.next.generation
      (LegacyAtlas.atlasSite run.next t.1)) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  have hL : 0 < run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hs := Tile.Construction.Passes.Delay.CrossConsistent.repaired_new_slices run dep _ hL m hm
  have hmy := new_move_y_upper run dep hL _ m hm
  have hlt' := Tile.Construction.Passes.Delay.Generation.lt_of_idle run.next hw hg' hk'
  intro he
  have he' := LegacyAtlas.next_atlas_eq run m t he
  rcases hb with hst | hr
  · obtain ⟨k,hk,q,hq,hpos⟩ := hst
    have hqbox := Tile.Construction.Passes.Delay.StageBoxes.station_rect _ _ _ q hq
    simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
        Tile.Construction.Passes.Delay.StageBoxes.stationRect] at hqbox
    have hqx := congrFun (he'.trans hpos) (0 : Fin 3)
    have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
      Position.translate_apply,DelayRun.next] at hqx hqy
    have hx : m.1 0 = 32*(run.word.bits.length:Int)-1 := by omega
    have hqe : q 0 = 31 := by omega
    have hyN := (hs.2.1 hx).2
    have hyQ := (station_east_y _ _ _ q hq hqe).1
    omega
  · rcases hr with ⟨hlt,hpre | hseg | hhead⟩ | ⟨hlast,hz⟩
    · obtain ⟨q,hq,hpos⟩ := hpre
      have hq' : q ∈ prefixGeom (.idle ph') := by
        have hekey : Tile.Construction.Passes.Delay.Word.passKey run.original.bits
            run.next.generation = .idle ph' :=
          (LegacyAtlas.source_key run.next).symm.trans hk'
        rw [hekey] at hq
        exact hq
      have hqb := idle_prefix_bounds ph' q hq'
      have hqx := congrFun (he'.trans hpos) (0 : Fin 3)
      have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
      simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
          Tile.Checker.TreeStock.pos,
        Position.translate_apply,DelayRun.next] at hqx hqy
      have hxe : m.1 0 = 32*(run.word.bits.length:Int)-1 ∨
          m.1 0 = 32*(run.word.bits.length:Int) := by omega
      rcases hxe with hx | hx
      · have hyN := (hs.2.1 hx).2; omega
      · have hyN := (hs.2.2 hx).2; omega
    · obtain ⟨k,hk,q,hq,hpos⟩ := hseg
      have hq' : q ∈ Tile.Construction.Passes.Delay.SegmentGeometry.segmentPositions
          (decide (k=0)) := by
        by_cases hk0 : k=0 <;> simpa [hk0,segGeomF,segGeomM] using hq
      have hqbox := Tile.Construction.Passes.Delay.StageBoxes.segment_rect _ q hq'
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hqbox
      have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
      simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
          Tile.Checker.TreeStock.pos,
        Position.translate_apply,DelayRun.next] at hqy
      omega
    · obtain ⟨q,hq,hpos⟩ := hhead
      have hqbox := Tile.Construction.Passes.Delay.StageBoxes.head_rect q hq
      simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
          Tile.Construction.Passes.Delay.StageBoxes.headRect] at hqbox
      have hqy := congrFun (he'.trans hpos) (1 : Fin 3)
      simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
          Tile.Checker.TreeStock.pos,
        Position.translate_apply,DelayRun.next] at hqy
      omega
    · exact (Nat.ne_of_lt (show run.next.generation <
        Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits from hlt')) hlast

/-- A repaired prefix versus later retained components: the genuine next
key is idle, or another deposit forces the earlier repaired prefix below 9. -/
private theorem new_next_old_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : StringMove) (hm : m ∈ (SourcePiece.delayNew run dep).moves run.frame.turn)
    (t : StringMove)
    (hb : Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits
        run.next.generation
      (LegacyAtlas.atlasSite run.next t.1)) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  obtain hidle | ⟨k,hk,hgen,hout,hkey⟩ := Tile.Construction.Passes.Delay.Stage.passKey_cases
    hw.1 hw.2 run.next.generation hg'
  · have hk' : run.next.key = .idle (run.next.generation%32) := by
      rw [LegacyAtlas.source_key]
      exact hidle.2
    exact new_next_idle_old_ne run hw hg' _ hk' dep m hm t hb
  · have hk' : run.next.key = .deposit (run.next.generation%32)
        ((run.original.bits[run.original.bits.length-1-k]?).getD false)
        (decide (k=0)) (decide (k=run.original.bits.length-1)) := by
      rw [LegacyAtlas.source_key]
      exact hkey
    obtain ⟨ph,bit,first,final,hkey0⟩ := dep
    have hf : final=false := by
      cases final with
      | false => rfl
      | true => simp [hkey0,Tile.Construction.Passes.Delay.West.continuing] at hc
    subst final
    have hv := actual_consecutive_deposit_offset run ph _ bit first _ _ _ hkey0 hk'
    have hL : 0 < run.word.bits.length := by
      rw [LegacyAtlas.source_length]
      have := hw.2
      omega
    have hyN := new_move_early_y_upper run ⟨ph,bit,first,false,hkey0⟩
      ph bit first hkey0 hv hL _ m hm
    have hyOld := round_y_lower run.next hw hg'
      (by change 0 < run.generation+1; omega) _ hb
    intro he
    have he' := LegacyAtlas.next_atlas_eq run m t he
    have hy := congrFun he' (1 : Fin 3)
    simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
      Position.translate_apply,DelayRun.next] at hy hyOld
    omega



private theorem new_next_new_ne (run : DelayRun)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hc : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (dep : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (dep' : ∃ ph bit first final, run.next.key = .deposit ph bit first final)
    (m t : StringMove)
    (hm : m ∈ (SourcePiece.delayNew run dep).moves run.frame.turn)
    (ht : t ∈ (SourcePiece.delayNew run.next dep').moves run.next.frame.turn) :
    run.frame.place m.1 ≠ run.next.frame.place t.1 := by
  obtain ⟨ph,bit,first,final,hkey⟩ := dep
  obtain ⟨ph',bit',first',final',hkey'⟩ := dep'
  have hf : final=false := by
    cases final with
    | false => rfl
    | true => simp [hkey,Tile.Construction.Passes.Delay.West.continuing] at hc
  subst final
  have hv := actual_consecutive_deposit_offset run ph ph' bit first bit' first' final' hkey hkey'
  have hL : 0 < run.word.bits.length := by
    rw [LegacyAtlas.source_length]
    have := hw.2
    omega
  have hL' : 0 < run.next.word.bits.length := by
    rw [LegacyAtlas.source_length]
    change 0 < run.original.bits.length
    have := hw.2
    omega
  have hmy := new_move_early_y_upper run ⟨ph,bit,first,false,hkey⟩
    ph bit first hkey hv hL _ m hm
  have hty := new_move_nonfirst_y_lower run.next ⟨ph',bit',first',final',hkey'⟩
    (by change 0 < run.generation+1; omega) hL' _ t ht
  intro he
  have he' := LegacyAtlas.next_atlas_eq run m t he
  have hy := congrFun he' (1 : Fin 3)
  simp [LegacyAtlas.atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,Tile.Checker.TreeStock.pos,
    Position.translate_apply,DelayRun.next] at hy
  omega

private theorem new_of_not_old (run : DelayRun) (P : SourcePiece)
    (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run) (ho : ¬ LegacyAtlas.OldConstructor P) :
    ∃ dep, P = SourcePiece.delayNew run dep := by
  have hctx := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
    (by intro r hr; cases RunKind.delay.inj hr; rfl) P hP
  have hk := congrArg RunContext.kind hctx
  cases P
  case delayNew r dep =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    exact ⟨dep,rfl⟩
  all_goals first
    | (simp [LegacyAtlas.OldConstructor] at ho; done)
    | (simp [SourcePiece.context] at hk; done)

/-- One genuine DELAY continuation separates every complete source piece
of the two generations, including all four retained/repaired component pairs. -/
theorem adjacent_piece_positions_ne
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame))
    (P Q : SourcePiece) (hP : P ∈ Tile.Construction.Arm.Passes.delayPieces run)
    (hQ : Q ∈ Tile.Construction.Arm.Passes.delayPieces run.next)
    (m t : StringMove) (hm : m ∈ P.moves f.turn)
    (ht : t ∈ Q.moves run.next.frame.turn) :
    f.place m.1 ≠ run.next.frame.place t.1 := by
  obtain ⟨hf,_,_,hw,hg⟩ := at_delay_source_data run f hA
  have hc := continuing_of_delay_next run run.next f run.next.frame hn
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg hc
  have hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := hlt
  subst f
  by_cases hoP : LegacyAtlas.OldConstructor P
  · by_cases hoQ : LegacyAtlas.OldConstructor Q
    · exact LegacyAtlas.adjacent_old_positions_ne run run.next run.frame run.next.frame
        hA hn P Q hP hQ hoP hoQ m t hm ht
    · obtain ⟨dep,rfl⟩ := new_of_not_old run.next Q hQ hoQ
      have ha := LegacyAtlas.emitted_old_to_round run P hP hoP _ m hm hw hg
      exact old_next_new_ne run hw hlt m ha dep t ht
  · obtain ⟨dep,rfl⟩ := new_of_not_old run P hP hoP
    by_cases hoQ : LegacyAtlas.OldConstructor Q
    · have hb := LegacyAtlas.emitted_old_to_round run.next Q hQ hoQ _ t ht hw hg'
      exact new_next_old_ne run hw hg' dep hc m hm t hb
    · obtain ⟨dep',rfl⟩ := new_of_not_old run.next Q hQ hoQ
      exact new_next_new_ne run hw hc dep dep' m t hm ht

/-- Exact whole-pass position disjointness for an actual adjacent DELAY
handoff. No output-word, liveness, first-flag or shared-frame premise is added. -/
theorem adjacent_positions_disjoint
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame)) :
    List.Disjoint
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((Tile.Construction.Arm.Passes.passPieces ⟨run.next.word,.delay run.next⟩).flatMap fun Q =>
        Tile.Construction.Intake.DeliveryMoves.placed run.next.frame
            (Q.moves run.next.frame.turn)).map Prod.fst) := by
  intro x hx hx'
  simp only [List.map_flatMap,Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,
    Function.comp_def,List.mem_flatMap,List.mem_map] at hx hx'
  obtain ⟨P,hP,m,hm,he⟩ := hx
  obtain ⟨Q,hQ,t,ht,he'⟩ := hx'
  exact adjacent_piece_positions_ne run f hA hn P Q hP hQ m t hm ht (he.trans he'.symm)

#check adjacent_piece_positions_ne
#check adjacent_positions_disjoint
#print axioms adjacent_piece_positions_ne
#print axioms adjacent_positions_disjoint

end Tile.Construction.Passes.Delay.AdjacentConsistent
