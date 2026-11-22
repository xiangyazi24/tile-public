/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Trajectory
import Tile.Construction.Arm.Consistent
import Tile.Construction.Arm.AdjacentConsistent
import Tile.Construction.Travel.AdjacentConsistent
import Tile.Construction.Passes.Delay.AdjacentConsistent
import Tile.Construction.Passes.Delay.LegCrossConsistent
import Tile.Construction.Passes.Out.LiftConsistent
import Tile.Construction.Passes.Lift.CopyConsistent
import Tile.Construction.Passes.Tdm.ShearedSameLegConsistent
import Tile.Construction.Passes.Delay.TurnConsistent
import Tile.Construction.Intake.SourceSelection
import Tile.Construction.Select.TrunkConsistent
import Tile.Construction.Intake.DeliveryArmConsistent
import Tile.Construction.Intake.DeliveryPrefixStock
import Tile.Construction.Passes.Tdm.TdnConsistent

set_option autoImplicit false

namespace Tile.Construction.Arm.WholeArmConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock (pos)
open Tile.Construction.Passes.Out.OutgoingSource
  (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun
    HandoffTarget WordVersion OutExit EntryRef)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0)
open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)
open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces)
open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair)

noncomputable section

abbrev passMoves (ctx : RunContext) (f : NativeFrame) :
    List Tile.Construction.Intake.DeliveryLinks.Move :=
  (passPieces ctx).flatMap fun P =>
    Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)

abbrev passSites (ctx : RunContext) (f : NativeFrame) :
    List (Position 3) :=
  (passMoves ctx f).map Prod.fst

private theorem move_mem_pass
    {ctx : RunContext} {f : NativeFrame}
    {P : SourcePiece} {a : StringMove}
    (hP : P ∈ passPieces ctx) (ha : a ∈ P.moves f.turn) :
    (f.place a.1, a.2) ∈ passMoves ctx f := by
  apply List.mem_flatMap.mpr
  refine ⟨P, hP, ?_⟩
  unfold Tile.Construction.Intake.DeliveryMoves.placed
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

private theorem site_mem_pass
    {ctx : RunContext} {f : NativeFrame}
    {P : SourcePiece} {a : StringMove}
    (hP : P ∈ passPieces ctx) (ha : a ∈ P.moves f.turn) :
    f.place a.1 ∈ passSites ctx f :=
  List.mem_map.mpr
    ⟨(f.place a.1, a.2), move_mem_pass hP ha, rfl⟩

private theorem moves_ne_of_pass_disjoint
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hd : List.Disjoint (passSites ctx f) (passSites ctx' g))
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  intro he
  apply List.disjoint_left.mp hd (site_mem_pass hP ha)
  simpa only [he] using site_mem_pass hQ hb

private theorem at_piece
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} {P : SourcePiece}
    (hA : At n root bay s idx i ctx f)
    (hP : P ∈ passPieces ctx) :
    At n root bay s idx i P.context f := by
  rw [Tile.Construction.Arm.Passes.pass_context ctx
    (fun run hk => Tile.Construction.Arm.Passes.at_delay hA run hk) P hP]
  exact hA

/-- Functional full-tile agreement; no global arm nodup conclusion. -/
private theorem siteConsistent_of_positions_nodup :
    ∀ (l : List Tile.Construction.Intake.DeliveryLinks.Move),
      (l.map Prod.fst).Nodup →
        Tile.Construction.Progress.ColoredOneStep.SiteConsistent l
  | [], _ => by
      intro a ha
      cases ha
  | x :: xs, h => by
      have hh := List.nodup_cons.mp h
      intro a ha b hb he
      rcases List.mem_cons.mp ha with hax | hax
      · subst a
        rcases List.mem_cons.mp hb with hbx | hbx
        · subst b
          rfl
        · exfalso
          apply hh.1
          have hm : b.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hbx
          simpa only [←he] using hm
      · rcases List.mem_cons.mp hb with hbx | hbx
        · subst b
          exfalso
          apply hh.1
          have hm : a.1 ∈ xs.map Prod.fst := List.mem_map_of_mem hax
          simpa only [he] using hm
        · exact siteConsistent_of_positions_nodup xs hh.2
            a hax b hbx he

private theorem same_pass_tiles
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hA : At n root bay s idx i ctx f)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves f.turn)
    (he : f.place a.1 = f.place b.1) :
    a.2 = b.2 := by
  have hc : Tile.Construction.Progress.ColoredOneStep.SiteConsistent (passMoves ctx f) :=
    siteConsistent_of_positions_nodup (passMoves ctx f)
      (Tile.Construction.Arm.Consistent.pass_at_positions_nodup ctx f hA)
  exact hc
    (f.place a.1, a.2) (move_mem_pass hP ha)
    (f.place b.1, b.2) (move_mem_pass hQ hb) he

private theorem passNext_of_next
    {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hn : Tile.Construction.Arm.Trajectory.next (ctx, f) = some (ctx', f')) :
    passNext ctx f = some (.outgoing ctx' f') := by
  unfold Tile.Construction.Arm.Trajectory.next at hn
  split at hn
  next c g hp =>
    obtain ⟨hc, hg⟩ := Prod.mk.inj (Option.some.inj hn)
    simpa only [hc, hg] using hp
  next =>
    simp at hn

/-- Reconstruct the private trajectory advancement proof from public source. -/
private theorem passNext_at
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : At n root bay s idx i ctx f)
    (hn : passNext ctx f = some (.outgoing ctx' g)) :
    ∃ idx' j, Adv idx i idx' j ∧
      At n root bay s idx' j ctx' g := by
  unfold passNext at hn
  obtain ⟨P, hP, hh⟩ := Option.bind_eq_some_iff.mp hn
  have hc := Tile.Construction.Arm.Passes.pass_context ctx
    (fun run hk => Tile.Construction.Arm.Passes.at_delay hA run hk)
    P (List.mem_of_getLast? hP)
  exact Tile.Construction.Arm.Passes.adv_at hcb
    (by rw [hc]; exact hA) hh

private theorem delay_one_hop_disjoint
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (hseg : segAt bay idx = .dly stage)
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx j ctx' g)
    (hn : passNext ctx f = some (.outgoing ctx' g)) :
    List.Disjoint (passSites ctx f) (passSites ctx' g) := by
  have hca := hA.2.2.2.2
  have hcb := hB.2.2.2.2
  rw [hseg] at hca hcb
  obtain ⟨run, hc, -⟩ := hca
  obtain ⟨run', hc', -⟩ := hcb
  subst ctx
  subst ctx'
  obtain ⟨hr, hg⟩ :=
    Tile.Construction.Passes.Delay.AdjacentConsistent.delay_next_eq run run' f g hn
  subst run'
  have hgn : g = run.next.frame :=
    hg.trans (Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame run).symm
  clear hg
  subst g
  exact Tile.Construction.Passes.Delay.AdjacentConsistent.adjacent_positions_disjoint
    run f hA hn

/-- The final generation i+2 forces the retained middle pass to be i+1
of this same leg. No DELAY generation is specialized to zero. -/
private theorem delay_two_hop_disjoint
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {mid : Tile.Construction.Arm.Trajectory.Pass}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hseg : segAt bay idx = .dly stage)
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx (i+2) ctx' g)
    (hn : Tile.Construction.Arm.Trajectory.next (ctx, f) = some mid)
    (hn' : Tile.Construction.Arm.Trajectory.next mid = some (ctx', g)) :
    List.Disjoint (passSites ctx f) (passSites ctx' g) := by
  have hca := hA.2.2.2.2
  have hcb' := hB.2.2.2.2
  rw [hseg] at hca hcb'
  obtain ⟨run, hc, -⟩ := hca
  obtain ⟨run2, hc2, -, -, hgen2, -⟩ := hcb'
  subst ctx
  subst ctx'
  rcases mid with ⟨ctx1, f1⟩
  have hp1 := passNext_of_next hn
  have hp2 := passNext_of_next hn'
  obtain ⟨midIdx, k, hs1, hM⟩ := passNext_at hcb hA hp1
  obtain ⟨lastIdx, q, hs2, hE⟩ := passNext_at hcb hM hp2
  have hgenq :=
    (Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run2 g hE).2.1
  have hq : q = i+2 := by omega
  have hmid : midIdx = idx ∧ k = i+1 := by
    rcases hs1 with hs | ⟨hidx, hk⟩
    · exact hs
    · rcases hs2 with ⟨hlast, hqk⟩ | ⟨hlast, hq0⟩ <;> omega
  obtain ⟨hmidIdx, hk⟩ := hmid
  subst midIdx
  subst k
  have hcm := hM.2.2.2.2
  rw [hseg] at hcm
  obtain ⟨run1, hc1, -⟩ := hcm
  subst ctx1
  obtain ⟨hr1, hf1⟩ :=
    Tile.Construction.Passes.Delay.AdjacentConsistent.delay_next_eq run run1 f f1 hp1
  subst run1
  have hf1n : f1 = run.next.frame :=
    hf1.trans (Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame run).symm
  clear hf1
  subst f1
  obtain ⟨hr2, hg⟩ :=
    Tile.Construction.Passes.Delay.AdjacentConsistent.delay_next_eq
      run.next run2 run.next.frame g hp2
  subst run2
  have hgn : g = run.next.next.frame :=
    hg.trans (Tile.Construction.Passes.Delay.AdjacentConsistent.next_frame run.next).symm
  clear hg
  subst g
  exact Tile.Construction.Passes.Delay.AdjacentConsistent.gap_two_positions_disjoint
    run f hA hp1 hp2

/- OUT versus an arbitrary pass of the LIFT leg. -/

private theorem place_inj (f : NativeFrame) :
    Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

private theorem shift_shift (f : NativeFrame) (a b : Position 3) :
    (f.shift a).shift b = f.shift (a+b) :=
  congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)

private theorem out_lift_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hA : At n root bay s 0 i P.context f)
    (hB : At n root bay s 1 j Q.context g) :
    g = f.shift (pos 0 (17*(1+(j:Int))) (7*(j:Int))) := by
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at hcl
  have hi : i=0 := hcl.1
  subst i
  have ho := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1
    (Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay)
  have hl := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hB.1
    (Tile.Construction.Passes.Out.OutgoingLegs.seg_one bay)
  have h0 := Tile.Construction.Passes.Out.OutgoingEnvelope.seam' n root bay s
    (idx := 0) (i := 0) (by simpa using hB.1)
    (Tile.Construction.Passes.Out.OutgoingEnvelope.not_dly_out
      (Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay))
    ho.2.1 ho.2.2
  have hadv := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
    (legAt n bay 1) (0 : Int) (j : Int)
  have h1 :
      (fr n root bay s 1 0).shift
        (pos 0 (17*(j:Int)) (7*(j:Int))) =
      fr n root bay s 1 j := by
    simpa only [fr, Nat.cast_zero, hl.2.2, zero_add] using hadv
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
    Tile.Construction.Arm.Consistent.at_frame_eq hB]
  calc
    fr n root bay s 1 j =
        (fr n root bay s 1 0).shift
          (pos 0 (17*(j:Int)) (7*(j:Int))) := h1.symm
    _ = ((fr n root bay s 0 0).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) (7*(j:Int))) := by
      rw [h0]
    _ = (fr n root bay s 0 0).shift
        (pos 0 (17*(1+(j:Int))) (7*(j:Int))) := by
      rw [shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

private theorem out_lift_collision_first
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s 0 i P.context f)
    (hB : At n root bay s 1 j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    i=0 ∧ j=0 := by
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at hcl
  refine ⟨hcl.1, ?_⟩
  have hf := out_lift_frames hA hB
  rw [hf, Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have hy := congrFun hp (1 : Fin 3)
  simp [pos] at hy
  have boxA := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  have boxB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at boxA
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one bay] at boxB
  have hay := boxA.2.2.2.1
  have hby := boxB.2.2.1
  change a.1 1 ≤ 25 at hay
  change -1 ≤ b.1 1 at hby
  omega

/-- This is equality of complete emitted LIFT lists. It does not assert
equality of the independent WordVersion metadata. -/
private theorem lift_pass_bits_congr (w w' : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (f : NativeFrame)
    (hb : w.bits = w'.bits) :
    passMoves ⟨w,.lift1 p⟩ f = passMoves ⟨w',.lift1 p⟩ f := by
  classical
  rcases w with ⟨sender,anchor,job,version,bits⟩
  rcases w' with ⟨sender',anchor',job',version',bits'⟩
  cases hb
  simp only [passMoves,passPieces,liftPieces]
  split_ifs <;> rfl

private theorem lift_zero_kind_bits
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    {ctx : RunContext} {f : NativeFrame}
    (hA : At n root bay s 1 0 ctx f) :
    ∃ p, ctx.kind=.lift1 p ∧ ctx.word.bits=wLift0 root bay := by
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one] at hcl
  rcases hcl.2 with ⟨_,⟨p,hp⟩,hb⟩ | ⟨hi,_⟩ | ⟨hi,_⟩
  · exact ⟨p,hp,hb⟩
  · omega
  · omega

private theorem lift_zero_pass_eq
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (hA : At n root bay s 1 0 ctx f)
    (hB : At n root bay s 1 0 ctx' g) :
    passMoves ctx f = passMoves ctx' g := by
  obtain ⟨p,hp,hbits⟩ := lift_zero_kind_bits hA
  obtain ⟨q,hq,hbits'⟩ := lift_zero_kind_bits hB
  have hf : f=g := (Tile.Construction.Arm.Consistent.at_frame_eq hA).trans
    (Tile.Construction.Arm.Consistent.at_frame_eq hB).symm
  subst g
  have hpar : p.toBool=q.toBool := by
    have h1 := hA.2.2.2.1
    have h2 := hB.2.2.2.1
    rw [hp] at h1
    rw [hq] at h2
    exact h1.trans h2.symm
  have hpq : p=q := by
    cases p <;> cases q <;> cases hpar <;> rfl
  subst q
  have hc : ctx=⟨ctx.word,.lift1 p⟩ :=
    congrArg (fun k => RunContext.mk ctx.word k) hp
  have hc' : ctx'=⟨ctx'.word,.lift1 p⟩ :=
    congrArg (fun k => RunContext.mk ctx'.word k) hq
  rw [hc,hc']
  exact lift_pass_bits_congr _ _ p f (hbits.trans hbits'.symm)

private theorem out_lift_zero_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : At n root bay s 0 0 ⟨w,.out side odd⟩ f)
    (ctx' : RunContext) (g : NativeFrame)
    (hB : At n root bay s 1 0 ctx' g)
    {a b : Tile.Construction.Intake.DeliveryLinks.Move}
    (ha : a ∈ passMoves ⟨w,.out side odd⟩ f)
    (hb : b ∈ passMoves ctx' g) : a.1 ≠ b.1 := by
  classical
  have hex : Nonempty (OutExit w side odd) := by
    by_contra h
    simp [passMoves,passPieces,outPieces,h] at ha
  let ex : OutExit w side odd := Classical.choice hex
  let v : WordVersion := w.write (SourcePiece.bterm w side odd ex).output
  let cn : RunContext :=
    ⟨v,.lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩
  let fn : NativeFrame := f.shift (pos 0 17 0)
  have hlast : (passPieces ⟨w,.out side odd⟩).getLast? =
      some (SourcePiece.bterm w side odd ex) := by
    simp only [passPieces,outPieces,dif_pos hex,List.getLast?_append,
      List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or] <;> rfl
  have hhand : (SourcePiece.bterm w side odd ex).handoff f =
      some (.outgoing cn fn) := rfl
  have hn : passNext ⟨w,.out side odd⟩ f=some (.outgoing cn fn) := by
    simpa only [passNext,hlast,Option.bind_some] using hhand
  have hN : At n root bay s 1 0 cn fn :=
    Tile.Construction.Passes.Out.OutgoingEnvelope.handoff_out
      (piece := SourcePiece.bterm w side odd ex)
      hA (Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay) hhand
  have hbN : b ∈ passMoves cn fn := by
    rw [lift_zero_pass_eq hN hB]
    exact hb
  have hd := Tile.Construction.Passes.Out.LiftConsistent.out_lift_at_positions_disjoint
    w side odd f hcb hA cn fn hn
  intro he
  apply hd
  · exact List.mem_map_of_mem (f := Prod.fst) ha
  · rw [he]
    exact List.mem_map_of_mem (f := Prod.fst) hbN

/-- All three LIFT passes are included. The collision itself selects
LIFT0; its complete move list is transported to the true OUT successor. -/
private theorem out_lift_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : At n root bay s 0 i ctx f)
    (hB : At n root bay s 1 j ctx' g)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  intro he
  obtain ⟨hi,hj⟩ :=
    out_lift_collision_first (at_piece hA hP) (at_piece hB hQ)
      ha hb he
  subst i
  subst j
  rcases ctx with ⟨w,kind⟩
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at hcl
  have hk : kind = .out root.side (!root.fanParity) := hcl.2.2.1
  subst kind
  exact out_lift_zero_source_ne w root.side (!root.fanParity) f
    hcb hA ctx' g hB (move_mem_pass hP ha) (move_mem_pass hQ hb) he

/-- Every same-leg branch uses the original coupled pass pair. -/
theorem same_leg_tiles
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx j ctx' g)
    (hcP : P.context = ctx) (hcQ : Q.context = ctx')
    (hij : i ≤ j)
    (hshort : ShortPair idx i idx j (ctx, f) (ctx', g))
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    a.2 = b.2 := by
  by_cases hsame : j = i
  · have hv : (ctx, f) = (ctx', g) := hshort.1 rfl hsame
    obtain ⟨hc, hf⟩ := Prod.mk.inj hv
    rw [←hc] at hQ
    rw [←hf] at hb he
    exact same_pass_tiles hA hP hQ ha hb he
  · have hA' : At n root bay s idx i P.context f := by
      rw [hcP]
      exact hA
    have hB' : At n root bay s idx j Q.context g := by
      rw [hcQ]
      exact hB
    have hgap :=
      Tile.Construction.Arm.Consistent.at_same_leg_collision_gap hA' hB' ha hb he
    have finish
        (hd : List.Disjoint (passSites ctx f) (passSites ctx' g)) :
        a.2 = b.2 :=
      False.elim (moves_ne_of_pass_disjoint hd hP hQ ha hb he)
    have hsuc
        (hG : Tile.Construction.Arm.Consistent.passGap (segAt bay idx) = 1) :
        j = i+1 := by
      have hh := hgap.2
      rw [hG] at hh
      omega
    have hnext (hj : j = i+1) :
        passNext ctx f = some (.outgoing ctx' g) :=
      passNext_of_next (hshort.2.1 rfl hj)
    cases hseg : segAt bay idx with
    | out =>
        have hcl := hB.2.2.2.2
        rw [hseg] at hcl
        have hj0 : j = 0 := hcl.1
        omega
    | lift =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        have hB1 : At n root bay s idx (i+1) ctx' g := by
          simpa only [hj] using hB
        exact False.elim
            (Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.lift_adjacent_at_positions_ne
          hseg hA' (by simpa only [hj] using hB') ha hb he)
    | trv stage =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        have hcl := hB.2.2.2.2
        rw [hseg] at hcl
        have hjV :
            j ≤ Tile.Construction.Travel.Word.stageVal n
              (Tile.Construction.Passes.Fan.StructuralWord.chainId bay) stage := hcl.2.1
        exact finish
          (Tile.Construction.Travel.AdjacentConsistent.adjacent_sameleg_travel_positions_disjoint
            hseg hA (by omega) (hnext hj))
    | dly stage =>
        have hh : j ≤ i+2 := by
          simpa only [hseg, Tile.Construction.Arm.Consistent.passGap] using hgap.2
        have hj : j = i+1 ∨ j = i+2 := by omega
        rcases hj with hj1 | hj2
        · exact finish
            (delay_one_hop_disjoint hseg hA hB (hnext hj1))
        · obtain ⟨mid, hm, hm'⟩ := hshort.2.2 rfl hj2
          have hB2 : At n root bay s idx (i+2) ctx' g := by
            simpa only [hj2] using hB
          exact finish
            (delay_two_hop_disjoint hcb hseg hA hB2 hm hm')
    | tdm stage =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        have hcl := hB.2.2.2.2
        rw [hseg] at hcl
        obtain ⟨hfr, hj3, p, hk, hw⟩ := hcl
        exact False.elim
            (Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdm_adjacent_at_positions_ne
          hseg hA' (by simpa only [hj] using hB') ha hb he)
    | tdn =>
        have hj : j = i+1 :=
          hsuc (by simp only [hseg, Tile.Construction.Arm.Consistent.passGap])
        exact False.elim
            (Tile.Construction.Passes.Tdm.ShearedSameLegConsistent.tdn_adjacent_at_positions_ne
          hseg hA' (by simpa only [hj] using hB') ha hb he)

/-- Classification of the original finite leg indices, not a replacement
schedule and not a case split on passes, tiles, words or generations. -/
inductive AdjacentInterface (bay : Fin 3) (idx : Nat) : Prop where
  | out_lift (hidx : idx = 0) :
      AdjacentInterface bay idx
  | lift_travel (hidx : idx = 1) :
      AdjacentInterface bay idx
  | travel_travel (stage : Nat)
      (h0 : segAt bay idx = .trv stage)
      (h1 : segAt bay (idx+1) = .trv (stage+1)) :
      AdjacentInterface bay idx
  | travel_delay (stage : Nat)
      (h0 : segAt bay idx = .trv stage)
      (h1 : segAt bay (idx+1) = .dly (stage+1)) :
      AdjacentInterface bay idx
  | travel_tdm (hbay : bay = (2 : Fin 3)) (hidx : idx = 4) :
      AdjacentInterface bay idx
  | tdm_delay (stage : Nat)
      (h0 : segAt bay idx = .tdm stage)
      (h1 : segAt bay (idx+1) = .dly stage) :
      AdjacentInterface bay idx
  | delay_travel (stage : Nat)
      (h0 : segAt bay idx = .dly stage)
      (h1 : segAt bay (idx+1) = .trv stage) :
      AdjacentInterface bay idx
  | travel_tdn (stage : Nat)
      (h0 : segAt bay idx = .trv stage)
      (h1 : segAt bay (idx+1) = .tdn) :
      AdjacentInterface bay idx

theorem adjacent_interface {bay : Fin 3} {idx : Nat}
    (h : idx+1 < len bay) : AdjacentInterface bay idx := by
  have hlt : idx < len bay - 1 := by omega
  fin_cases bay <;>
    norm_num [len, Tile.Construction.Passes.Out.OutgoingLegs.segs] at hlt <;>
    interval_cases idx <;>
    first
    | exact .out_lift rfl
    | exact .lift_travel rfl
    | exact .travel_travel _ rfl rfl
    | exact .travel_delay _ rfl rfl
    | exact .travel_tdm rfl rfl
    | exact .tdm_delay _ rfl rfl
    | exact .delay_travel _ rfl rfl
    | exact .travel_tdn _ rfl rfl

theorem adjacent_source_ne
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcanon : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (hA : At code.tiles.length root bay s idx i ctx f)
    (hB : At code.tiles.length root bay s (idx+1) j ctx' g)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hAP := at_piece hA hP
  have hBQ := at_piece hB hQ
  cases adjacent_interface hB.1 with
  | out_lift hidx =>
      subst idx
      exact out_lift_source_ne
        (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb hcanon) hA hB hP hQ ha hb
  | lift_travel hidx =>
      subst idx
      exact Tile.Construction.Arm.AdjacentConsistent.lift_travel_legs_source_ne
        hcanon hAP hBQ ha hb
  | travel_travel stage h0 h1 =>
      exact Tile.Construction.Arm.AdjacentConsistent.adjacent_travel_legs_source_ne
        h0 h1 hAP hBQ ha hb
  | travel_delay stage h0 h1 =>
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.travel_delay_legs_source_ne
        h0 h1 hAP hBQ ha hb
  | travel_tdm hbay hidx =>
      subst bay
      subst idx
      exact Tile.Construction.Arm.AdjacentConsistent.travel_tdm_legs_source_ne
        hAP hBQ ha hb
  | tdm_delay stage h0 h1 =>
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_delay_legs_source_ne
        h0 h1 hAP hBQ ha hb
  | delay_travel stage h0 h1 =>
      exact Tile.Construction.Passes.Delay.TurnConsistent.delay_travel_legs_source_ne h0 h1 hAP hBQ
          ha hb
  | travel_tdn stage h0 h1 =>
      exact Tile.Construction.Arm.AdjacentConsistent.travel_tdn_legs_source_ne
        hcanon h0 h1 hAP hBQ ha hb

/-- One ordered pair: equal leg, adjacent leg, or nonadjacent leg. -/
theorem ordered_pair_tiles
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hcanon : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (hord : OrderedPair code.tiles.length root bay s P f Q g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    a.2 = b.2 := by
  obtain ⟨idx,i,idx',j,ctx,ctx',hP,hQ,hA,hB,hcP,hcQ,
    hidx,hij,hshort⟩ := hord
  by_cases hsame : idx'=idx
  · subst idx'
    exact same_leg_tiles
      (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb hcanon)
      hP hQ hA hB hcP hcQ (hij rfl) hshort ha hb he
  · by_cases hadj : idx'=idx+1
    · subst idx'
      exact False.elim
        (adjacent_source_ne hcanon hA hB
          hP hQ ha hb he)
    · have hgap : idx+2 ≤ idx' := by omega
      exact False.elim
        (Tile.Construction.Arm.Consistent.nonadjacent_source_positions_disjoint
          (at_piece hA hP) (at_piece hB hQ) hgap ha hb he)

/-- Full-tile consistency for the exact original armMoves list. -/
theorem armMoves_siteConsistent
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {root : Root}
    (hanchor : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root)
    (hcanon : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : EntryRef) :
    Tile.Construction.Progress.ColoredOneStep.SiteConsistent
      (Tile.Construction.Arm.Passes.armMoves root bay fork) := by
  intro m hm m' hm' hsite
  obtain ⟨s,P,Q,f,g,a,b,hs,ha,hb,hmEq,hmEq',hord⟩ :=
    Tile.Construction.Arm.Trajectory.arm_moves_pair_ordered hanchor hcanon bay fork hm hm'
  subst m
  subst m'
  change f.place a.1 = g.place b.1 at hsite
  change a.2 = b.2
  rcases hord with hab | hba
  · exact ordered_pair_tiles hcanon hab ha hb hsite
  · exact (ordered_pair_tiles hcanon hba hb ha hsite.symm).symm

open Tile.Blocks
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}
variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

/-- The original source selection supplies the actual anchored canonical root. -/
theorem armMoves_siteConsistent_of_selection
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef) :
    Tile.Construction.Progress.ColoredOneStep.SiteConsistent
      (Tile.Construction.Arm.Passes.armMoves sel.root bay fork) :=
  armMoves_siteConsistent sel.anchored sel.canonical bay fork

/-- Full original delivery prefix: SELECT continuation, trunk, and outgoing
arm, with the same source selection and prospective fork throughout. -/
theorem pre_siteConsistent
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) (fork : EntryRef) :
    Tile.Construction.Progress.ColoredOneStep.SiteConsistent
      (Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork) := by
  have hd := Tile.Construction.Select.TrunkConsistent.delivery_siteConsistent sel bay
  have ha := armMoves_siteConsistent_of_selection sel bay fork
  have hc := Tile.Construction.Intake.DeliveryArmConsistent.delivery_arm_cross sel bay fork
  intro a hma b hmb he
  change a ∈ Tile.Construction.Intake.DeliveryMoves.delivery sel bay ++
    Tile.Construction.Arm.Passes.armMoves sel.root bay fork at hma
  change b ∈ Tile.Construction.Intake.DeliveryMoves.delivery sel bay ++
    Tile.Construction.Arm.Passes.armMoves sel.root bay fork at hmb
  rcases List.mem_append.mp hma with had | haa <;>
    rcases List.mem_append.mp hmb with hbd | hba
  · exact hd a had b hbd he
  · exact hc a had b hba he
  · exact (hc b hbd a haa he.symm).symm
  · exact ha a haa b hba he

#check armMoves_siteConsistent
#check armMoves_siteConsistent_of_selection
#check pre_siteConsistent
#print axioms armMoves_siteConsistent
#print axioms armMoves_siteConsistent_of_selection
#print axioms pre_siteConsistent
#print axioms same_leg_tiles
#print axioms adjacent_source_ne
#print axioms out_lift_source_ne
#print axioms delay_two_hop_disjoint

end
end Tile.Construction.Arm.WholeArmConsistent
