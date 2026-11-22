/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Consistent
import Tile.Construction.Passes.Delay.AdjacentConsistent
import Tile.Construction.Travel.AdjacentConsistent

/-! Exact native coordinates for the four original DELAY-to-TRAVEL
turns. The comparison retains every original deposit generation; a future
source comparison must use its actual output bit and emitted repaired path. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.TurnConsistent
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece StringMove NativeFrame
    RunKind)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At)
open Tile.Construction.Passes.Out.OutgoingLegs (segAt)

/-- Position transform after cancelling the actual common entry frame.
This changes coordinates only, never the emitted move's full tile. -/
def turnedTravelPoint (L j : Nat) (q : Position 3) : Position 3 :=
  pos (32*(L:Int)+12+17*(j:Int)+q 1) (32*(L:Int)-12-q 0) (q 2)

private theorem pos_x (x y z : Int) : (pos x y z) (0:Fin 3)=x := rfl
private theorem pos_y (x y z : Int) : (pos x y z) (1:Fin 3)=y := rfl
private theorem pos_z (x y z : Int) : (pos x y z) (2:Fin 3)=z := rfl

/-- A collision with any actual repaired DELAY generation excludes every
positive pass of the next TRAVEL leg. The older generation stays arbitrary.
The native equality is the intermediate result of the original turn-frame
transport; no box or bit agreement is supplied by the caller. -/
private theorem native_candidate_newpass_zero
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    (run : DelayRun) (f g : NativeFrame) (P Q : SourcePiece)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (ht : segAt bay (idx+1)=.trv stage)
    (hkind : P.context.kind=.delay run) (a b : StringMove)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : pos 0 (17*(run.generation:Int)) 0+a.1 =
      turnedTravelPoint run.original.bits.length j b.1) : j=0 := by
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hlen : run.word.bits.length=run.original.bits.length :=
    Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hL : 1 ≤ run.word.bits.length := by rw [hlen]; have := hw.2; omega
  have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run hkind hL f.turn ha
  have hx := hbox.2.1
  change a.1 0 ≤ 32*(run.word.bits.length:Int)+20 at hx
  rw [hlen] at hx
  have hstd := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [ht] at hstd
  have hy := hstd.2.2.1
  change -1 ≤ b.1 1 at hy
  have heX := congrFun he (0:Fin 3)
  change 0+a.1 0=32*(run.original.bits.length:Int)+12+17*(j:Int)+b.1 1 at heX
  omega


private theorem turned_place (run : DelayRun) (q : Position 3) :
    run.turnedFrame.place q=run.entryFrame.place (turnedTravelPoint run.original.bits.length 0
        q) := by
  rcases run with ⟨original,⟨origin,turn⟩,mode,parity,generation⟩
  fin_cases turn <;> funext d <;> fin_cases d <;>
    simp [DelayRun.turnedFrame,NativeFrame.place,turnedTravelPoint,
      QuarterTurn.rotatePosition,Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp,Tile.Construction.Native.QT.rho,
      Position.translate,pos,Matrix.vecHead,Matrix.vecTail,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> omega

private theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b he
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel he

/-- Original adjacent leg clauses and checked turn seams yield the native
collision equation. This retains every earlier DELAY generation and the
new pass index until the actual source boxes eliminate positive j. -/
private theorem actual_turn_native_equation
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    (run : DelayRun) (f g : NativeFrame) (Q : SourcePiece)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (a b : StringMove) (he : f.place a.1=g.place b.1) :
    pos 0 (17*(run.generation:Int)) 0+a.1 =
      turnedTravelPoint run.original.bits.length j b.1 := by
  have hcl := hA.2.2.2.2
  rw [hd] at hcl
  obtain ⟨r,hctx,hfr,hentry,hgen,hmode,hbits,hstop⟩ := hcl
  have hr : r=run := by
    have hh := congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind,RunKind.delay.injEq]
        using hh.symm
  subst r
  obtain ⟨_,_,holen,_,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data
      run f hA
  obtain ⟨_,hturn,hplace⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_turn n bay hA.1 hd
  have hturned := Tile.Construction.Passes.Out.OutgoingFrames.delay_turn n run hentry
      (by rw [holen]; rfl) hturn hplace
  obtain ⟨_,_,hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hB.1 ht
  have hstep := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
        (Tile.Construction.Passes.Out.OutgoingLegs.legAt n bay (idx+1))
    0 (j:Int)
  rw [hdz,zero_mul,zero_add] at hstep
  have hgf : g=run.turnedFrame.shift (pos 0 (17*(j:Int)) 0) := by
    rw [Tile.Construction.Arm.Consistent.at_frame_eq hB,hturned]
    exact hstep.symm
  rw [hfr,hgf,Tile.Construction.Tower.PredSeams.frame_shift_place,turned_place] at he
  change (run.entryFrame.shift (pos 0 (17*(run.generation:Int)) 0)).place a.1 = _ at he
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hh := place_inj run.entryFrame he
  simpa [turnedTravelPoint,pos,Pi.add_apply,add_assoc] using hh


/-- An actual deposit can occur at any one of the original word's output
indices. The index, bit and first/final flags all come from stage_keys. -/
private theorem actual_deposit_index
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (ph : Nat) (bit first final : Bool) (hk : run.key=.deposit ph bit first final) :
    ∃ m : Fin run.original.bits.length,
      run.generation=Tile.Construction.Passes.Delay.Transducer.phasePass m.val ∧
      ph=Tile.Construction.Passes.Delay.Transducer.phasePass m.val % 32 ∧
      bit=(run.original.bits[run.original.bits.length-1-m.val]?).getD false ∧
      first=decide (m.val=0) ∧ final=decide (m.val=run.original.bits.length-1) := by
  obtain ⟨_,_,_,hw,hg⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hkey := hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at hkey
  have hG : run.generation ≤ Tile.Construction.Passes.Delay.Transducer.phasePass
      (run.original.bits.length-1) := hg
  have hOut : Tile.Construction.Passes.Delay.Transducer.phasePass
      (Tile.Construction.Passes.Delay.Word.outsBefore run.generation)=
      run.generation := by
    by_contra hne
    have hi := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2).2
      run.generation hG hne
    rw [hi] at hkey
    cases hkey
  have hm : Tile.Construction.Passes.Delay.Word.outsBefore run.generation <
      run.original.bits.length := by
    have hh := Tile.Construction.Passes.Delay.Word.outsBefore_le_last run.original.bits
        run.generation hG
    have := hw.2
    omega
  refine ⟨⟨_,hm⟩,hOut.symm,?_⟩
  have hs := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2).1 _ hm
  rw [hOut] at hs
  have he := hs.symm.trans hkey
  exact ⟨by simpa only [hOut] using (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj
      he).1.symm,
    (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj he).2.1.symm,
    (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj he).2.2.1.symm,
    (Tile.Construction.Passes.Delay.Control.DKey.deposit.inj he).2.2.2.symm⟩

/-- Every original output, not just the last, has this exact scheduled
height. The arithmetic remains symbolic in the output index m. -/
private theorem deposit_height (g m ph : Nat)
    (hg : g=Tile.Construction.Passes.Delay.Transducer.phasePass m) (hph : ph=g%32) :
    17*(g:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        ph=32*(m:Int)+17 := by
  have hq : (17*g+15)/32=m := by
    change Tile.Construction.Passes.Delay.Word.outsBefore g=m
    rw [hg]
    exact Tile.Construction.Passes.Delay.Word.outsBefore_phasePass m
  have hOut : Tile.Construction.Passes.Delay.Word.isOutPhase (g%32)=true := by
    apply (Tile.Construction.Passes.Delay.Word.output_iff g).mp
    rw [hg,Tile.Construction.Passes.Delay.Word.outsBefore_phasePass]
  have hp : Tile.Construction.Passes.Delay.Control.outputPhase
      (⟨g%32,Nat.mod_lt g (by omega)⟩ : Fin 32)=true := by
    have hh : g%32<32 := Nat.mod_lt g (by decide)
    dsimp only [Tile.Construction.Passes.Delay.Word.isOutPhase] at hOut
    rw [dif_pos hh] at hOut
    exact hOut
  have ho := Tile.Construction.Passes.Delay.StageGeometry.depositOffset_bounds
    (⟨g%32,Nat.mod_lt g (by omega)⟩ : Fin 32) hp
  have hr : (17*g)%32 ≤ 16 := by
    have hm : (17*(g%32))%32=(17*g)%32 := by simp [Nat.mul_mod]
    simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at ho
    rw [hm] at ho
    omega
  have hd := Nat.mod_add_div (17*g) 32
  have hd15 := Nat.mod_add_div (17*g+15) 32
  have he : 17*g=32*m+(17*g)%32 := by omega
  have hc := congrArg (fun k : Nat => (k:Int)) he
  have hmod : (17*ph)%32=(17*g)%32 := by rw [hph]; simp [Nat.mul_mod]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset,hmod]
  push_cast at hc
  omega

/-- The actual next stage starts by reading the SAME original entry
bits, including bits deposited by every earlier generation. -/
private theorem actual_next_read_bits
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (run : DelayRun) (f g : NativeFrame) (Q : SourcePiece)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) 0 Q.context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage) :
    Q.context.word.bits=run.original.bits := by
  have hclA := hA.2.2.2.2
  rw [hd] at hclA
  obtain ⟨r,hctx,_,_,_,_,hbits,_⟩ := hclA
  have hr : r=run := by
    have hh := congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind,RunKind.delay.injEq]
        using hh.symm
  subst r
  have hclB := hB.2.2.2.2
  rw [ht] at hclB
  exact hclB.2.2.2.trans hbits.symm


/-! The remaining interval comparison works from the original adjacent
corner pairs. This structural witness keeps symbolic offsets and does not
replace the emitted polyline by an evaluated coordinate list. -/
private theorem polyline_source_interval (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) :
    q ∈ xs ∨ ∃ a b, (a,b) ∈ xs.zip xs.tail ∧ q ∈
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | cons a xs ih =>
    cases xs with
    | nil =>
      exact Or.inl (by simpa only [Tile.Construction.Passes.Fan.StructuralGuide.polyline] using hq)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with hq | hq | hq
      · exact Or.inl (List.mem_cons.mpr (Or.inl hq))
      · exact Or.inr ⟨a,b,by simp,hq⟩
      · rcases ih (List.mem_of_mem_drop hq) with hc | ⟨u,v,huv,hseg⟩
        · exact Or.inl (List.mem_cons_of_mem a hc)
        · exact Or.inr ⟨u,v,by simpa only [List.tail_cons,List.zip_cons_cons,List.mem_cons] using
                                Or.inr huv,hseg⟩


private def StationTurnSlices (read : Bool) (q : Tile.Construction.Passes.Lift.Lift1J.Pt) : Bool :=
  decide (-1 ≤ q.1 ∧ q.1 ≤ 31 ∧ -1 ≤ q.2.1 ∧ 0 ≤ q.2.2) &&
  decide (q.1=2 → q.2.1 ≤ 8 →
    (q.2.1=1 ∨ q.2.1=(if read then 2 else 0)) ∧ q.2.2=0) &&
  decide (q.1=(-1) → q.2.1 ≤ 8 → q.2.2≠3 ∧ q.2.2≠4) &&
  decide (q.1=(-1) → q.2.1 ≤ 8 →
    (q.2.1=2 ∨ q.2.1=7 ∨ q.2.1=8) → q.2.2=2) &&
  decide (q.1=(-1) → q.2.1 ≤ 8 → ¬(q.2.1=1 ∧ q.2.2=0)) &&
  decide (-1 ≤ q.1 → q.1 ≤ 2 → 0 ≤ q.2.1 → q.2.1 ≤ 2 → q.2.2≠3) &&
  decide (30 ≤ q.1 → q.2.1 ≤ 2 → q.2.1=1 ∧ q.2.2=0) &&
  decide (q.1=31 → q.2.1 ≤ 3 → q.2.1=1 ∧ q.2.2=0)

/-- Eight original station constructors only. These slices retain the
read bit that the original deposit and next rooted station share. -/
private theorem station_turn_slices_checked (p : Tile.Construction.Passes.Delay.Control.Parity)
    (read written : Bool) :
    (Tile.Construction.Travel.J.entsT p read written).all
      (fun e => StationTurnSlices read e.c)=true := by
  cases p <;> cases read <;> cases written <;> decide

private theorem station_turn_slices (p : Tile.Construction.Passes.Delay.Control.Parity)
    (read written : Bool) (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : StationTurnSlices read e.c=true :=
  List.all_eq_true.mp (station_turn_slices_checked p read written) e he


private def depositInStation (v d : Int) (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt) :
    Tile.Construction.Passes.Lift.Lift1J.Pt :=
  (v+3-q.2.1+32*d,q.1-44,q.2.2)

/- The original repaired corner intervals, before any pass placement.
The first/final restrictions and the equal-column bit are exactly the
facts produced by the actual rooted deposit index; they are private
native inputs, never new premises of the final At consumer. -/
/-- Original corner vertices and original axis interiors are handled
separately, keeping each structural constructor proof at default limits. -/
private theorem repaired_corner_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (hcorner : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  cases first <;> cases final <;> cases bit
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] at hcorner
  all_goals repeat' (first | rcases hcorner with rfl | hcorner)
  all_goals simp only [Prod.fst,Prod.snd] at hx hy hz
  all_goals
    simp only [Bool.false_eq_true,ite_true,ite_false,true_implies] at hfirst hfinal hreadB
  all_goals omega

/- Factor by the three original axis directions, keeping symbolic source
corner membership and arbitrary v/d/read inputs in every comparison. -/
private theorem repaired_x_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (haxis : q.2 = a.2 ∧ Tile.Construction.Passes.Delay.PrefixGeometry.InSegment a.1 b.1 q.1)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  have hqy := congrArg Prod.fst haxis.1
  have hqz := congrArg Prod.snd haxis.1
  cases first <;> cases final <;> cases bit
  all_goals simp at hfirst hfinal
  all_goals try simp only [Bool.false_eq_true,ite_true,ite_false] at hreadB
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,List.zip_cons_cons] at hab
  all_goals
    repeat' (
      run_tac Lean.Elab.Tactic.withMainContext do
        let decl ← Lean.Meta.getLocalDeclFromUserName `hab
        unless decl.type.isAppOf ``Or do throwError "original pair is not an Or alternative"
      rcases hab with hab | hab)
  all_goals
    try simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl,rfl⟩ := hab
  all_goals
    simp only [Prod.fst,Prod.snd,Tile.Construction.Passes.Delay.PrefixGeometry.InSegment]
        at haxis hqy hqz hx hy hz
    first
    | (clear hreader hstore hwall hlu hcross hguide hfork hreadB; omega)
    | omega

private theorem repaired_y_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (haxis : q.1 = a.1 ∧ q.2.2 = a.2.2 ∧ Tile.Construction.Passes.Delay.PrefixGeometry.InSegment
        a.2.1 b.2.1 q.2.1)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  cases first <;> cases final <;> cases bit
  all_goals simp at hfirst hfinal
  all_goals try simp only [Bool.false_eq_true,ite_true,ite_false] at hreadB
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,List.zip_cons_cons] at hab
  all_goals
    repeat' (
      run_tac Lean.Elab.Tactic.withMainContext do
        let decl ← Lean.Meta.getLocalDeclFromUserName `hab
        unless decl.type.isAppOf ``Or do throwError "original pair is not an Or alternative"
      rcases hab with hab | hab)
  all_goals
    try simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl,rfl⟩ := hab
  all_goals
    simp only [Prod.fst,Prod.snd,Tile.Construction.Passes.Delay.PrefixGeometry.InSegment]
        at haxis hx hy hz
    first
    | (clear hreader hstore hwall hlu hcross hguide hfork hreadB; omega)
    | omega

private theorem repaired_z_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (haxis : q.1 = a.1 ∧ q.2.1 = a.2.1 ∧ Tile.Construction.Passes.Delay.PrefixGeometry.InSegment
        a.2.2 b.2.2 q.2.2)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hs := station_turn_slices p read written e he
  intro heq
  have hx := congrArg Prod.fst heq
  have hy := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.1) heq
  have hz := congrArg (fun q : Tile.Construction.Passes.Lift.Lift1J.Pt => q.2.2) heq
  dsimp only [depositInStation] at hx hy hz
  clear he heq
  simp only [StationTurnSlices,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hs
  obtain ⟨hxl,hxh,hyl,hzl,hreader,hstore,hwall,hlu,hcross,hguide,hfork⟩ := hs
  have hreadB : d=0 → (if read then (2:Int) else 0)=(if bit then (2:Int) else 0) := by
    intro hd
    rw [hread hd]
  cases first <;> cases final <;> cases bit
  all_goals simp at hfirst hfinal
  all_goals try simp only [Bool.false_eq_true,ite_true,ite_false] at hreadB
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,List.zip_cons_cons] at hab
  all_goals
    repeat' (
      run_tac Lean.Elab.Tactic.withMainContext do
        let decl ← Lean.Meta.getLocalDeclFromUserName `hab
        unless decl.type.isAppOf ``Or do throwError "original pair is not an Or alternative"
      rcases hab with hab | hab)
  all_goals
    try simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl,rfl⟩ := hab
  all_goals
    simp only [Prod.fst,Prod.snd,Tile.Construction.Passes.Delay.PrefixGeometry.InSegment]
        at haxis hx hy hz
    first
    | (clear hreader hstore hwall hlu hcross hguide hfork hreadB; omega)
    | omega

private theorem repaired_axis_station_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (a b : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : (a,b) ∈ (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first
        final).zip
      (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final).tail)
    (hseg : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b)
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  have hm := Tile.Construction.Passes.Delay.PrefixGeometry.axisSegment_mem a b q hseg
  by_cases hx : a.1=b.1
  · by_cases hy : a.2.1=b.2.1
    · rw [if_neg (not_not.mpr hx),if_neg (not_not.mpr hy)] at hm
      exact repaired_z_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                  hab hm he
    · rw [if_neg (not_not.mpr hx),if_pos hy] at hm
      exact repaired_y_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                  hab hm he
  · rw [if_pos hx] at hm
    exact repaired_x_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                hab hm he

private theorem repaired_station_intervals_ne
    (v d : Int) (bit first final read written : Bool)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (e : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hv : 1 ≤ v ∧ v ≤ 17)
    (hfirst : first=true → v=17 ∧ 0 ≤ d)
    (hfinal : final=true → bit=true ∧ first=false ∧ d ≤ 0)
    (hread : d=0 → read=bit)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline
        (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final))
    (he : e ∈ Tile.Construction.Travel.J.entsT p read written) : depositInStation v d q ≠ e.c := by
  rcases polyline_source_interval _ q hq with hc | ⟨a,b,hab,hseg⟩
  · exact repaired_corner_station_ne v d bit first final read written p q e hv hfirst hfinal hread
                                                      hc he
  · exact repaired_axis_station_ne v d bit first final read written p q e hv hfirst hfinal hread a b
                                                  hab hseg he

private def RepairTurnBounds (v : Int) (final : Bool)
    (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt) : Prop :=
  q.1 ≤ (if final then 52 else 46) ∧
  (q.2.1 < 0 → q.1 ≤ 45) ∧
  (q.1=52 → final=true ∧ v+4 ≤ q.2.1 ∧ q.2.1 ≤ v+7 ∧ 3 ≤ q.2.2 ∧ q.2.2 ≤ 4)

private theorem axis_repair_turn_bounds (v : Int) (final : Bool)
    (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hal : Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned a b)
    (ha : RepairTurnBounds v final a) (hb : RepairTurnBounds v final b)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
        RepairTurnBounds v final q := by
  have hm := Tile.Construction.Passes.Delay.PrefixGeometry.axisSegment_mem a b q hq
  by_cases hx : a.1=b.1
  · by_cases hy : a.2.1=b.2.1
    · rw [if_neg (not_not.mpr hx),if_neg (not_not.mpr hy)] at hm
      rcases hm with ⟨hqx,hqy,hseg⟩
      cases final <;>
        simp_all [RepairTurnBounds,Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned,
            Tile.Construction.Passes.Delay.PrefixGeometry.InSegment] <;> omega
    · rw [if_neg (not_not.mpr hx),if_pos hy] at hm
      rcases hm with ⟨hqx,hqz,hseg⟩
      rcases hal with hal | hal | hal <;>
        cases final <;>
        simp_all [RepairTurnBounds,Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned,
            Tile.Construction.Passes.Delay.PrefixGeometry.InSegment] <;> omega
  · rw [if_pos hx] at hm
    have hqy := congrArg Prod.fst hm.1
    have hqz := congrArg Prod.snd hm.1
    rcases hal with hal | hal | hal <;>
      cases final <;>
      simp_all [RepairTurnBounds,Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned,
          Tile.Construction.Passes.Delay.PrefixGeometry.InSegment] <;> omega

private theorem polyline_repair_turn_bounds (v : Int) (final : Bool) :
    ∀ (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt),
      List.IsChain Tile.Construction.Passes.Delay.PrefixAdjacency.Aligned xs →
      (∀ q ∈ xs, RepairTurnBounds v final q) →
      ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs, RepairTurnBounds v final q
  | [],_,_,q,hq => by simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | [a],_,hc,q,hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact hc a (by simp)
  | a::b::rest,hal,hc,q,hq => by
      obtain ⟨hab,htail⟩ := List.isChain_cons_cons.mp hal
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hc q (by simp)
      · exact axis_repair_turn_bounds v final a b q hab (hc a (by simp)) (hc b (by simp)) hs
      · exact polyline_repair_turn_bounds v final (b::rest) htail
          (fun r hr => hc r (List.mem_cons_of_mem a hr)) q (List.mem_of_mem_drop ht)

private theorem repaired_corner_turn_bounds (v : Int) (bit first final : Bool)
    (hv : 1 ≤ v ∧ v ≤ 17) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final,
      RepairTurnBounds v final q := by
  intro q hq
  cases bit <;> cases first <;> cases final
  all_goals
    simp [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
          Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] at hq
  all_goals repeat' (first | rcases hq with rfl | hq)
  all_goals norm_num [RepairTurnBounds] <;> omega


/-- Original repaired path bounds for the entire next emitted route.
The x52 slice is kept exactly; a phantom prospective LU is never used. -/
private theorem repaired_points_turn_bounds (ph : Nat) (bit first final : Bool)
    (hv : 1 ≤ Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ∧
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ≤ 17)
    (hf : final=true → bit=true ∧ first=false) (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final) :
    RepairTurnBounds (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) final
        q := by
  rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,
      Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners] at hq
  exact polyline_repair_turn_bounds _ final _
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners_aligned _ bit first final hf)
    (repaired_corner_turn_bounds _ bit first final hv) q hq


/-- Exact original repaired-source membership, including its last-column
translation. Its tile remains the installed newTile at the actual ordinal. -/
private theorem actual_new_position (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first final : Bool) (hk : run.key=.deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.delayNew run dep).moves turn) :
    ∃ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final,
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1=Tile.Construction.Chain.LiftOutBox.sx
          (32*((run.word.bits.length-1:Nat):Int)) q := by
  simp only [SourcePiece.moves,List.mem_map] at ha
  obtain ⟨i,hi,rfl⟩ := ha
  let q := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
    (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep)) i
  have hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep) :=
    List.getElem_mem i.isLt
  have hkey : Tile.Construction.Passes.Delay.DepositRepairStock.key
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep)=
      .deposit ph bit first final := hk
  have hpoints : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      (Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep)=
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [hkey]
  refine ⟨q,hpoints ▸ hq,?_⟩
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  apply Prod.ext
  · simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx,
      Position.translate,pos,q,add_comm]
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Lift.Lift1J.P3,
      Tile.Construction.Chain.LiftOutBox.sx,Position.translate,pos,q]

private theorem native_new_station_equation (L g c : Nat) (v : Int)
    (m : Fin L) (hL : 1 ≤ L) (q e : Tile.Construction.Passes.Lift.Lift1J.Pt) (a b : StringMove)
    (ha : Tile.Construction.Passes.Lift.Lift1J.P3 a.1=Tile.Construction.Chain.LiftOutBox.sx
        (32*((L-1:Nat):Int)) q)
    (hb : Tile.Construction.Passes.Lift.Lift1J.P3 b.1=Tile.Construction.Chain.LiftOutBox.sx
        (32*(c:Int)) e)
    (hheight : 17*(g:Int)+v=32*(m.val:Int)+17)
    (he : pos 0 (17*(g:Int)) 0+a.1=turnedTravelPoint L 0 b.1) :
    depositInStation v ((L:Int)-1-m.val-c) q=e := by
  have hax := congrArg Prod.fst ha
  have hay := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.1) ha
  have haz := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.2) ha
  have hbx := congrArg Prod.fst hb
  have hby := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.1) hb
  have hbz := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.2) hb
  have hx := congrFun he (0:Fin 3)
  have hy := congrFun he (1:Fin 3)
  have hz := congrFun he (2:Fin 3)
  have hcast : ((L-1:Nat):Int)=(L:Int)-1 := by omega
  simp only [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx]
      at hax hay haz hbx hby hbz
  simp only [turnedTravelPoint,Pi.add_apply,pos_x,pos_y,pos_z,Nat.cast_zero,
    mul_zero,add_zero,zero_add] at hx hy hz
  apply Prod.ext
  · dsimp only [depositInStation]
    rw [hcast] at hax
    omega
  · apply Prod.ext <;> dsimp only [depositInStation] <;> omega


private theorem actual_station_interval_inputs
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (ph : Nat) (bit first final : Bool) (hk : run.key=.deposit ph bit first final)
    (c : Fin run.original.bits.length) :
    ∃ m : Fin run.original.bits.length,
      run.generation=Tile.Construction.Passes.Delay.Transducer.phasePass m.val ∧
      ph=run.generation%32 ∧
      (1 ≤ Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ∧
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph ≤ 17) ∧
      (first=true → Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=17 ∧
        0 ≤ (run.original.bits.length:Int)-1-m.val-c.val) ∧
      (final=true → bit=true ∧ first=false ∧
        (run.original.bits.length:Int)-1-m.val-c.val ≤ 0) ∧
      ((run.original.bits.length:Int)-1-m.val-c.val=0 → run.original.bits[c.val]=bit) := by
  obtain ⟨m,hgen,hph,hbit,hfirst,hfinal⟩ := actual_deposit_index run f hA ph bit first final hk
  have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions run.finalState ph
      bit first final hk
  refine ⟨m,hgen,by simpa only [hgen] using hph,⟨hc.1,hc.2.1⟩,?_,?_,?_⟩
  · intro hf
    have hm : m.val=0 := of_decide_eq_true (hfirst.symm.trans hf)
    exact ⟨hc.2.2.1 hf,by have := c.isLt; omega⟩
  · intro hf
    have hm : m.val=run.original.bits.length-1 :=
      of_decide_eq_true (hfinal.symm.trans hf)
    exact ⟨(hc.2.2.2 hf).1,(hc.2.2.2 hf).2,by omega⟩
  · intro hd
    have hm : run.original.bits.length-1-m.val=c.val := by
      have := c.isLt
      have := m.isLt
      omega
    rw [hm,List.getElem?_eq_getElem c.isLt,Option.getD_some] at hbit
    exact hbit.symm


/-- Every actual repaired deposit, including earlier generations, is
separated from every actual station of the next turned TRAVEL pass zero.
The read bit and all interval side conditions come from the same root. -/
private theorem actual_new_vs_station
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (run : DelayRun) (f g : NativeFrame)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) 0 (SourcePiece.travelStation w p mode c).context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (a b : StringMove) (ha : a ∈ (SourcePiece.delayNew run dep).moves f.turn)
    (hb : b ∈ (SourcePiece.travelStation w p mode c).moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hbits := actual_next_read_bits run f g (SourcePiece.travelStation w p mode c) hA hB hd ht
  change w.bits=run.original.bits at hbits
  let co : Fin run.original.bits.length := ⟨c.val,by rw [←hbits]; exact c.isLt⟩
  have hdep := dep
  obtain ⟨ph,bit,first,final,hkey⟩ := hdep
  obtain ⟨m,hgen,hph,hv,hfirst,hfinal,hread⟩ :=
    actual_station_interval_inputs run f hA ph bit first final hkey co
  have hheight := deposit_height run.generation m.val ph hgen hph
  have hlen : run.word.bits.length=run.original.bits.length :=
      Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hL : 0 < run.word.bits.length := by rw [hlen]; have := hw.2; omega
  obtain ⟨q,hq,hqa⟩ := actual_new_position run dep ph bit first final hkey f.turn hL a ha
  rw [hlen] at hqa
  have hp := List.mem_map_of_mem (f := Prod.fst) hb
  rw [Tile.Construction.Travel.Consistent.station_positions] at hp
  obtain ⟨e,he,hbe⟩ := List.mem_map.mp hp
  have hqb : Tile.Construction.Passes.Lift.Lift1J.P3 b.1=Tile.Construction.Chain.LiftOutBox.sx
      (32*(c.val:Int)) e.c := by rw [←hbe]; rfl
  intro hworld
  have hn := actual_turn_native_equation run f g (SourcePiece.travelStation w p mode c) hA hB hd ht
      a b hworld
  have heq := native_new_station_equation run.original.bits.length run.generation c.val
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) m
        (by have := hw.2; omega) q e.c a b hqa hqb hheight hn
  have hread' : (run.original.bits.length:Int)-1-m.val-c.val=0 → w.bits[c.val]=bit := by
    intro hzero
    have hh := hread hzero
    simpa only [co,hbits] using hh
  exact repaired_station_intervals_ne
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph)
    ((run.original.bits.length:Int)-1-m.val-c.val) bit first final w.bits[c.val]
    (Tile.Construction.Travel.TrvControl.written
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt (.travel mode) w.bits c.val)
          w.bits[c.val])
    p q e hv hfirst hfinal hread' (by
      rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,
          Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners] at hq
      exact hq) he heq


private theorem native_tail_turn_checked :
    Tile.Construction.Passes.Out.BtermLiftJ.tailC.all (fun q => decide
      ((q.1=0 ∨ q.1=1) ∧ 2 ≤ q.2.1))=true := by decide

private theorem native_segment_turn_checked (ph : Tile.Construction.Family.SelectKeyedRoute.Phase) :
    (Tile.Construction.Passes.Out.BtermLiftJ.segC ph).all (fun q => decide
      (8 ≤ q.2.1 ∧ (q.2.1=8 → q.1 ≤ -30 → 5 ≤ q.2.2)))=true := by
  cases ph <;> decide

private theorem native_head_turn_checked :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst).all (fun q => decide
      (8 ≤ q.2.1 ∧ (q.2.1=8 → 6 ≤ q.2.2)))=true := by decide

private def TurnRouteGeometry (L : Nat) (r : Tile.Construction.Passes.Lift.Lift1J.Pt) : Prop :=
  ((r.1=32*(L:Int)-1 ∨ r.1=32*(L:Int)) ∧ 2 ≤ r.2.1) ∨
  (8 ≤ r.2.1 ∧ (r.2.1=8 → -4 ≤ r.1 → r.1 ≤ -1 → 5 ≤ r.2.2))

private theorem emitted_route_turn_geometry (L : Nat) (hL : 2 ≤ L)
    (r : Tile.Construction.Passes.Lift.Lift1J.Pt)
    (hr : r ∈ Tile.Construction.Travel.AdjacentConsistent.trvCells (L-1)) :
        TurnRouteGeometry L r := by
  have hlen : L-1+1=L := by omega
  simp only [Tile.Construction.Travel.AdjacentConsistent.trvCells,
    Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,List.mem_cons,
        List.mem_append] at hr
  rcases hr with he | ht | hf | hm | hh
  · rw [he]
    exact Or.inl ⟨Or.inl (by simp [Tile.Construction.Passes.Out.BtermLiftJ.headCell,
        Tile.Construction.Passes.Out.BtermLiftJ.sh,hlen]),
      by simp [Tile.Construction.Passes.Out.BtermLiftJ.headCell,
          Tile.Construction.Passes.Out.BtermLiftJ.sh]⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    have hb := of_decide_eq_true (List.all_eq_true.mp native_tail_turn_checked q hq)
    exact Or.inl ⟨by simp only [Tile.Construction.Passes.Out.BtermLiftJ.sh,Prod.fst_add,
                        Prod.fst]; omega,
      by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.2⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
    have hb := of_decide_eq_true (List.all_eq_true.mp (native_segment_turn_checked .first) q hq)
    refine Or.inr ⟨by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.1,?_⟩
    intro hy hlo hhi
    have hqx : q.1 ≤ -30 := by
      simp only [Tile.Construction.Passes.Out.BtermLiftJ.sh,Prod.fst_add,Prod.fst] at hhi
      omega
    simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.2
        (by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hy) hqx
  · obtain ⟨k,hk,hkm,q,hq,rfl⟩ := Tile.Construction.Passes.Out.BtermLiftJ.mem_segsC hm
    have hb := of_decide_eq_true (List.all_eq_true.mp (native_segment_turn_checked .middle) q hq)
    refine Or.inr ⟨by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.1,?_⟩
    intro hy hlo hhi
    have hqx : q.1 ≤ -30 := by
      simp only [Tile.Construction.Passes.Out.BtermLiftJ.sh,Prod.fst_add,Prod.fst] at hhi
      omega
    simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.2
        (by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hy) hqx
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hh
    have hb := of_decide_eq_true (List.all_eq_true.mp native_head_turn_checked q hq)
    refine Or.inr ⟨by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hb.1,?_⟩
    intro hy hlo hhi
    have hh := hb.2 (by simpa [Tile.Construction.Passes.Out.BtermLiftJ.sh] using hy)
    change 5 ≤ q.2.2+0
    omega

/-- Every original repaired deposit is disjoint from the entire emitted
route of the next turned TRAVEL pass zero. Only original source corner
bounds and the actual final-output index are used. -/
private theorem actual_new_vs_route
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    (run : DelayRun) (f g : NativeFrame)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (w : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) w.bits)=some
          (.live key))
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hB : At n root bay s (idx+1) 0 (SourcePiece.travelRoute w p mode key live).context g)
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (a b : StringMove) (ha : a ∈ (SourcePiece.delayNew run dep).moves f.turn)
    (hb : b ∈ (SourcePiece.travelRoute w p mode key live).moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hbits := actual_next_read_bits run f g (SourcePiece.travelRoute w p mode key live) hA hB hd
      ht
  change w.bits=run.original.bits at hbits
  have hdep := dep
  obtain ⟨ph,bit,first,final,hkey⟩ := hdep
  obtain ⟨m,hgen,hph,hbit,hfirst,hfinal⟩ := actual_deposit_index run f hA ph bit first final hkey
  have hc := Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions run.finalState ph
      bit first final hkey
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hA
  have hlen : run.word.bits.length=run.original.bits.length :=
      Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hL : 0 < run.word.bits.length := by rw [hlen]; have := hw.2; omega
  obtain ⟨q,hq,hqa⟩ := actual_new_position run dep ph bit first final hkey f.turn hL a ha
  rw [hlen] at hqa
  have hbR : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈
      Tile.Construction.Travel.AdjacentConsistent.trvCells (run.original.bits.length-1) := by
    rw [←hbits,←Tile.Construction.Travel.AdjacentConsistent.travel_route_cells w p mode key live
        g.turn]
    exact List.mem_map_of_mem hb
  have hr := emitted_route_turn_geometry _ hw.2 _ hbR
  have hbound := repaired_points_turn_bounds ph bit first final ⟨hc.1,hc.2.1⟩ hc.2.2.2 q hq
  intro hworld
  have hn := actual_turn_native_equation run f g (SourcePiece.travelRoute w p mode key live) hA hB
      hd ht a b hworld
  have hax := congrArg Prod.fst hqa
  have hay := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.1) hqa
  have haz := congrArg (fun p : Tile.Construction.Passes.Lift.Lift1J.Pt => p.2.2) hqa
  have hx := congrFun hn (0:Fin 3)
  have hy := congrFun hn (1:Fin 3)
  have hz := congrFun hn (2:Fin 3)
  have hcast : ((run.original.bits.length-1:Nat):Int)=(run.original.bits.length:Int)-1 := by
    have := hw.2
    omega
  simp only [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Chain.LiftOutBox.sx,hcast]
      at hax hay haz
  simp only [turnedTravelPoint,Pi.add_apply,pos_x,pos_y,pos_z,Nat.cast_zero,
    mul_zero,add_zero,zero_add] at hx hy hz
  rcases hr with ⟨hrx,hry⟩ | ⟨hry,hrz⟩
  · change b.1 0=32*(run.original.bits.length:Int)-1 ∨
      b.1 0=32*(run.original.bits.length:Int) at hrx
    change 2 ≤ b.1 1 at hry
    have hnegative : q.2.1 < 0 := by omega
    have hlow := hbound.2.1 hnegative
    omega
  · change 8 ≤ b.1 1 at hry
    have hfinalTrue : final=true := by
      cases final
      · have hx46 := hbound.1
        change q.1 ≤ 46 at hx46
        omega
      · rfl
    have hx52 : q.1=52 := by
      have hh := hbound.1
      rw [hfinalTrue] at hh
      change q.1 ≤ 52 at hh
      omega
    have hs := hbound.2.2 hx52
    have hm : m.val=run.original.bits.length-1 := of_decide_eq_true (hfinal.symm.trans hfinalTrue)
    have hheight := deposit_height run.generation m.val ph hgen (by simpa only [hgen] using hph)
    have hy8 : b.1 1=8 := by omega
    have hworldY : -4 ≤ b.1 0 ∧ b.1 0 ≤ -1 := by
      rw [hm,hcast] at hheight
      omega
    have hz5 := hrz hy8 hworldY.1 hworldY.2
    change 5 ≤ b.1 2 at hz5
    omega


private theorem retained_or_new (P : SourcePiece) (run : DelayRun)
    (hk : P.context.kind=.delay run) (hL : 1 ≤ run.word.bits.length) (turn : Fin 4)
    (a : StringMove) (ha : a ∈ P.moves turn) :
    a.1 0 ≤ 32*(run.word.bits.length:Int) ∨
      ∃ dep : (∃ ph bit first final,run.key=.deposit ph bit first final), P=.delayNew run dep := by
  cases P
  case delayStation r c =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨a0,ha0,rfl⟩ := ha
    change a0 ∈ Tile.Construction.Passes.Delay.Driver.localMoves run.mode run.parity
      (Tile.Construction.Passes.Out.OutgoingSource.controlAt
          Tile.Construction.Passes.Delay.Control.delta run.initial run.word.bits c.val)
      run.word.bits[c.val] at ha0
    have hb := Tile.Construction.Passes.Delay.Driver.localMoves_geometry run.mode run.parity _ _ a0
        ha0
    have hc := c.isLt
    rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
    left
    simp only [Position.translate,pos,Pi.add_apply,Matrix.cons_val_zero,Matrix.vecHead]
    have hx := hb.2.1
    change a0.1 0 ≤ 31 at hx
    omega
  case delayIdle r ph hkey =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨a0,ha0,rfl⟩ := ha
    left
    rcases Tile.Construction.Passes.Delay.Cube.mem_continuing _ _ _ _ ha0 with hpre | hrest
    · unfold Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece at hpre
      have hb := Tile.Construction.Passes.Delay.Cube.tail_box _ _ _
          (Tile.Construction.Passes.Delay.Cube.mem_points _ _ hpre)
      have hx := hb.2.1
      change a0.1 0 ≤ (32*(run.word.bits.length:Int)-1)+1 at hx
      change a0.1 0 ≤ 32*(run.word.bits.length:Int)
      omega
    · exact (Tile.Construction.Passes.Delay.Cube.rest_box _ _ _ _ hL hrest).2.1
  case delayNew r dep =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    exact Or.inr ⟨dep,rfl⟩
  case delayTail r dep hc =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.moves,List.mem_map] at ha
    obtain ⟨a0,ha0,rfl⟩ := ha
    left
    rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at ha0
    exact (Tile.Construction.Passes.Delay.Cube.rest_box _ _ _ _ hL ha0).2.1
  all_goals simp [SourcePiece.context] at hk

/-- All four original DELAY-to-turned-TRAVEL interfaces, with every
older deposit generation retained. Original rooted At and actual source
membership produce the turn, next-pass-zero and shared read-bit facts. -/
theorem delay_travel_legs_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hd : segAt bay idx=.dly stage) (ht : segAt bay (idx+1)=.trv stage)
    (hA : At n root bay s idx i P.context f) (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) : f.place a.1 ≠ g.place b.1 := by
  have hclA := hA.2.2.2.2
  rw [hd] at hclA
  obtain ⟨run,hctx,_,_,_,_,_,_⟩ := hclA
  have hArun : At n root bay s idx i ⟨run.word,.delay run⟩ f := by
    simpa only [←hctx] using hA
  have hkindP : P.context.kind=.delay run := congrArg
      Tile.Construction.Passes.Out.OutgoingSource.RunContext.kind hctx
  have hwordP : P.context.word=run.word :=
      congrArg Tile.Construction.Passes.Out.OutgoingSource.RunContext.word hctx
  intro hworld
  have hn := actual_turn_native_equation run f g Q hArun hB hd ht a b hworld
  have hj := native_candidate_newpass_zero run f g P Q hArun hB ht hkindP a b ha hb hn
  subst j
  obtain ⟨_,_,_,hw,_⟩ := Tile.Construction.Passes.Delay.AdjacentConsistent.at_delay_source_data run
      f hArun
  have hlen : run.word.bits.length=run.original.bits.length :=
      Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hL : 1 ≤ run.word.bits.length := by rw [hlen]; have := hw.2; omega
  rcases retained_or_new P run hkindP hL f.turn a ha with hx | ⟨dep,rfl⟩
  · have hstd := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
    rw [ht] at hstd
    have hy := hstd.2.2.1
    change -1 ≤ b.1 1 at hy
    have heX := congrFun hn (0:Fin 3)
    change 0+a.1 0=32*(run.original.bits.length:Int)+12+17*(0:Int)+b.1 1 at heX
    rw [hlen] at hx
    omega
  · have hclB := hB.2.2.2.2
    rw [ht] at hclB
    obtain ⟨_,_,⟨p,hkindQ⟩,_⟩ := hclB
    cases Q
    case travelStation =>
      exact actual_new_vs_station run f g dep _ _ _ _ hArun hB hd ht a b ha hb hworld
    case travelRoute =>
      exact actual_new_vs_route run f g dep _ _ _ _ _ hArun hB hd ht a b ha hb hworld
    all_goals simp [SourcePiece.context] at hkindQ

#check delay_travel_legs_source_ne
#print axioms delay_travel_legs_source_ne
#print axioms actual_new_vs_station
#print axioms actual_new_vs_route
#print axioms repaired_station_intervals_ne
#print axioms repaired_points_turn_bounds
#print axioms actual_station_interval_inputs

end Tile.Construction.Passes.Delay.TurnConsistent
