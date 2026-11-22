/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Parents

/-! The final DELAY-to-TRAVEL seam of the original outgoing schedule.
The original At clause produces the final phase, output bit, word length
and frames; the proof retains both complete installed endpoint tiles. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Passes.Delay.TravelSeam

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Passes.Out.OutgoingEnvelope (At)
open Tile.Construction.Intake.DeliveryLinks (Move SLink)

/-- The source final generation is the only admissible final deposit. -/
private theorem at_final_key
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame)
    (hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .dly j)
    {ph : Nat} {bit first : Bool}
    (hk : run.key = .deposit ph bit first true) :
    run.generation = Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits ∧
    ph = run.generation % 32 ∧ bit = true ∧ first = false ∧
    frame = run.frame ∧
    2 ≤ run.original.bits.length := by
  have hcl := hA.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨r,hctx,hframe,_,_,_,hword,hbound⟩ := hcl
  have hr : r = run := by
    have hkind := congrArg RunContext.kind hctx
    simpa only [RunContext.kind,RunKind.delay.injEq] using hkind.symm
  subst r
  have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
    rw [hword]
    exact Tile.Construction.Passes.Out.OutgoingEnvelope.stoppable_of_render _ _
  have hG : run.generation =
      Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
    rcases Nat.lt_or_eq_of_le hbound with hlt | heq
    · obtain ⟨phase,hcase⟩ :=
        (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hlt
      rw [← Tile.Construction.Passes.Delay.Generation.run_key_eq, hk] at hcase
      rcases hcase with h | ⟨b,f,h⟩ <;> cases h
    · exact heq
  have hkEnd := Tile.Construction.Passes.Delay.Generation.key_last run hstop hG
  rw [hk] at hkEnd
  have hparts : ph = Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits %
      32 ∧
      bit = true ∧ first = false := by
    simpa only [Tile.Construction.Passes.Delay.Control.DKey.deposit.injEq, and_true] using hkEnd
  rcases hparts with ⟨hphase,hbit,hfirst⟩
  exact ⟨hG, by rw [hG]; exact hphase, hbit, hfirst,
    hframe, hstop.2⟩

/-- Scheduled phase arithmetic. No arbitrary word table or source census. -/
private theorem scheduled_gate_y (L g ph : Nat)
    (hL : 2 ≤ L)
    (hg : g = Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1))
    (hph : ph = g % 32) :
    (17 : Int) * (g : Int) +
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph + 4 =
        32 * (L : Int) - 11 := by
  have hq : (17 * g + 15) / 32 = L - 1 := by
    change Tile.Construction.Passes.Delay.Word.outsBefore g = L-1
    rw [hg]
    exact Tile.Construction.Passes.Delay.Word.outsBefore_phasePass (L-1)
  have hOut : Tile.Construction.Passes.Delay.Word.isOutPhase (g % 32) = true := by
    apply (Tile.Construction.Passes.Delay.Word.output_iff g).mp
    rw [hg, Tile.Construction.Passes.Delay.Word.outsBefore_phasePass]
  have hPhase :
      Tile.Construction.Passes.Delay.Control.outputPhase
        (⟨g % 32, Nat.mod_lt g (by omega)⟩ : Fin 32) = true := by
    have hh : g % 32 < 32 := Nat.mod_lt g (by decide)
    dsimp only [Tile.Construction.Passes.Delay.Word.isOutPhase] at hOut
    rw [dif_pos hh] at hOut
    exact hOut
  have hOffset :=
    Tile.Construction.Passes.Delay.StageGeometry.depositOffset_bounds
      (⟨g % 32, Nat.mod_lt g (by omega)⟩ : Fin 32) hPhase
  have hRem : (17 * g) % 32 ≤ 16 := by
    have hmod : (17 * (g % 32)) % 32 = (17 * g) % 32 := by
      simp [Nat.mul_mod]
    simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at hOffset
    rw [hmod] at hOffset
    omega
  have hDiv := Nat.mod_add_div (17*g) 32
  have hDiv15 := Nat.mod_add_div (17*g+15) 32
  have hNat : 17*g = 32*(L-1) + (17*g)%32 := by omega
  have hCast := congrArg (fun k : Nat => (k : Int)) hNat
  have hRemMod : (17*ph)%32 = (17*g)%32 := by
    rw [hph]
    simp [Nat.mul_mod]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset, hRemMod]
  have hsub : (L - 1 : Nat) + 1 = L := by omega
  have hsubInt : ((L - 1 : Nat) : Int) = (L : Int) - 1 :=
    Nat.cast_sub (by omega)
  push_cast at hCast
  rw [hsubInt] at hCast
  omega

/-- Lattice calculation of the actual rotated recipient frame. -/
private theorem scheduled_neighbor (run : DelayRun)
    (ph : Nat)
    (hL : 2 ≤ run.original.bits.length)
    (hg : run.generation =
      Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits)
    (hph : ph = run.generation % 32) :
    nbr
      (run.frame.place
        (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.word.bits.length
            (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)))
              zp =
      run.turnedFrame.place (pos (-1) 1 1) := by
  have hLen : run.word.bits.length = run.original.bits.length := by
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length =
      run.original.bits.length
    exact Tile.Construction.Passes.Delay.Word.stageRow_length _ _
  have hY := scheduled_gate_y run.original.bits.length run.generation ph
    hL (by simpa [Tile.Construction.Passes.Delay.Generation.lastGeneration] using hg) hph
  have hc : run.word.bits.length - 1 < run.word.bits.length := by omega
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  rw [hLen]
  rcases run with ⟨original, ⟨origin, turn⟩, mode, parity, generation⟩
  fin_cases turn <;> funext d <;> fin_cases d <;>
    simp [DelayRun.frame,DelayRun.turnedFrame,NativeFrame.place,
      QuarterTurn.rotatePosition,Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp,Tile.Construction.Native.QT.rho,
      Position.translate, pos, nbr, zp,Direction.step,
      AxisSign.coefficient,Pi.single_apply,
      Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two] at * <;> omega

/-- The literal first TRAVEL station of the handoff target is the initial LU. -/
private theorem actual_travel_first
    (run : DelayRun) (ph : Nat)
    (hL : 0 < run.original.bits.length) :
    let w := run.word.write run.original.bits
    let p := Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity ph
    let mu := Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode
    let F := run.turnedFrame
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mu⟩).flatMap
        (fun P => placed F (P.moves F.turn))).head? =
      some (F.place (pos (-1) 1 1),
        Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU F.turn run.mode p) := by
  dsimp only
  let w := run.word.write run.original.bits
  let p := Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity ph
  let mu := Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode
  let F := run.turnedFrame
  have hwlen : 0 < w.bits.length := by simpa [w,WordVersion.write] using hL
  have hh := Tile.Construction.Arm.Parents.travelStation_head w p mu
    (⟨0,hwlen⟩ : Fin w.bits.length) F
  have hh' : (placed F
      ((SourcePiece.travelStation w p mu (⟨0,hwlen⟩ : Fin w.bits.length)).moves
        F.turn)).head? =
      some (F.place (pos (-1) 1 1),
        Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU F.turn run.mode p) := by
    rw [hh]
    have hcol :
        Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length 0 = pos 0 0 0 := by
      simpa [pos] using
        (Tile.Construction.Dispatch.Cube.columnOrigin_coords w.bits.length 0 hwlen)
    rw [hcol]
    have hc :
        Engine.stateAt (.travel mu) w.bits 0 =
          Tile.Construction.Travel.TrvControl.initial mu := rfl
    rw [hc, Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
    simp [Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU,
      Tile.Construction.Passes.Delay.DepositTravelBoundary.initialLU,
          Tile.Construction.Travel.TrvReader.readerTile,
      NativeFrame.place, Position.translate, pos, mu]
  have hblocks := Tile.Construction.Passes.Fup.Links.head?_flatMap hwlen
    (fun c : Fin w.bits.length =>
      placed F ((SourcePiece.travelStation w p mu c).moves F.turn)) hh'
  simpa only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces,
    List.flatMap_append,List.flatMap_map] using
      Tile.Construction.Passes.Fup.Links.head?_append_of hblocks

/-- The full final generation ends at the actual repaired-deposit tile. -/
private theorem actual_delay_last
    (run : DelayRun) (ph : Nat)
    (hk : run.key = .deposit ph true false true)
    (frame : NativeFrame) :
    let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run
      ⟨ph,true,false,true,hk⟩
    ((Tile.Construction.Arm.Passes.delayPieces run).flatMap
      (fun P => placed frame (P.moves frame.turn))).getLast? =
      some
        (frame.place (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.word.bits.length
            (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)),
         Tile.Construction.Passes.Delay.DepositRepairStock.newTile a frame.turn
           (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)) := by
  dsimp only
  let dep : ∃ phase bit first fin, run.key = .deposit phase bit first fin :=
    ⟨ph,true,false,true,hk⟩
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep
  have hfinal : Tile.Construction.Arm.Passes.delayEnd run = [.delayNew run dep] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all [Tile.Construction.Passes.Delay.West.continuing]
    rename_i ph' hcase
    have hbad := hk.symm.trans hcase
    cases hbad
  have hgeom : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a)
      (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a) =
        (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0) := by
    exact (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hk).1
  have hl := Tile.Construction.Arm.Parents.delayNew_last run dep frame
  dsimp only at hl
  rw [hgeom] at hl
  simp only [Tile.Construction.Arm.Passes.delayPieces,hfinal,List.flatMap_append,
    List.flatMap_map,List.flatMap_singleton,
    List.getLast?_append,Option.some_or] 
  rw [hl]
  rfl

/-- Scheduled original handoff: the exact last DELAY tile positively bonds
    to the exact first TRAVEL tile of its original outgoing passPieces. -/
private theorem scheduled_delay_travel_seam_of_leg
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame)
    (hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .dly j)
    (ph : Nat) (bit first : Bool)
    (hkey : run.key = .deposit ph bit first true) :
    let P := SourcePiece.delayNew run ⟨ph,bit,first,true,hkey⟩
    let next := P.handoff frame
    ∃ (ctx : RunContext) (f' : NativeFrame),
      next = some (.outgoing ctx f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
          (fun P => placed frame (P.moves frame.turn)))
        ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          (fun Q => placed f' (Q.moves f'.turn))) := by
  obtain ⟨hg,hph,hb,hfirst,hframe,hL⟩ :=
    at_final_key run frame hA hseg hkey
  subst bit
  subst first
  subst frame
  let dep : ∃ phase bit first fin, run.key = .deposit phase bit first fin :=
    ⟨ph,true,false,true,hkey⟩
  let a := Tile.Construction.Passes.Out.OutgoingSource.depositParams run dep
  let p := Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity ph
  let mu := Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode
  let w := run.word.write run.original.bits
  let F := run.turnedFrame
  have hhand :
      (SourcePiece.delayNew run dep).handoff run.frame =
        some (.outgoing ⟨w,.travel p mu⟩ F) := by
    simp [SourcePiece.handoff, hkey,w,p,mu,F]
  refine ⟨⟨w,.travel p mu⟩,F,hhand,?_⟩
  have hend := actual_delay_last run ph hkey run.frame
  have hstart := actual_travel_first run ph (by omega)
  have hp : nbr
      (run.frame.place (Position.translate
        (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin run.word.bits.length
          (run.word.bits.length-1))
        (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)))
            zp =
      F.place (pos (-1) 1 1) :=
    scheduled_neighbor run ph hL hg hph
  have hturn : F.turn = (1 : Fin 4) + run.frame.turn := by
    simp [F,DelayRun.turnedFrame,DelayRun.frame]
  have hstrength := (Tile.Construction.Passes.Delay.DepositRepairContacts.final_contact
      a run.frame.turn ph true false hkey).2.2
  rw [← hturn] at hstrength
  intro x y hx hy
  simp only [Tile.Construction.Arm.Passes.passPieces] at hx
  rw [hend] at hx
  rw [hstart] at hy
  cases hx
  cases hy
  apply Tile.Construction.Arm.Parents.physical_bond_sLink _ _ zp hp
  have hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Passes.Delay.DepositRepairStock.newTile a run.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a))
      (Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU F.turn a.1
        (Tile.Construction.Passes.Delay.Control.uniformLaunch a.2.1 ph)) zp := by omega
  simpa only [p,mu,w,F,a,depositParams] using hpositive


/-- The original At clause itself identifies a DELAY leg. -/
private theorem at_delay_leg {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame) :
    ∃ j, Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .dly j := by
  have hcl := hA.2.2.2.2
  have hk : (⟨run.word,.delay run⟩ : RunContext).kind = .delay run := rfl
  cases hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | dly j => exact ⟨j,rfl⟩
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hk; cases hk
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
        rw [hp] at hk <;> cases hk
  | trv j => rw [hseg] at hcl; obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl; rw [hp] at hk; cases hk
  | tdm j => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hseg] at hcl; obtain ⟨-,h3,p,hp,-⟩ := hcl; rw [hp] at hk; cases hk

/-- The original scheduled final DELAY generation bonds to the exact first
full tile of its own outgoing TRAVEL continuation. -/
theorem scheduled_delay_travel_seam
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (frame : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ frame)
    (ph : Nat) (bit first : Bool)
    (hkey : run.key = .deposit ph bit first true) :
    let P := SourcePiece.delayNew run ⟨ph,bit,first,true,hkey⟩
    ∃ (ctx : RunContext) (f' : NativeFrame),
      P.handoff frame = some (.outgoing ctx f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
          (fun P => placed frame (P.moves frame.turn)))
        ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          (fun Q => placed f' (Q.moves f'.turn))) := by
  obtain ⟨j,hseg⟩ := at_delay_leg run frame hA
  exact scheduled_delay_travel_seam_of_leg run frame hA hseg ph bit first hkey

end Tile.Construction.Passes.Delay.TravelSeam

#print axioms Tile.Construction.Passes.Delay.TravelSeam.scheduled_delay_travel_seam
#check @Tile.Construction.Passes.Delay.TravelSeam.scheduled_delay_travel_seam
