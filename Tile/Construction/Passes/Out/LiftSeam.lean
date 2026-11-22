/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.CopyHandoffSeams

/-!
# The original whole OUT pass hands off to the whole LIFT pass

The checked keyed-return launch is applied to the actual BTERM endpoint
and the actual first complete LIFT reader. The original At advancement
supplies the next word's nonemptiness and live key. The root-turn equation
already carried by O_at supplies the exact CBP renderer frame.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Out.LiftSeam
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos zm)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece WordVersion OutExit
    plainTile)
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Intake.DeliveryLinks (Move SLink)
open Tile.Construction.Passes.Fup.Links (Seam)
noncomputable section

private theorem keyed_placed_eq (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove) :
    Tile.Construction.Return.KeyedReturnLinks.placed f ms=placed f ms := rfl

private theorem bterm_ne_nil (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (f : NativeFrame) :
    placed f ((SourcePiece.bterm w side odd ex).moves f.turn) ≠ [] := by
  rw [Tile.Construction.Arm.Parents.bterm_source]
  change Tile.Construction.Return.KeyedReturnLinks.placed f
      (Tile.Construction.Arm.Passes.toCbp ex).returnMoves ≠ []
  rw [Tile.Construction.Return.KeyedReturnLinks.placed_returnMoves]
  obtain ⟨rest,hr⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (w.bits.length-1)
  simp [hr]

/-- The actual rendered BTERM launch reaches the complete first reader
of any nonempty productive LIFT word at the source's exact shifted frame. -/
private theorem bterm_lift_pass_seam (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (f : NativeFrame)
    (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (v : WordVersion)
    (hw : v.bits ≠ [])
    (hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 v.bits)=some key) :
    let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
    let f' := f.shift (pos 0 17 0)
    Seam (placed f ((SourcePiece.bterm w side odd ex).moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ⟨v,.lift1 p⟩).flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  classical
  dsimp only
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  let f' := f.shift (pos 0 17 0)
  let key := hex.choose
  have hp : Tile.Construction.Arm.Passes.liftPieces v
      p=[SourcePiece.lift1 v p key hex.choose_spec] := by
    simp only [Tile.Construction.Arm.Passes.liftPieces,dif_pos hex] <;> rfl
  cases hbits : v.bits with
  | nil => exact False.elim (hw hbits)
  | cons bit rest =>
    have hhead := Tile.Construction.Passes.Lift.PaintLiftPass.lift1_pass_head p key bit rest
    have hh :
        ((Tile.Construction.Arm.Passes.passPieces ⟨v,.lift1 p⟩).flatMap fun P =>
            placed f' (P.moves f'.turn)).head?=
        some (f'.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)),plainTile f'.turn
          (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
              Tile.Construction.Passes.Lift.Lft1Control.initial bit .lu)) := by
      simp only [Tile.Construction.Arm.Passes.passPieces,hp,List.flatMap_singleton,
          SourcePiece.moves,
        placed,List.map_map,List.head?_map,hbits,hhead,Option.map_some]
      rfl
    intro a b ha hb
    rw [hh] at hb
    cases hb
    rw [Tile.Construction.Arm.Parents.bterm_source,←keyed_placed_eq] at ha
    let xs := Tile.Construction.Return.KeyedReturnLinks.placed f
        (Tile.Construction.Arm.Passes.toCbp ex).returnMoves
    have hn : 0 < xs.length := by
      have he := bterm_ne_nil w side odd ex f
      rw [Tile.Construction.Arm.Parents.bterm_source,←keyed_placed_eq] at he
      exact List.length_pos_of_ne_nil he
    let i := xs.length-1
    have hi : i < xs.length := by dsimp [i];omega
    have hilast : i+1=xs.length := by dsimp [i];omega
    have hx := Tile.Construction.Tower.PredSeams.getElem_of_getLast? xs i hi hilast ha
    have hface :
        (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
            Tile.Construction.Passes.Lift.Lft1Control.initial bit .lu)
          Tile.Construction.Family.SelectKeyedRoute.zm=
        some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd
            (Tile.Construction.Arm.Passes.toCbp ex).key) := by
      have hpar : p=Tile.Construction.Passes.Out.BtermLiftJ.liftParity odd := by cases odd <;> rfl
      rw [hpar]
      exact Tile.Construction.Passes.Out.BtermLiftJ.bterm_launch_eq_lift1_lu side odd bit
    have hc := Tile.Construction.Return.KeyedReturnLinks.return_launch
        (Tile.Construction.Arm.Passes.toCbp ex) f hf
      (Tile.Construction.Passes.Lift.Lft1Reader.readerTile p
          Tile.Construction.Passes.Lift.Lft1Control.initial bit .lu) hface i hilast
    rw [hx] at hc
    have hpos : f'.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1))=
        f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
            ((0,18,1)+Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
      rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
      congr 1
      funext d
      fin_cases d <;> rfl
    rw [←hpos] at hc
    have hft : f'.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := hf
    simpa only [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,hft] using hc

/-- The actual whole OUT list ends in its chosen BTERM's emitted return. -/
private theorem out_last (w : WordVersion) (side : Fin 4) (odd : Bool)
    (he : Nonempty (OutExit w side odd)) (f : NativeFrame) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        placed f (P.moves f.turn)).getLast?=
      (placed f ((SourcePiece.bterm w side odd (Classical.choice he)).moves f.turn)).getLast? := by
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
      dif_pos he,
    List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [←List.append_assoc,List.getLast?_append_of_ne_nil _
    (bterm_ne_nil w side odd (Classical.choice he) f)]

/-- Every actual original OUT handoff meets its actual complete LIFT pass.
Nonempty output and a live LIFT key come from the advanced original At,
not from a new caller premise. The existing O_at turn datum fixes CBP's renderer. -/
theorem out_lift_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion) (side : Fin 4) (odd : Bool)
    (f : NativeFrame) (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hs : root.frame.turn.val=s%4)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=some (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  classical
  by_cases he : Nonempty (OutExit w side odd)
  · let ex := Classical.choice he
    have hl : (Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).getLast?=
        some (SourcePiece.bterm w side odd ex) := by
      simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
          dif_pos he,
        List.getLast?_append,List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or] <;> rfl
    have hhand : (SourcePiece.bterm w side odd ex).handoff f=some (.outgoing ctx' f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hnext
    obtain ⟨idx',i',-,hA'⟩ := Tile.Construction.Arm.Passes.adv_at hcb hA hhand
    have hf := Tile.Construction.Arm.Geometry.at_frameCompatible
        (P := SourcePiece.bterm w side odd ex) hs hA
    have hshape : ctx'=⟨w.write (SourcePiece.bterm w side odd ex).output,
        .lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ ∧
            f'=f.shift (pos 0 17 0) := by
      simpa only [SourcePiece.handoff,Option.some.injEq,
          Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
        using hhand.symm
    obtain ⟨rfl,rfl⟩ := hshape
    have hw := Tile.Construction.Arm.Parents.at_bits_nonempty hA'
    have hk := Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_key_of_at _ _ _ hcb hA'
    intro a b ha hb
    rw [out_last w side odd he f] at ha
    exact bterm_lift_pass_seam w side odd ex f hf _ hw hk a b ha hb
  · have hz : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=none := by
      simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
          Tile.Construction.Arm.Passes.outPieces,
        dif_neg he,List.getLast?_nil,Option.bind_none]
    rw [hz] at hnext
    cases hnext

#check @out_lift_at
#print axioms out_lift_at
#print axioms bterm_lift_pass_seam
end
end Tile.Construction.Passes.Out.LiftSeam
