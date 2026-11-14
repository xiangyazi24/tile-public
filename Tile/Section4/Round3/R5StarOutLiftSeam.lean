/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarLiftCopyHandoffSeams

/-!
# The original whole OUT pass hands off to the whole LIFT pass

The checked keyed-return launch is applied to the actual BTERM endpoint
and the actual first complete LIFT reader. The original At advancement
supplies the next word's nonemptiness and live key. The root-turn equation
already carried by O_at supplies the exact CBP renderer frame.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarOutLiftSeam
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos zm)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Section4.U4
open R5StarOutgoingSource (NativeFrame SourcePiece WordVersion OutExit plainTile)
open R5StarDeliveryMoves (placed)
open R5StarDeliveryLinks (Move SLink)
open R5StarFupLinks (Seam)
noncomputable section

private theorem keyed_placed_eq (f : NativeFrame) (ms : List R5StarOutgoingSource.StringMove) :
    R5StarKeyedReturnLinks.placed f ms=placed f ms := rfl

private theorem bterm_ne_nil (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (f : NativeFrame) :
    placed f ((SourcePiece.bterm w side odd ex).moves f.turn) ≠ [] := by
  rw [R5StarArmParents.bterm_source]
  change R5StarKeyedReturnLinks.placed f (R5StarArmPasses.toCbp ex).returnMoves ≠ []
  rw [R5StarKeyedReturnLinks.placed_returnMoves]
  obtain ⟨rest,hr⟩ := R5StarKeyedReturnLinks.bodyM_cons (w.bits.length-1)
  simp [hr]

/-- The actual rendered BTERM launch reaches the complete first reader
of any nonempty productive LIFT word at the source's exact shifted frame. -/
private theorem bterm_lift_pass_seam (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (f : NativeFrame)
    (hf : f.turn=CBPElbow.cbpFrameIndex side) (v : WordVersion)
    (hw : v.bits ≠ [])
    (hex : ∃ key, LiftLft1R5Shear.finalRouteKey
      (R5StarOutgoingSource.Engine.finalState .lift1 v.bits)=some key) :
    let p := DelayStructuralControl.Parity.ofBool (!odd)
    let f' := f.shift (pos 0 17 0)
    Seam (placed f ((SourcePiece.bterm w side odd ex).moves f.turn))
      ((R5StarArmPasses.passPieces ⟨v,.lift1 p⟩).flatMap fun P => placed f' (P.moves f'.turn)) := by
  classical
  dsimp only
  let p := DelayStructuralControl.Parity.ofBool (!odd)
  let f' := f.shift (pos 0 17 0)
  let key := hex.choose
  have hp : R5StarArmPasses.liftPieces v p=[SourcePiece.lift1 v p key hex.choose_spec] := by
    simp only [R5StarArmPasses.liftPieces,dif_pos hex] <;> rfl
  cases hbits : v.bits with
  | nil => exact False.elim (hw hbits)
  | cons bit rest =>
    have hhead := G10PaintLiftPass.lift1_pass_head p key bit rest
    have hh :
        ((R5StarArmPasses.passPieces ⟨v,.lift1 p⟩).flatMap fun P => placed f' (P.moves f'.turn)).head?=
        some (f'.place (R5OutBtermLiftJ.P (-1,1,1)),plainTile f'.turn
          (LiftLft1R5Reader.readerTile p LiftLft1R5Control.initial bit .lu)) := by
      simp only [R5StarArmPasses.passPieces,hp,List.flatMap_singleton,SourcePiece.moves,
        placed,List.map_map,List.head?_map,hbits,hhead,Option.map_some]
      rfl
    intro a b ha hb
    rw [hh] at hb
    cases hb
    rw [R5StarArmParents.bterm_source,←keyed_placed_eq] at ha
    let xs := R5StarKeyedReturnLinks.placed f (R5StarArmPasses.toCbp ex).returnMoves
    have hn : 0 < xs.length := by
      have he := bterm_ne_nil w side odd ex f
      rw [R5StarArmParents.bterm_source,←keyed_placed_eq] at he
      exact List.length_pos_of_ne_nil he
    let i := xs.length-1
    have hi : i < xs.length := by dsimp [i];omega
    have hilast : i+1=xs.length := by dsimp [i];omega
    have hx := R5StarPredSeams.getElem_of_getLast? xs i hi hilast ha
    have hface :
        (LiftLft1R5Reader.readerTile p LiftLft1R5Control.initial bit .lu)
          FamilySelectKeyedRouteStructural.zm=
        some (FamilySelectKeyedRouteStructural.launchSpell side odd (R5StarArmPasses.toCbp ex).key) := by
      have hpar : p=R5OutBtermLiftJ.liftParity odd := by cases odd <;> rfl
      rw [hpar]
      exact R5OutBtermLiftJ.bterm_launch_eq_lift1_lu side odd bit
    have hc := R5StarKeyedReturnLinks.return_launch (R5StarArmPasses.toCbp ex) f hf
      (LiftLft1R5Reader.readerTile p LiftLft1R5Control.initial bit .lu) hface i hilast
    rw [hx] at hc
    have hpos : f'.place (R5OutBtermLiftJ.P (-1,1,1))=
        f.place (R5OutBtermLiftJ.P ((0,18,1)+R5OutBtermLiftJ.sh 0)) := by
      rw [R5StarPredSeams.frame_shift_place]
      congr 1
      funext d
      fin_cases d <;> rfl
    rw [←hpos] at hc
    have hft : f'.turn=CBPElbow.cbpFrameIndex side := hf
    simpa only [R5StarOutgoingSource.plainTile_eq,hft] using hc

/-- The actual whole OUT list ends in its chosen BTERM's emitted return. -/
private theorem out_last (w : WordVersion) (side : Fin 4) (odd : Bool)
    (he : Nonempty (OutExit w side odd)) (f : NativeFrame) :
    ((R5StarArmPasses.passPieces ⟨w,.out side odd⟩).flatMap fun P => placed f (P.moves f.turn)).getLast?=
      (placed f ((SourcePiece.bterm w side odd (Classical.choice he)).moves f.turn)).getLast? := by
  simp only [R5StarArmPasses.passPieces,R5StarArmPasses.outPieces,dif_pos he,
    List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [←List.append_assoc,List.getLast?_append_of_ne_nil _
    (bterm_ne_nil w side odd (Classical.choice he) f)]

/-- Every actual original OUT handoff meets its actual complete LIFT pass.
Nonempty output and a live LIFT key come from the advanced original At,
not from a new caller premise. The existing O_at turn datum fixes CBP's renderer. -/
theorem out_lift_at {n : Nat} {root : R5StarOutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion) (side : Fin 4) (odd : Bool)
    (f : NativeFrame) (hcb : root.content.cb=MacroSeedR5Word.seedCB n)
    (hs : root.frame.turn.val=s%4)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f)
    (ctx' : R5StarOutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : R5StarArmPasses.passNext ⟨w,.out side odd⟩ f=some (.outgoing ctx' f')) :
    Seam ((R5StarArmPasses.passPieces ⟨w,.out side odd⟩).flatMap fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces ctx').flatMap fun P => placed f' (P.moves f'.turn)) := by
  classical
  by_cases he : Nonempty (OutExit w side odd)
  · let ex := Classical.choice he
    have hl : (R5StarArmPasses.passPieces ⟨w,.out side odd⟩).getLast?=
        some (SourcePiece.bterm w side odd ex) := by
      simp only [R5StarArmPasses.passPieces,R5StarArmPasses.outPieces,dif_pos he,
        List.getLast?_append,List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or] <;> rfl
    have hhand : (SourcePiece.bterm w side odd ex).handoff f=some (.outgoing ctx' f') := by
      simpa only [R5StarArmPasses.passNext,hl,Option.bind_some] using hnext
    obtain ⟨idx',i',-,hA'⟩ := R5StarArmPasses.adv_at hcb hA hhand
    have hf := R5StarArmGeometry.at_frameCompatible (P := SourcePiece.bterm w side odd ex) hs hA
    have hshape : ctx'=⟨w.write (SourcePiece.bterm w side odd ex).output,
        .lift1 (DelayStructuralControl.Parity.ofBool (!odd))⟩ ∧ f'=f.shift (pos 0 17 0) := by
      simpa only [SourcePiece.handoff,Option.some.injEq,R5StarOutgoingSource.HandoffTarget.outgoing.injEq]
        using hhand.symm
    obtain ⟨rfl,rfl⟩ := hshape
    have hw := R5StarArmParents.at_bits_nonempty hA'
    have hk := R5StarLiftCopyHandoffSeams.lift1_key_of_at _ _ _ hcb hA'
    intro a b ha hb
    rw [out_last w side odd he f] at ha
    exact bterm_lift_pass_seam w side odd ex f hf _ hw hk a b ha hb
  · have hz : R5StarArmPasses.passNext ⟨w,.out side odd⟩ f=none := by
      simp only [R5StarArmPasses.passNext,R5StarArmPasses.passPieces,R5StarArmPasses.outPieces,
        dif_neg he,List.getLast?_nil,Option.bind_none]
    rw [hz] at hnext
    cases hnext

#check @out_lift_at
#print axioms out_lift_at
#print axioms bterm_lift_pass_seam
end
end Tile.Section4.Round3.R5StarOutLiftSeam
