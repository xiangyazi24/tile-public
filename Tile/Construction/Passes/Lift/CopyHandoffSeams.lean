/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Parents
import Tile.Construction.Tower.PredSeams
import Tile.Construction.Return.KeyedReturnLinks
import Tile.Construction.Passes.Fup.Links

/-!
# Original LIFT and COPY physical handoffs

The full source lists keep their actual written word, complete tiles and
native frame shift. Existing native positive bonds supply the boundary;
original scheduled At supplies the nonempty word and LIFT's final key.
-/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Passes.Lift.CopyHandoffSeams

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos zp zm)
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
open Tile.Construction.Passes.Out.OutgoingSource
  (NativeFrame StringMove SourcePiece WordVersion plainTile)
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Intake.DeliveryLinks (Move SLink)
open Tile.Construction.Passes.Fup.Links (Seam)

/-! LIFT1→COPY0 and COPY0→COPY1, EXACT actual native source. -/

/-- The target frame is the original source's north+17, z+7 translation,
    retaining its quarter turn. -/
private theorem lift_shift_place (f : NativeFrame) :
    (f.shift (pos 0 17 7)).place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)) =
      f.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)) := by
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
  congr 1
  funext d
  fin_cases d <;> rfl

/-- Move the checked native edge into actual framed, fully rendered positions. -/
private theorem lift_shift_link (f : NativeFrame)
    (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (t : PhysicalTile 3 String)
    (h : Tile.Construction.Passes.Lift.PaintChain.Bonds a
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),t)) :
    SLink
      (f.place a.1, plainTile f.turn a.2)
      ((f.shift (pos 0 17 7)).place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)),
       plainTile (f.shift (pos 0 17 7)).turn t) := by
  have hs := Tile.Construction.Arm.Parents.native_bond_link f h
  rw [← lift_shift_place f] at hs
  simpa only [NativeFrame.shift] using hs

/-- Extract the exact source last element, preserving its full native tile. -/
private theorem lift1_placed_last (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits) = some key)
    (f : NativeFrame) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).getLast? = some a) :
    (placed f ((SourcePiece.lift1 w p key live).moves f.turn)).getLast? =
      some (f.place a.1, plainTile f.turn a.2) := by
  simp only [SourcePiece.moves,placed,List.map_map,List.getLast?_map,ha,
    Option.map_some]
  rfl

/-- The COMPLETE first actual COPY move, not the reference LU stand-in. -/
private theorem copy_placed_head (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Fin 2) (mu : Bool) (f : NativeFrame)
    (hw : w.bits ≠ []) :
    (placed f ((SourcePiece.copy w p j mu).moves f.turn)).head? =
      some (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,1,1)),
            plainTile f.turn (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p j mu)) := by
  cases hb : w.bits with
  | nil => exact False.elim (hw hb)
  | cons b rest =>
    have hhead := Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_head p j mu b rest
    simp only [SourcePiece.moves,placed,List.map_map,List.head?_map,hb,hhead,Option.map_some]
    rfl

/-- The word handed to COPY0 is nonempty, by the ORIGINAL LIFT engine. -/
private theorem lift_output_ne_nil (w : WordVersion) (hw : w.bits ≠ []) :
    (w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits)).bits ≠
        [] := by
  have hlen := Tile.Construction.Passes.Delay.Generation.output_length
    Tile.Construction.Passes.Out.OutgoingSource.Engine.lift1 w.bits
  have hpos : 0 < w.bits.length := List.length_pos_of_ne_nil hw
  intro hzero
  change Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits = [] at hzero
  rw [hzero] at hlen
  simp only [List.length_nil] at hlen
  omega

/-- The exact LIFT1 original piece joins the copy piece constructed by its
    actual SourcePiece.handoff, including the rotated +7 translated frame. -/
theorem lift1_to_copy0_piece
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits) = some key)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    let u := SourcePiece.lift1 w p key live
    let w' := w.write u.output
    let mu : Bool := decide (key = .T)
    let f' := f.shift (pos 0 17 7)
    Seam (placed f (u.moves f.turn))
         (placed f' ((SourcePiece.copy w' p.flip 0 mu).moves f'.turn)) := by
  dsimp only
  let w' := w.write
    (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits)
  let mu : Bool := decide (key = .T)
  let f' := f.shift (pos 0 17 7)
  have hw' : w'.bits ≠ [] := lift_output_ne_nil w hw
  have hhead := copy_placed_head w' p.flip 0 mu f' hw'
  have hkey : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p
          Tile.Construction.Passes.Lift.Lft1Control.initial 0 w.bits).2 =
      some key := by
    rw [Tile.Construction.Arm.Parents.lift_stationRun_state]
    exact live
  intro x y hx hy
  simp only [SourcePiece.output] at hy
  rw [hhead] at hy
  cases hy
  cases he : (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).getLast? with
  | none =>
      simp only [SourcePiece.moves,placed,List.map_map,List.getLast?_map,
        he,Option.map_none] at hx
      cases hx
  | some a =>
      rw [lift1_placed_last w p key live f a he] at hx
      cases hx
      exact lift_shift_link f a (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 0 mu)
        (Tile.Construction.Passes.Lift.PaintLiftPass.lift1_lift2_bond
          p key w.bits hw hkey a he)

/-- COPY0's output copies its word: this is the source handoff's actual
    complete next word, with no reselected key and no header premise. -/
theorem copy0_to_copy1_piece
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let u := SourcePiece.copy w p 0 mu
    let w' := w.write u.output
    let f' := f.shift (pos 0 17 7)
    Seam (placed f (u.moves f.turn))
         (placed f' ((SourcePiece.copy w' p.flip 1 mu).moves f'.turn)) := by
  dsimp only
  let w' := w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output (.copy 0) w.bits)
  let f' := f.shift (pos 0 17 7)
  have houtput :
      Tile.Construction.Passes.Out.OutgoingSource.Engine.output (.copy 0) w.bits = w.bits :=
    Tile.Construction.Passes.Out.OutgoingEnvelope.copy_output 0 w.bits
  have hw' : w'.bits ≠ [] := by
    simpa [w',WordVersion.write,houtput] using hw
  have hhead := copy_placed_head w' p.flip 1 mu f' hw'
  intro x y hx hy
  simp only [SourcePiece.output] at hy
  rw [hhead] at hy
  cases hy
  cases he : (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 0 mu w.bits).getLast? with
  | none =>
      simp only [SourcePiece.moves,placed,List.map_map,List.getLast?_map,
        he,Option.map_none] at hx
      cases hx
  | some a =>
      have hx' :
          (placed f ((SourcePiece.copy w p 0 mu).moves f.turn)).getLast? =
            some (f.place a.1,plainTile f.turn a.2) := by
        simp only [SourcePiece.moves,placed,List.map_map,
          List.getLast?_map,he,Option.map_some]
        rfl
      rw [hx'] at hx
      cases hx
      exact lift_shift_link f a (Tile.Construction.Passes.Lift.PaintLiftPass.copyLU p.flip 1 mu)
        (Tile.Construction.Passes.Lift.PaintLiftCopy.lift2_lift3_bond p mu w.bits hw a he)

/-! Final consumers on the exact list of original passPieces. -/

/-- Actual COPY0 passPieces → its actual passNext's COPY1 passPieces.
    Both lists are singleton pieces, so the transfer needs no invented
    recipient tile or auxiliary source schedule. -/
theorem copy0_copy1_passPieces
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w,.copy p 0 mu⟩
    let w' := w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output (.copy 0) w.bits)
    let ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w',.copy p.flip 1 mu⟩
    let f' := f.shift (pos 0 17 7)
    Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing ctx' f') ∧
    Seam
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        (fun P => placed f (P.moves f.turn)))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
        (fun P => placed f' (P.moves f'.turn))) := by
  dsimp only
  constructor
  · rfl
  · simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton,SourcePiece.output]
      using
      copy0_to_copy1_piece w p mu f hw

/-- The original dependent source constructor preserves its precise key,
word write and translated frame in both native key branches. -/
private theorem lift1_handoff (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
          (f : NativeFrame) :
    (SourcePiece.lift1 w p key live).handoff f=some
      (Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing
        ⟨w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits),
          .copy p.flip 0 (decide (key=.T))⟩ (f.shift (pos 0 17 7))) := by
  cases key <;> rfl

/-- Actual productive LIFT1 passPieces → passNext's first COPY0.
    The existential is the existing productive source branch certificate
    (under At it comes from W3, not from a newly asserted seam/port). -/
theorem lift1_copy0_passPieces
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (f : NativeFrame) (hw : w.bits ≠ [])
    (hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits) = some key) :
    let key := Classical.choose hex
    let mu : Bool := decide (key = .T)
    let w' := w.write (Tile.Construction.Passes.Out.OutgoingSource.Engine.output .lift1 w.bits)
    let ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w,.lift1 p⟩
    let ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext := ⟨w',.copy p.flip 0 mu⟩
    let f' := f.shift (pos 0 17 7)
    Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing ctx' f') ∧
    Seam
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        (fun P => placed f (P.moves f.turn)))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
        (fun P => placed f' (P.moves f'.turn))) := by
  classical
  dsimp only
  let key := Classical.choose hex
  have hkey := Classical.choose_spec hex
  let mu : Bool := decide (key = .T)
  have hs := lift1_to_copy0_piece w p key hkey f hw
  have hpass :
      Tile.Construction.Arm.Passes.liftPieces w p = [SourcePiece.lift1 w p key hkey] := by
    unfold Tile.Construction.Arm.Passes.liftPieces
    rw [dif_pos hex]
  constructor
  · unfold Tile.Construction.Arm.Passes.passNext
    rw [Tile.Construction.Arm.Passes.passPieces, hpass]
    simp only [List.getLast?_singleton,Option.bind_some,lift1_handoff] <;> rfl
  · rw [Tile.Construction.Arm.Passes.passPieces, hpass]
    simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton,SourcePiece.output]
      using hs

/-- The original scheduled LIFT branch already has a final route key.
The existing actual pass-last producer rules out its empty-key branch. -/
theorem lift1_key_of_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.lift1 p⟩ f) :
    ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key := by
  classical
  have hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx=.out →
      Tile.Construction.Arm.Passes.OutLive ⟨w,.lift1 p⟩ := by
    intro hseg side odd hk
    cases hk
  obtain ⟨P,hP,-⟩ := Tile.Construction.Arm.Passes.pass_last hcb hA hout
  by_contra he
  have hp : Tile.Construction.Arm.Passes.liftPieces w p=[] := by
    simp only [Tile.Construction.Arm.Passes.liftPieces,dif_neg he]
  simp only [Tile.Construction.Arm.Passes.passPieces,hp,List.getLast?_nil] at hP
  cases hP

/-- LIFT's actual scheduled handoff meets the complete COPY0 pass.
The original At producer supplies word nonemptiness and the existing live key. -/
theorem lift1_copy0_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.lift1 p⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.lift1 p⟩ f=some (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨w,.lift1 p⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  have he := lift1_key_of_at w p f hcb hA
  have hc := lift1_copy0_passPieces w p f (Tile.Construction.Arm.Parents.at_bits_nonempty hA) he
  have hn := hc.1.symm.trans hnext
  simp only
      [Option.some.injEq,Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
      at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact hc.2

/-- COPY0's actual scheduled handoff meets the complete COPY1 pass,
with the original copied output word and source frame shift. -/
theorem copy0_copy1_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (mu : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.copy p 0 mu⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.copy p 0 mu⟩ f=some (.outgoing ctx' f')) :
    Seam ((Tile.Construction.Arm.Passes.passPieces ⟨w,.copy p 0 mu⟩).flatMap fun P =>
        placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          placed f' (P.moves f'.turn)) := by
  have hc := copy0_copy1_passPieces w p mu f (Tile.Construction.Arm.Parents.at_bits_nonempty hA)
  have hn := hc.1.symm.trans hnext
  simp only
      [Option.some.injEq,Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq]
      at hn
  obtain ⟨rfl,rfl⟩ := hn
  exact hc.2

#check @lift1_copy0_at
#print axioms lift1_copy0_at
#check @copy0_copy1_at
#print axioms copy0_copy1_at
#print axioms lift1_to_copy0_piece
#print axioms copy0_to_copy1_piece

end Tile.Construction.Passes.Lift.CopyHandoffSeams
end
