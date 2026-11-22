/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Travel.HandoffSeams

/-! COPY1 hands its real output word to the actual TRAVEL initial reader.
The reference LU is used only to extract the original positive last bond;
the receiving tile is the complete first tile of the real next pass. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Travel.CopyTravelSeam

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos zp zm)
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Intake.DeliveryLinks (Move SLink)
open Tile.Construction.Passes.Lift.PaintChain (Bonds BondChain)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

private abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-- The second copy pass already spells the real TRAVEL initial LO3. -/
theorem copy1_launch (p : Parity) (mode b : Bool) :
    Tile.Construction.Travel.TrvReader.readerTile p.flip
      (Tile.Construction.Travel.TrvControl.initial (if mode then .T else .D)) b .lu zm =
      some (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p (1 : Fin 2) mode) := by
  rfl

/-- The complete original COPY1 last tile bonds to the genuine next LU;
only the reference's nonblank receiving face is transferred. -/
theorem copy1_travel_bond (p : Parity) (mode : Bool)
    (bits : List Bool) (hw : bits ≠ []) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 1 mode bits).getLast? = some a)
    (b : Bool) :
    Bonds a (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
      Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial (if mode then .T else .D)) b .lu) := by
  let ex : Tile.Construction.Passes.Lift.PaintChain.SMove :=
    (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8),
      Tile.Construction.Passes.Lift.Lift1J.relabel
        (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
            (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 1 mode))
        Tile.Construction.Passes.Lift.Lift1RouteJ.luTileR)
  have hlast := BondChain.last_bonds ex
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 1 mode bits) a
    (Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_chain p 1 mode bits hw) ha
  refine Tile.Construction.Passes.Lift.PaintChain.Bonds.replace_right hlast rfl ?_
  intro e l hl
  change Tile.Construction.Passes.Lift.Lift1J.relabel
    (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p 1 mode))
    Tile.Construction.Passes.Lift.Lift1RouteJ.luTileR e = some l at hl
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_lu_spelled] at hl
  simp only at hl
  by_cases he : e = zm
  · rw [if_pos he] at hl
    subst e
    rw [Option.some.injEq] at hl
    subst l
    exact copy1_launch p mode b
  · rw [if_neg he] at hl
    cases hl

private theorem next_position (f : NativeFrame) :
    (f.shift (pos 0 17 7)).place (pos (-1) 1 1) =
      f.place (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,8)) := by
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
  congr 1
  funext d
  fin_cases d <;> rfl

/-- The literal second COPY piece joins its actual TRAVEL successor,
retaining the output word, parity flip, D/T mode and original frame. -/
theorem copy1_travel_piece (w : WordVersion) (p : Parity)
    (mode : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let P := SourcePiece.copy w p 1 mode
    let w' := w.write P.output
    let f' := f.shift (pos 0 17 7)
    let ctx' : RunContext := ⟨w',.travel p.flip (if mode then .T else .D)⟩
    P.handoff f = some (HandoffTarget.outgoing ctx' f') ∧
    Tile.Construction.Passes.Fup.Links.Seam (placed f (P.moves f.turn))
      ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let P := SourcePiece.copy w p 1 mode
  let w' := w.write P.output
  let f' := f.shift (pos 0 17 7)
  have hlen : w'.bits.length = w.bits.length := by
    change (Engine.output (.copy 1) w.bits).length = w.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL : 0 < w'.bits.length := by
    have hpos := List.length_pos_of_ne_nil hw
    omega
  have hhead := Tile.Construction.Travel.HandoffSeams.first_trv w' p
    (if mode then .T else .D) f' hL
  refine ⟨?_,?_⟩
  · rfl
  · intro x y hx hy
    rw [hhead] at hy
    cases hy
    cases he : (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p 1 mode w.bits).getLast? with
    | none =>
        simp only [P,SourcePiece.moves,placed,List.map_map,
          List.getLast?_map,he,Option.map_none] at hx
        cases hx
    | some a =>
        have hlast : (placed f (P.moves f.turn)).getLast? =
            some (f.place a.1,plainTile f.turn a.2) := by
          simp only [P,SourcePiece.moves,placed,List.map_map,
            List.getLast?_map,he,Option.map_some]
          rfl
        rw [hlast] at hx
        cases hx
        have hn := Tile.Construction.Arm.Parents.native_bond_link f
          (copy1_travel_bond p mode w.bits hw a he (w'.bits[0]'hL))
        rw [← next_position f] at hn
        exact hn

/-- Both original full pass lists, and the actual passNext of COPY1. -/
theorem copy1_travel_passPieces (w : WordVersion) (p : Parity)
    (mode : Bool) (f : NativeFrame) (hw : w.bits ≠ []) :
    let P := SourcePiece.copy w p 1 mode
    let w' := w.write P.output
    let f' := f.shift (pos 0 17 7)
    let ctx' : RunContext := ⟨w',.travel p.flip (if mode then .T else .D)⟩
    Tile.Construction.Arm.Passes.passNext ⟨w,.copy p 1 mode⟩ f =
        some (HandoffTarget.outgoing ctx' f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨w,.copy p 1 mode⟩).flatMap
          fun Q => placed f (Q.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
          fun Q => placed f' (Q.moves f'.turn)) := by
  obtain ⟨hnext,hseam⟩ := copy1_travel_piece w p mode f hw
  constructor
  · simpa only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
      List.getLast?_singleton,Option.bind_some] using hnext
  · simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton] using hseam

/-- The original At supplies COPY1's word nonemptiness; the public
scheduled consumer requires no header, liveness or seam premise. -/
theorem copy1_travel_at {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (p : Parity) (mode : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.copy p 1 mode⟩
        f) :
    let P := SourcePiece.copy w p 1 mode
    let w' := w.write P.output
    let f' := f.shift (pos 0 17 7)
    let ctx' : RunContext := ⟨w',.travel p.flip (if mode then .T else .D)⟩
    Tile.Construction.Arm.Passes.passNext ⟨w,.copy p 1 mode⟩ f =
        some (HandoffTarget.outgoing ctx' f') ∧
      Tile.Construction.Passes.Fup.Links.Seam
        ((Tile.Construction.Arm.Passes.passPieces ⟨w,.copy p 1 mode⟩).flatMap
          fun Q => placed f (Q.moves f.turn))
        ((Tile.Construction.Arm.Passes.passPieces ctx').flatMap
          fun Q => placed f' (Q.moves f'.turn)) := by
  exact copy1_travel_passPieces w p mode f (Tile.Construction.Arm.Parents.at_bits_nonempty hA)

end Tile.Construction.Travel.CopyTravelSeam

#print axioms Tile.Construction.Travel.CopyTravelSeam.copy1_travel_at
#check @Tile.Construction.Travel.CopyTravelSeam.copy1_travel_at
