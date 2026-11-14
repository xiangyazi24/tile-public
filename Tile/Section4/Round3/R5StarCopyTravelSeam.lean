/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTravelHandoffSeams

/-! COPY1 hands its real output word to the actual TRAVEL initial reader.
The reference LU is used only to extract the original positive last bond;
the receiving tile is the complete first tile of the real next pass. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Section4.Round3.R5StarCopyTravelSeam

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos zp zm)
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarOutgoingSource
open R5StarOutgoingSource.Dispatch (Root)
open R5StarDeliveryMoves (placed)
open R5StarDeliveryLinks (Move SLink)
open G10PaintChain (Bonds BondChain)

attribute [local irreducible] G10PaintChain.BondChain

private abbrev Parity := DelayStructuralControl.Parity

/-- The second copy pass already spells the real TRAVEL initial LO3. -/
theorem copy1_launch (p : Parity) (mode b : Bool) :
    TravelTrvR5Reader.readerTile p.flip
      (TravelTrvR5Control.initial (if mode then .T else .D)) b .lu zm =
      some (LiftCopyR5Family.nextLaunch p (1 : Fin 2) mode) := by
  rfl

/-- The complete original COPY1 last tile bonds to the genuine next LU;
only the reference's nonblank receiving face is transferred. -/
theorem copy1_travel_bond (p : Parity) (mode : Bool)
    (bits : List Bool) (hw : bits ≠ []) (a : G10PaintChain.SMove)
    (ha : (LiftCopyR5Family.shearedPass p 1 mode bits).getLast? = some a)
    (b : Bool) :
    Bonds a (R5OutBtermLiftJ.P (-1,18,8),
      TravelTrvR5Reader.readerTile p.flip
        (TravelTrvR5Control.initial (if mode then .T else .D)) b .lu) := by
  let ex : G10PaintChain.SMove :=
    (R5OutBtermLiftJ.P (-1,18,8),
      R5Lift1J.relabel
        (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p 1 mode))
        R5Lift1RouteJ.luTileR)
  have hlast := BondChain.last_bonds ex
    (LiftCopyR5Family.shearedPass p 1 mode bits) a
    (G10PaintLiftCopy.copy_pass_chain p 1 mode bits hw) ha
  refine G10PaintChain.Bonds.replace_right hlast rfl ?_
  intro e l hl
  change R5Lift1J.relabel
    (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p 1 mode))
    R5Lift1RouteJ.luTileR e = some l at hl
  rw [G10PaintLiftCopy.copy_lu_spelled] at hl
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
      f.place (R5OutBtermLiftJ.P (-1,18,8)) := by
  rw [R5StarPredSeams.frame_shift_place]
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
    R5StarFupLinks.Seam (placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces ctx').flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let P := SourcePiece.copy w p 1 mode
  let w' := w.write P.output
  let f' := f.shift (pos 0 17 7)
  have hlen : w'.bits.length = w.bits.length := by
    change (Engine.output (.copy 1) w.bits).length = w.bits.length
    exact R5StarDelayGeneration.output_length _ _
  have hL : 0 < w'.bits.length := by
    have hpos := List.length_pos_of_ne_nil hw
    omega
  have hhead := R5StarTravelHandoffSeams.first_trv w' p
    (if mode then .T else .D) f' hL
  refine ⟨?_,?_⟩
  · rfl
  · intro x y hx hy
    rw [hhead] at hy
    cases hy
    cases he : (LiftCopyR5Family.shearedPass p 1 mode w.bits).getLast? with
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
        have hn := R5StarArmParents.native_bond_link f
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
    R5StarArmPasses.passNext ⟨w,.copy p 1 mode⟩ f =
        some (HandoffTarget.outgoing ctx' f') ∧
      R5StarFupLinks.Seam
        ((R5StarArmPasses.passPieces ⟨w,.copy p 1 mode⟩).flatMap
          fun Q => placed f (Q.moves f.turn))
        ((R5StarArmPasses.passPieces ctx').flatMap
          fun Q => placed f' (Q.moves f'.turn)) := by
  obtain ⟨hnext,hseam⟩ := copy1_travel_piece w p mode f hw
  constructor
  · simpa only [R5StarArmPasses.passNext,R5StarArmPasses.passPieces,
      List.getLast?_singleton,Option.bind_some] using hnext
  · simpa only [R5StarArmPasses.passPieces,List.flatMap_singleton] using hseam

/-- The original At supplies COPY1's word nonemptiness; the public
scheduled consumer requires no header, liveness or seam premise. -/
theorem copy1_travel_at {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (p : Parity) (mode : Bool) (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i ⟨w,.copy p 1 mode⟩ f) :
    let P := SourcePiece.copy w p 1 mode
    let w' := w.write P.output
    let f' := f.shift (pos 0 17 7)
    let ctx' : RunContext := ⟨w',.travel p.flip (if mode then .T else .D)⟩
    R5StarArmPasses.passNext ⟨w,.copy p 1 mode⟩ f =
        some (HandoffTarget.outgoing ctx' f') ∧
      R5StarFupLinks.Seam
        ((R5StarArmPasses.passPieces ⟨w,.copy p 1 mode⟩).flatMap
          fun Q => placed f (Q.moves f.turn))
        ((R5StarArmPasses.passPieces ctx').flatMap
          fun Q => placed f' (Q.moves f'.turn)) := by
  exact copy1_travel_passPieces w p mode f (R5StarArmParents.at_bits_nonempty hA)

end Tile.Section4.Round3.R5StarCopyTravelSeam

#print axioms Tile.Section4.Round3.R5StarCopyTravelSeam.copy1_travel_at
#check @Tile.Section4.Round3.R5StarCopyTravelSeam.copy1_travel_at
