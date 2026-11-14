/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
CP60 source-only transcription of the independently reviewed
paper for the original LFT/COPY TRAVEL reset receiving face.
Source pin: a1e8eca762cfbd359395742a4a706b008a606363.
Native-only prerequisite R5StarLftTravelReceiver.lean must have exact SHA256
a93d4a0ca9dccaf60b44868b6df7d2dd8fdf013627c5f18f6a45a0d5b2b98d9d
(supplied CHECK47822 receipt; no canonical publication path is asserted).
No stock/state enumeration, new premise, resource option, or consumer assembly.
-/
import Tile.Section4.Round3.R5StarLftTravelReceiver
import Tile.Section4.Round3.R5StarFReceivingCompat
import Tile.Section4.Round3.R5StarLftCopyGrammar
import Tile.Section4.Round3.R5StarTdmCrossOrient

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLftTravelResetReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym zp)
open Tile.Section4.U4
open Tile.Section4.Round3.R5StarTrvStationOrient (rot)
open Tile.Section4.Round3.R5StarTrvComponentOrient (FrameSafe frame_eq recvDir_fs)
open Tile.Section4.Round3.R5StarTrvLabelDir (RecvDir char7_eq rst_c7)
open Tile.Section4.Round3.R5StarFReceivingCompat
  (nat_avoidsLV lft_station_marker lft_route_hasL trv_routeReset_noL trv_key_hasV)
open Tile.Section4.Round3.R5StarLftCopyGrammar (RecvLft RecvLift recvLft_safe)
open Tile.Section4.Round3.R5StarLftTravelReceiver
  (shearMoves_faceGood orderedPass_labels shearLabel_char7)
open Tile.Section4.U4.LiftCopyR5Family
  (Pass Mode lftFamily copyFamily orderedPass shearedPass sourceBits)

abbrev Parity := DelayStructuralControl.Parity

private theorem noV_append {a b : String}
    (ha : 'V' ∉ a.toList) (hb : 'V' ∉ b.toList) :
    'V' ∉ (a ++ b).toList := by
  simpa only [String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem lift_renderFinalKey_noV (k : LiftLft1R5Control.FinalKey) :
    'V' ∉ (LiftLft1R5Control.renderFinalKey k).toList := by
  cases k <;> decide

private theorem lift_renderStateName_noV (n : LiftLft1R5Control.StateName) :
    'V' ∉ (LiftLft1R5Control.renderStateName n).toList := by
  cases n with
  | q n =>
    change 'V' ∉ ("LFT1.q" ++ toString n).toList
    exact noV_append (by decide) (nat_avoidsLV n).2
  | header => decide
  | final k =>
    change 'V' ∉ ("LFT1.END." ++ LiftLft1R5Control.renderFinalKey k).toList
    exact noV_append (by decide) (lift_renderFinalKey_noV k)

private theorem lift_sourceName_noV (s : LiftLft1R5Control.State) :
    'V' ∉ (LiftLft1R5Control.sourceStateName s).toList := by
  change 'V' ∉ (LiftLft1R5Control.renderStateName (LiftLft1R5Control.stateName s)).toList
  exact lift_renderStateName_noV (LiftLft1R5Control.stateName s)

private theorem lift_resetToken_noV (s : LiftLft1R5Control.State) :
    'V' ∉ (LiftLft1R5Spelling.resetTokenSpell s).toList := by
  cases h : LiftLft1R5Control.finalKey s with
  | none =>
    rw [LiftLft1R5Spelling.resetTokenSpell, h]
    exact noV_append (by decide) (lift_sourceName_noV s)
  | some k =>
    cases k <;> simp only [LiftLft1R5Spelling.resetTokenSpell, h] <;> decide

private theorem lift_resetStart_noV (p : Parity) (s : LiftLft1R5Control.State) :
    'V' ∉ (LiftLft1R5Spelling.resetStartSpell p s).toList := by
  change 'V' ∉ ("c43-r1-reset-start[" ++ LiftLft1R5Spelling.paritySpell p ++ "," ++
    LiftLft1R5Spelling.resetTokenSpell s ++ "]").toList
  exact noV_append (noV_append (noV_append (noV_append (by decide)
    (by cases p <;> decide)) (by decide)) (lift_resetToken_noV s)) (by decide)

private theorem trv_reset_hasV (p : Parity) (k : TravelTrvR5Key.Key) :
    'V' ∈ (TravelTrvR5Route.resetStart p k).toList := by
  dsimp only [TravelTrvR5Route.resetStart]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true, true_or]

private theorem lift1_reset_face_ne (p : Parity) (k : TravelTrvR5Key.Key)
    (t : PhysicalTile 3 String) (ht : t ∈ LiftLft1R5Shear.lift1Family.stock) :
    t ym ≠ some (TravelTrvR5Route.resetStart p k) := by
  intro ha
  obtain ⟨i, hOrt, -⟩ := R5StarLftCopyGrammar.lift1_source_oriented t ht
  have hrec : ∃ d, RecvLift (TravelTrvR5Route.resetStart p k) d := by
    by_cases hie : ym = i
    · exact ⟨i, hOrt.1 _ (by simpa only [hie] using ha)⟩
    · exact ⟨ym.opposite, hOrt.2 ym _ ha hie⟩
  obtain ⟨d, hrec⟩ := hrec
  rcases hrec with ⟨gamma, hStat, heq, -⟩ | ⟨q, c, l, hRt, heq, -⟩
  · obtain ⟨q0, s0, b0, en0, hen0, e0, he0⟩ := hStat
    have hcanon : R5SpellFaithful2.CanonB gamma = true :=
      R5StarLft1StationOrient.face_canon q0 s0 b0 en0 hen0 e0 gamma he0
    rcases lft_station_marker gamma hcanon with hL | ⟨-, q, s, hreset⟩
    · exact trv_routeReset_noL p k (heq ▸ hL)
    · apply lift_resetStart_noV q s
      rw [← hreset, heq]
      exact trv_reset_hasV p k
  · exact trv_routeReset_noL p k
      (heq ▸ lft_route_hasL q c l (R5StarLftCopyGrammar.RouteFace_shallow hRt))

private theorem copy_reset_face_ne (p : Parity) (k : TravelTrvR5Key.Key)
    (q : Parity) (j0 : Pass) (mu : Mode) (bits : List Bool)
    (m : Position 3 × PhysicalTile 3 String)
    (hm : m ∈ shearedPass q j0 mu bits) :
    m.2 ym ≠ some (TravelTrvR5Route.resetStart p k) := by
  intro hface
  have hgood := shearMoves_faceGood (orderedPass q j0 mu bits) m hm
  rcases hgood ym (TravelTrvR5Route.resetStart p k) hface with
      ⟨c, n, hshear⟩ | ⟨T0, ⟨x, hx, hTx⟩, hface0⟩
  · have hs : R5StarTrvLabelDir.Char7 's' (TravelTrvR5Route.resetStart p k) := by
      rw [hshear]
      exact shearLabel_char7 c n
    exact absurd (char7_eq (rst_c7 p k) hs) (by decide)
  · rw [← hTx] at hface0
    rcases orderedPass_labels q j0 mu bits x.1 x.2 hx ym
        (TravelTrvR5Route.resetStart p k) hface0 with htilde | ⟨hezp, -⟩
    · exact R5StarTdmCrossOrient.trv_route_reset_avoids p k htilde
    · exact absurd hezp (by decide)

/-- Exact original LFT/COPY reset receiving-face exclusion; both frames are arbitrary. -/
theorem lft_travel_reset_receiver_ne
    (p : Parity) (k : TravelTrvR5Key.Key)
    (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (f j : Fin 4) :
    FrozenFrames.tile j t (rot f ym) ≠
      some (FrozenFrames.label f (TravelTrvR5Route.resetStart p k)) := by
  intro face
  have hRecv : RecvDir (TravelTrvR5Route.resetStart p k) ym :=
    Or.inr (Or.inr ⟨p, k, rfl, rfl⟩)
  have hFS : FrameSafe (TravelTrvR5Route.resetStart p k) := recvDir_fs hRecv
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, hOrt, -⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨hframe, hlab⟩ := frame_eq
    (R5StarFOrientCore.oriented_fs (R := RecvLft) recvLft_safe hOrt _ a ha) hFS hlabel
  rw [hlab, hframe] at ha
  simp only [rot, Equiv.symm_apply_apply] at ha
  rw [show lftFamily = Family.union LiftLft1R5Shear.lift1Family copyFamily from rfl,
    Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact lift1_reset_face_ne p k t ht ha
  · obtain ⟨ix, hix⟩ := Family.mem_stock.mp ht
    obtain ⟨⟨q, j0, mu, n, u, v⟩, idx⟩ := ix
    have hi : idx.val < (shearedPass q j0 mu (sourceBits n u v)).length := idx.isLt
    have hm : ((shearedPass q j0 mu (sourceBits n u v))[idx.val]'hi) ∈
        shearedPass q j0 mu (sourceBits n u v) := List.getElem_mem hi
    have htile : (((shearedPass q j0 mu (sourceBits n u v))[idx.val]'hi).2) = t := by
      have hget := hix
      rw [show copyFamily.gen ⟨⟨q, j0, mu, n, u, v⟩, idx⟩ =
          ((shearedPass q j0 mu (sourceBits n u v)).getD idx.val
            (Tile.Checker.TreeStock.pos 0 0 0, fun _ => none)).2 from rfl] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
      exact hget
    exact copy_reset_face_ne p k q j0 mu (sourceBits n u v) _ hm
      ((congrArg (fun T : PhysicalTile 3 String => T ym) htile).trans ha)

#check @lift_renderFinalKey_noV
#print axioms lift_renderFinalKey_noV
#check @lift_renderStateName_noV
#print axioms lift_renderStateName_noV
#check @lift_sourceName_noV
#print axioms lift_sourceName_noV
#check @lift_resetToken_noV
#print axioms lift_resetToken_noV
#check @lift_resetStart_noV
#print axioms lift_resetStart_noV
#check @trv_reset_hasV
#print axioms trv_reset_hasV
#check @lift1_reset_face_ne
#print axioms lift1_reset_face_ne
#check @copy_reset_face_ne
#print axioms copy_reset_face_ne
#check @lft_travel_reset_receiver_ne
#print axioms lft_travel_reset_receiver_ne

end Tile.Section4.Round3.R5StarLftTravelResetReceiver
