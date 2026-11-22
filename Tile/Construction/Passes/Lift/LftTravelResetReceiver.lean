/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
CP60 source-only transcription of the independently reviewed
paper for the original LFT/COPY TRAVEL reset receiving face.
Source pin: a1e8eca762cfbd359395742a4a706b008a606363.
Native-only prerequisite Tile.Construction.Passes.Lift.LftTravelReceiver.lean must have exact SHA256
a93d4a0ca9dccaf60b44868b6df7d2dd8fdf013627c5f18f6a45a0d5b2b98d9d
(supplied CHECK47822 receipt; no canonical publication path is asserted).
No stock/state enumeration, new premise, resource option, or consumer assembly.
-/
import Tile.Construction.Passes.Lift.LftTravelReceiver
import Tile.Construction.Family.FReceivingCompat
import Tile.Construction.Passes.Lift.LftCopyGrammar
import Tile.Construction.Passes.Tdm.CrossOrient

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftTravelResetReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym zp)
open Tile.Construction.Travel.TrvStationOrient (rot)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe frame_eq recvDir_fs)
open Tile.Construction.Travel.TrvLabelDir (RecvDir char7_eq rst_c7)
open Tile.Construction.Family.FReceivingCompat
  (nat_avoidsLV lft_station_marker lft_route_hasL trv_routeReset_noL trv_key_hasV)
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft RecvLift recvLft_safe)
open Tile.Construction.Passes.Lift.LftTravelReceiver
  (shearMoves_faceGood orderedPass_labels shearLabel_char7)
open Tile.Construction.Passes.Lift.CopyFamily
  (Pass Mode lftFamily copyFamily orderedPass shearedPass sourceBits)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

private theorem noV_append {a b : String}
    (ha : 'V' ∉ a.toList) (hb : 'V' ∉ b.toList) :
    'V' ∉ (a ++ b).toList := by
  simpa only [String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem lift_renderFinalKey_noV (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    'V' ∉ (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k).toList := by
  cases k <;> decide

private theorem lift_renderStateName_noV (n : Tile.Construction.Passes.Lift.Lft1Control.StateName) :
    'V' ∉ (Tile.Construction.Passes.Lift.Lft1Control.renderStateName n).toList := by
  cases n with
  | q n =>
    change 'V' ∉ ("LFT1.q" ++ toString n).toList
    exact noV_append (by decide) (nat_avoidsLV n).2
  | header => decide
  | final k =>
    change 'V' ∉ ("LFT1.END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k).toList
    exact noV_append (by decide) (lift_renderFinalKey_noV k)

private theorem lift_sourceName_noV (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    'V' ∉ (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s).toList := by
  change 'V' ∉ (Tile.Construction.Passes.Lift.Lft1Control.renderStateName
      (Tile.Construction.Passes.Lift.Lft1Control.stateName s)).toList
  exact lift_renderStateName_noV (Tile.Construction.Passes.Lift.Lft1Control.stateName s)

private theorem lift_resetToken_noV (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    'V' ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s).toList := by
  cases h : Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    rw [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, h]
    exact noV_append (by decide) (lift_sourceName_noV s)
  | some k =>
    cases k <;> simp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell, h] <;> decide

private theorem lift_resetStart_noV (p : Parity) (s :
    Tile.Construction.Passes.Lift.Lft1Control.State) :
    'V' ∉ (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s).toList := by
  change 'V' ∉ ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p ++
      "," ++
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s ++ "]").toList
  exact noV_append (noV_append (noV_append (noV_append (by decide)
    (by cases p <;> decide)) (by decide)) (lift_resetToken_noV s)) (by decide)

private theorem trv_reset_hasV (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
  dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
  simp only [String.toList_append, List.mem_append, trv_key_hasV, or_true, true_or]

private theorem lift1_reset_face_ne (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (t : PhysicalTile 3 String)
        (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock) :
    t ym ≠ some (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  intro ha
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lift1_source_oriented t ht
  have hrec : ∃ d, RecvLift (Tile.Construction.Travel.TrvRoute.resetStart p k) d := by
    by_cases hie : ym = i
    · exact ⟨i, hOrt.1 _ (by simpa only [hie] using ha)⟩
    · exact ⟨ym.opposite, hOrt.2 ym _ ha hie⟩
  obtain ⟨d, hrec⟩ := hrec
  rcases hrec with ⟨gamma, hStat, heq, -⟩ | ⟨q, c, l, hRt, heq, -⟩
  · obtain ⟨q0, s0, b0, en0, hen0, e0, he0⟩ := hStat
    have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma = true :=
      Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon q0 s0 b0 en0 hen0 e0 gamma he0
    rcases lft_station_marker gamma hcanon with hL | ⟨-, q, s, hreset⟩
    · exact trv_routeReset_noL p k (heq ▸ hL)
    · apply lift_resetStart_noV q s
      rw [← hreset, heq]
      exact trv_reset_hasV p k
  · exact trv_routeReset_noL p k
      (heq ▸ lft_route_hasL q c l (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow
          hRt))

private theorem copy_reset_face_ne (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (q : Parity) (j0 : Pass) (mu : Mode) (bits : List Bool)
    (m : Position 3 × PhysicalTile 3 String)
    (hm : m ∈ shearedPass q j0 mu bits) :
    m.2 ym ≠ some (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
  intro hface
  have hgood := shearMoves_faceGood (orderedPass q j0 mu bits) m hm
  rcases hgood ym (Tile.Construction.Travel.TrvRoute.resetStart p k) hface with
      ⟨c, n, hshear⟩ | ⟨T0, ⟨x, hx, hTx⟩, hface0⟩
  · have hs : Tile.Construction.Travel.TrvLabelDir.Char7 's'
      (Tile.Construction.Travel.TrvRoute.resetStart p k) := by
      rw [hshear]
      exact shearLabel_char7 c n
    exact absurd (char7_eq (rst_c7 p k) hs) (by decide)
  · rw [← hTx] at hface0
    rcases orderedPass_labels q j0 mu bits x.1 x.2 hx ym
        (Tile.Construction.Travel.TrvRoute.resetStart p k) hface0 with htilde | ⟨hezp, -⟩
    · exact Tile.Construction.Passes.Tdm.CrossOrient.trv_route_reset_avoids p k htilde
    · exact absurd hezp (by decide)

/-- Exact original LFT/COPY reset receiving-face exclusion; both frames are arbitrary. -/
theorem lft_travel_reset_receiver_ne
    (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.resetStart p
          k)) := by
  intro face
  have hRecv : RecvDir (Tile.Construction.Travel.TrvRoute.resetStart p k) ym :=
    Or.inr (Or.inr ⟨p, k, rfl, rfl⟩)
  have hFS : FrameSafe (Tile.Construction.Travel.TrvRoute.resetStart p k) := recvDir_fs hRecv
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨hframe, hlab⟩ := frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs (R := RecvLft) recvLft_safe hOrt _ a ha) hFS
        hlabel
  rw [hlab, hframe] at ha
  simp only [rot, Equiv.symm_apply_apply] at ha
  rw [lftFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact lift1_reset_face_ne p k t ht ha
  · obtain ⟨ix, hix⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    obtain ⟨⟨q, j0, mu, n, u, v⟩, idx⟩ := ix
    have hi : idx.val < (shearedPass q j0 mu (sourceBits n u v)).length := idx.isLt
    have hm : ((shearedPass q j0 mu (sourceBits n u v))[idx.val]'hi) ∈
        shearedPass q j0 mu (sourceBits n u v) := List.getElem_mem hi
    have htile : (((shearedPass q j0 mu (sourceBits n u v))[idx.val]'hi).2) = t := by
      have hget := hix
      dsimp only [copyFamily] at hget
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

end Tile.Construction.Passes.Lift.LftTravelResetReceiver
