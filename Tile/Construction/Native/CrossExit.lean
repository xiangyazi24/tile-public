/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Footprint
public import Tile.Construction.Model.ServiceModel
public import Tile.Construction.Native.ClaimFactsS4
public import Tile.Construction.Passes.Fan.J
public import Tile.Construction.Native.WritersSound
public import Tile.Construction.Seed.InputsNative

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Native.CrossExit

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.RetentionHome (Lz hz Leg place vec)
open Tile.Construction.Chain.RetentionCommit
  (dirOf faceIdx face InCube InStrip recv place_eq_at at_recv
   blockIndex_at inCube_of_inStrip half_ge')
open Tile.Construction.Model.ServiceInstallLayout
  (slice slotSite exitSide destination receivingSide incoming
   embed_destination incoming_destination gateCell)
open Tile.Construction.Chain.Footprint
  (ChainLeg chain0 chain1 chain3 kindBox stdBox dlyBox params
   dlyLast_le T1 T31 T32 T33 yF)

/-! 1. Faces, quarter turns, and the exact condition on a supplied rotation. -/

/-! 2. Every crossing cell of every leg has the prescribed exit face. -/

/-- The affine calculation, with the exit face prescribed rather than
    guessed by an existential search. The only finite case split here
    is the four geometric side rotations. -/
macro "q22418_exit " n:term : tactic => `(tactic| (
  intro s i u hlo hhi hu hout
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq $n
  have hD := dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  rw [hH] at hout ⊢
  rw [hc]
  fin_cases s <;>
    simp [exitSide, slotSite, face, faceIdx, Leg.place, rot, rot1,
      InCube, InStrip, recv, dirOf, T1, T31, T32, T33, yF,
      Tile.Construction.Model.Scale.px] at hlo hhi hout ⊢ <;>
    omega))

example : exitSide (1 : Side) (0 : Fin 3) = (1 : Side) := rfl

end Tile.Construction.Native.CrossExit
