/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ProspectiveReceiver
import Tile.Construction.Labels.ForeignIntakePrefix
import Tile.Construction.Seed.Interior

/-! # A facing delivery bay for an undecoded neighbour

The missing fourth exit is the actual receiver's incoming side. Its input sender
is decoded by the native seed or the actual outgoing handoff's decoded owner.
Thus an undecoded neighbour lies at one of the three installed delivery bays.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.FacingBay
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Model.ServiceInstallLayout (destination incoming exitSide)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Existing native seed decoding applies to the certificate's finite or omega history. -/
theorem seed_origin_decoded (cert : LineageCertificate code hcode hseed G alpha) :
    alpha.1 (nativeSeedInput code hseed).origin =
      some (code.tileOfId (nativeSeedInput code hseed).tileId) := by
  rw [← cert.decode_eq]
  exact Tile.Construction.Seed.Interior.origin_decoded G cert.history.producible

/-- The literal outgoing-to-Q6 handoff preserves the macro sender, not just bits. -/
theorem handoff_sender (c : ReceiverContext code) (x : Occurrence)
    (target : x.source.handoff x.frame = some (.q6 c.original true c.firstFrame)) :
    c.original.sender = x.owner := by
  obtain ⟨w,pass,p,hs,hbits⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
  have hx : x.owner = w.sender := by
    change x.source.context.word.sender = w.sender
    rw [hs]
    rfl
  apply Eq.trans _ hx.symm
  rw [hs] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp at target
  · simp only [Option.some.injEq, HandoffTarget.q6.injEq] at target
    rw [← target.1]
    rfl

/-- An actual registered receiver's input sender is decoded in the same certificate. -/
theorem receiver_input_sender_decoded
    (cert : LineageCertificate code hcode hseed G alpha)
    (child : cert.history.NonseedOccurrence) (c : ReceiverContext code)
    (role : ReceiverRole hcode hseed c)
    (hreg : (cert.ancestry.registration child).source = .receiver c role) :
    ∃ t, alpha.1 c.original.sender = some t := by
  rcases Tile.Construction.Labels.ForeignIntakePrefix.receiver_seed_or_handoff cert.ancestry child c
      role hreg with
      ⟨anchor,hword,hrecv,hside⟩ | ⟨parent,x,hx,target⟩
  · rw [hword]
    exact ⟨_, seed_origin_decoded cert⟩
  · obtain ⟨t,ht⟩ := cert.owner_decoded parent
    rw [hx] at ht
    refine ⟨t, ?_⟩
    rw [handoff_sender c x target]
    exact ht

theorem excluded_eq_input_side (c : ReceiverContext code) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex c.selectSide + 2 = c.side := by
  have h : ∀ s : Fin 4, Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
      (Tile.Construction.Seed.MacroSeedLane.sideIdx (2+s)) + 2 = s := by
    decide
  exact h c.side

/-- The facing bay exists from actual source ancestry and the undecoded neighbour.
There is no additional excluded-side or incoming-sender premise. -/
theorem facing_bay (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) (u : TileType 2 (GluePort code.Label))
    (hy : alpha.1 y = none)
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u) :
    ∃ bay : Fin 3, destination (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y := by
  obtain ⟨side,hside⟩ := Tile.Construction.Intake.DeliveryGeometry.side_of_dir e
  have hd : destination (Position.translate e.step y,side) = y :=
    (Tile.Construction.Intake.DeliveryGeometry.dest_iff y e side).2 hside
  let w : Fin 4 := Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex sel.root.side
  have hnot : side ≠ w + 2 := by
    intro hback
    obtain ⟨src,c,i,hanc,hreg,hword,hselSide,heven,hframe⟩ :=
      Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
        sel.take sel.role sel.choice sel.take_reg
    have hx : c.receiver = Position.translate e.step y := by
      calc
        c.receiver = c.selectWord.sender := rfl
        _ = sel.role.word.sender := congrArg WordVersion.sender hword.symm
        _ = sel.context.receiver := by rw [sel.word_eq]; rfl
        _ = Position.translate e.step y := sel.receiver_eq
    have hbs : w + 2 = c.side := by
      dsimp only [w]
      rw [sel.root_side,hselSide]
      exact excluded_eq_input_side c
    have hyinput : y = c.original.sender := by
      have hdest : destination (c.receiver,c.side) = y := by
        rw [hx, ← hbs, ← hback]
        exact hd
      calc
        y = destination (c.receiver,c.side) := hdest.symm
        _ = (incoming c.receiver c.side).1 := rfl
        _ = c.original.sender := c.sender_eq.symm
    obtain ⟨t,ht⟩ := receiver_input_sender_decoded cert src c (.cd i) hreg
    rw [← hyinput,hy] at ht
    cases ht
  obtain ⟨bay,hbay⟩ := Tile.Construction.Intake.DeliveryGeometry.exitSide_cover w side hnot
  refine ⟨bay, ?_⟩
  change destination (sel.root.word.sender,exitSide w bay) = y
  rw [hbay,sel.root_sender]
  exact hd

#print axioms seed_origin_decoded
#print axioms handoff_sender
#print axioms receiver_input_sender_decoded
#print axioms facing_bay
end
end Tile.Construction.Intake.FacingBay
