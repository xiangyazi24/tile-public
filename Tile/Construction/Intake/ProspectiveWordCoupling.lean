/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.ForeignIntakeCoupling
import Tile.Construction.Intake.SourceSelection
import Tile.Construction.Progress.ContextUnique
import Tile.Construction.Transport.WitnessTransport

/-! Actual TAKE evidence identifies the side and selected record of a
prospective root without registering that root as a DISPATCH. All histories
and witnesses remain those of the given lineage certificate. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.ProspectiveWordCoupling
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Actual claims at one receiver centre have the same complete context,
including in an omega history. -/
theorem claim_context_unique_any
    {history : SourceHistory code hcode hseed G} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {q₁ q₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source=.receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source=.receiver c₂ .claim)
    (hr : c₁.receiver=c₂.receiver) : c₁=c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁=q₂ := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((Tile.Construction.Progress.CaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

/-- The selected record is decoded in the same final state, as a consequence
of the actual TAKE. No decoded-value premise is added to SourceSelection. -/
theorem prospective_chosen_decoded (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∃ hp : 1 ≤ sel.root.chosen.val+1 ∧ sel.root.chosen.val+1≤code.tiles.length,
      alpha.1 x=some (Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val+1) hp) := by
  have hEnc : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp,sel.dig,Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
      Tile.Construction.Transport.SenderPrime.framed_seed sel.dig,
          Tile.Construction.Transport.SenderPrime.seedCB_widths code.tiles.length,sel.input⟩
  obtain ⟨ctx,hw,hs,hf,k,hk,t,hcol,hcand,hmem,w,hback⟩ :=
    Tile.Construction.Transport.SenderCommit.take_commit cert.ancestry sel.take_reg sel.is_take
        sel.even hEnc
  have hrecv : ctx.receiver=x := by
    calc
      ctx.receiver=ctx.selectWord.sender := rfl
      _=sel.role.word.sender := (congrArg WordVersion.sender hw).symm
      _=sel.context.receiver := by rw [sel.word_eq]; rfl
      _=x := sel.receiver_eq
  obtain ⟨-, -, hout⟩ := Tile.Construction.Select.Output.rootContent_of_output code hcode
    sel.root sel.exit sel.even sel.dig sel.p sel.s sel.hp sel.input sel.root_word
  have hbit : sel.exit.output[sel.role.column.val]?=some true := by
    obtain ⟨tl,htl⟩ := sel.exit_prefix
    rw [←htl,
        List.getElem?_append_left (by simp [Tile.Construction.Select.Trace.writtenPrefix_length]),
      List.getElem?_append_right (by rw [Tile.Construction.Select.Trace.writtenPrefix_length]),
      Tile.Construction.Select.Trace.writtenPrefix_length,Nat.sub_self,
      Tile.Construction.Intake.SourceSelection.take_bp sel.role sel.is_take]
    rfl
  have htie : k%code.tiles.length=sel.root.chosen.val := by
    apply Tile.Construction.Transport.SenderPrime.chosen_of_site sel.dig sel.p sel.s
        sel.root.chosen.val k hk
    rw [←hout,←hcol]
    exact hbit
  obtain ⟨hb,ht⟩ := Tile.Construction.Transport.SenderCommit.cand_eq_recTile
    (code := code) rfl (2+ctx.side) hk hcand
  have hd := w.represented_eq
  rw [cert.decode_eq,hrecv,ht] at hd
  refine ⟨by omega,?_⟩
  simpa only [Tile.Construction.Select.CarriedWordSelection.recTile,
      Tile.Construction.Encoding.SideEncoder.tileAt,htie] using hd

/-- An actual registered dispatch and the actual TAKE defining a prospective
root use the same SELECT side at a common sender. -/
theorem registered_prospective_side (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source=.dispatch d)
    (howner : d.source.root.word.sender=sel.root.word.sender) :
        d.source.root.side=sel.root.side := by
  obtain ⟨qA,cA,hA,hrA,hsA⟩ :=
    Tile.Construction.Labels.ForeignIntakeCoupling.registered_dispatch_claim_side cert.ancestry src
        d hreg
  obtain ⟨cd,cP,index,-,hcd,hw,hs,-,-⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry sel.take
        sel.role sel.choice sel.take_reg
  obtain ⟨qP,-,hP⟩ := Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry cd cP
      (.cd index) hcd trivial
  have hrP : cP.receiver=sel.root.word.sender := by
    calc
      cP.receiver=cP.selectWord.sender := rfl
      _=sel.role.word.sender := (congrArg WordVersion.sender hw).symm
      _=x := by rw [sel.word_eq]; exact sel.receiver_eq
      _=sel.root.word.sender := sel.root_sender.symm
  have hc := claim_context_unique_any cert.ancestry hA hP (hrA.trans (howner.trans hrP.symm))
  exact hsA.trans ((congrArg ReceiverContext.selectSide hc).trans (sel.root_side.trans hs).symm)

/-- Exact final words agree on a common edge. The prospective root is
identified by its actual TAKE, rather than an assumed future dispatch. -/
theorem registered_prospective_edge_wFin (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source=.dispatch d) (b₁ b₂ : Fin 3)
    (hedge : (d.source.root.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d.source.root.side) b₁)=
      (sel.root.word.sender,Tile.Construction.Model.ServiceInstallLayout.exitSide
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex sel.root.side) b₂)) :
    Tile.Construction.Passes.Out.OutgoingEnvelope.wFin d.source.root
        b₁=Tile.Construction.Passes.Out.OutgoingEnvelope.wFin sel.root b₂ := by
  have howner : d.source.root.word.sender=sel.root.word.sender := congrArg Prod.fst hedge
  have hside := registered_prospective_side cert sel src d hreg howner
  obtain ⟨hp,hdP⟩ := prospective_chosen_decoded cert sel
  have hi := Tile.Construction.Transport.SenderPrime.inv_all
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) cert.ancestry src
  rw [hreg] at hi
  change Tile.Construction.Transport.SenderPrime.DispatchInv cert.raw src d.source.root at hi
  obtain ⟨-,hc,a,ha,he,b,hb,w,-⟩ := hi
  have hd := w.represented_eq
  rw [cert.decode_eq,hb,howner,sel.root_sender] at hd
  have ht := Option.some.inj (hd.symm.trans hdP)
  have hi := Tile.Construction.Labels.ForeignIntakeCoupling.recTile_injective (hcode := hcode)
    a (sel.root.chosen.val+1) ha hp ht
  have hchosen : d.source.root.chosen.val=sel.root.chosen.val := by omega
  have hface := congrArg Prod.snd hedge
  rw [hside] at hface
  have hbay := Tile.Construction.Intake.DeliveryGeometry.exitSide_injective _ hface
  subst b₂
  exact Tile.Construction.Labels.ForeignIntakeCoupling.wFin_eq_of_canonical _ _ _ hc sel.canonical
      hside hchosen

#print axioms prospective_chosen_decoded
#print axioms registered_prospective_edge_wFin
end
end Tile.Construction.Intake.ProspectiveWordCoupling
