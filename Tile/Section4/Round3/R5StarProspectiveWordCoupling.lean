/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarForeignIntakeCoupling
import Tile.Section4.Round3.R5StarSourceSelection
import Tile.Section4.Round3.R5StarContextUnique
import Tile.Section4.Round3.R5StarWitnessTransport

/-! Actual TAKE evidence identifies the side and selected record of a
prospective root without registering that root as a DISPATCH. All histories
and witnesses remain those of the given lineage certificate. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarProspectiveWordCoupling
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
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
  have hq : q₁=q₂ := R5StarContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((R5StarCaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

/-- The selected record is decoded in the same final state, as a consequence
of the actual TAKE. No decoded-value premise is added to SourceSelection. -/
theorem prospective_chosen_decoded (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u) :
    ∃ hp : 1 ≤ sel.root.chosen.val+1 ∧ sel.root.chosen.val+1≤code.tiles.length,
      alpha.1 x=some (CarriedWordSelection.recTile code (sel.root.chosen.val+1) hp) := by
  have hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp,sel.dig,MacroSeedR5Word.seedCB code.tiles.length,
      MacroSeedR5Word.seedProbe code.tiles.length,
      R5StarSenderPrime.framed_seed sel.dig,R5StarSenderPrime.seedCB_widths code.tiles.length,sel.input⟩
  obtain ⟨ctx,hw,hs,hf,k,hk,t,hcol,hcand,hmem,w,hback⟩ :=
    R5StarSenderCommit.take_commit cert.ancestry sel.take_reg sel.is_take sel.even hEnc
  have hrecv : ctx.receiver=x := by
    calc
      ctx.receiver=ctx.selectWord.sender := rfl
      _=sel.role.word.sender := (congrArg WordVersion.sender hw).symm
      _=sel.context.receiver := by rw [sel.word_eq]; rfl
      _=x := sel.receiver_eq
  obtain ⟨-, -, hout⟩ := R5StarSelectOutput.rootContent_of_output code hcode
    sel.root sel.exit sel.even sel.dig sel.p sel.s sel.hp sel.input sel.root_word
  have hbit : sel.exit.output[sel.role.column.val]?=some true := by
    obtain ⟨tl,htl⟩ := sel.exit_prefix
    rw [←htl,List.getElem?_append_left (by simp [R5StarSelectTrace.writtenPrefix_length]),
      List.getElem?_append_right (by rw [R5StarSelectTrace.writtenPrefix_length]),
      R5StarSelectTrace.writtenPrefix_length,Nat.sub_self,
      R5StarSourceSelection.take_bp sel.role sel.is_take]
    rfl
  have htie : k%code.tiles.length=sel.root.chosen.val := by
    apply R5StarSenderPrime.chosen_of_site sel.dig sel.p sel.s sel.root.chosen.val k hk
    rw [←hout,←hcol]
    exact hbit
  obtain ⟨hb,ht⟩ := R5StarSenderCommit.cand_eq_recTile
    (code := code) rfl (2+ctx.side) hk hcand
  have hd := w.represented_eq
  rw [cert.decode_eq,hrecv,ht] at hd
  refine ⟨by omega,?_⟩
  simpa only [CarriedWordSelection.recTile,Paper.SideEncoder.tileAt,htie] using hd

/-- An actual registered dispatch and the actual TAKE defining a prospective
root use the same SELECT side at a common sender. -/
theorem registered_prospective_side (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source=.dispatch d)
    (howner : d.source.root.word.sender=sel.root.word.sender) : d.source.root.side=sel.root.side := by
  obtain ⟨qA,cA,hA,hrA,hsA⟩ :=
    R5StarForeignIntakeCoupling.registered_dispatch_claim_side cert.ancestry src d hreg
  obtain ⟨cd,cP,index,-,hcd,hw,hs,-,-⟩ :=
    R5StarSourceAncestry.select_station_ancestor cert.ancestry sel.take sel.role sel.choice sel.take_reg
  obtain ⟨qP,-,hP⟩ := R5StarSourceAncestry.claim_ancestor cert.ancestry cd cP (.cd index) hcd trivial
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
    (sel : R5StarSourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source=.dispatch d) (b₁ b₂ : Fin 3)
    (hedge : (d.source.root.word.sender,R5ServiceInstallLayout.exitSide
      (CBPElbow.cbpFrameIndex d.source.root.side) b₁)=
      (sel.root.word.sender,R5ServiceInstallLayout.exitSide
      (CBPElbow.cbpFrameIndex sel.root.side) b₂)) :
    R5StarOutgoingEnvelope.wFin d.source.root b₁=R5StarOutgoingEnvelope.wFin sel.root b₂ := by
  have howner : d.source.root.word.sender=sel.root.word.sender := congrArg Prod.fst hedge
  have hside := registered_prospective_side cert sel src d hreg howner
  obtain ⟨hp,hdP⟩ := prospective_chosen_decoded cert sel
  have hi := R5StarSenderPrime.inv_all (R5StarCleanRoot.chainFacts code hcode hseed) cert.ancestry src
  rw [hreg] at hi
  change R5StarSenderPrime.DispatchInv cert.raw src d.source.root at hi
  obtain ⟨-,hc,a,ha,he,b,hb,w,-⟩ := hi
  have hd := w.represented_eq
  rw [cert.decode_eq,hb,howner,sel.root_sender] at hd
  have ht := Option.some.inj (hd.symm.trans hdP)
  have hi := R5StarForeignIntakeCoupling.recTile_injective (hcode := hcode)
    a (sel.root.chosen.val+1) ha hp ht
  have hchosen : d.source.root.chosen.val=sel.root.chosen.val := by omega
  have hface := congrArg Prod.snd hedge
  rw [hside] at hface
  have hbay := R5StarDeliveryGeometry.exitSide_injective _ hface
  subst b₂
  exact R5StarForeignIntakeCoupling.wFin_eq_of_canonical _ _ _ hc sel.canonical hside hchosen

#print axioms prospective_chosen_decoded
#print axioms registered_prospective_edge_wFin
end
end Tile.Section4.Round3.R5StarProspectiveWordCoupling
