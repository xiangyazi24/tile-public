/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.PreSeedForeignApart
import Tile.Construction.Intake.DeliveryScriptLocal
import Tile.Construction.Intake.OwnReceiverPreApart
import Tile.Construction.Intake.OwnOutgoingPreApart
import Tile.Construction.Select.StationOnPre
import Tile.Construction.Select.ReturnSamePath
import Tile.Construction.Dispatch.OffTrunkArm
import Tile.Construction.Passes.Out.OutgoingSamePath
import Tile.Construction.Intake.ProductiveOut

/-! Ambient compatibility of the exact original delivery prefix. All owner
cases are supplied by their source-bound producers; only intrinsic prefix
site consistency is an input from the separate arm-consistency lane. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.PreCompatible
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

/-- Every old owner-x atom at a prefix site is a full original prefix move.
The actual target bond supplies the chosen bay's OUT exit internally. -/
theorem own_on_pre {G : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2)
    (hy : alpha.1 y = none) (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hbond : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e)
    (fork : EntryRef) (a : Tile.Construction.Intake.DeliveryLinks.Move)
    (ha : a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
        (o : cert.history.NonseedOccurrence)
    (hown : (cert.ancestry.registration o).source.owner = sel.root.word.sender)
    (hpos : (cert.history.placement o).position = a.1) :
    ((cert.history.placement o).position, (cert.history.placement o).tile) ∈
      Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  have hx : (cert.ancestry.registration o).source.owner = Position.translate e.step y :=
    hown.trans sel.root_sender
  have hn := (cert.ancestry.registration o).node_eq
  cases hreg : (cert.ancestry.registration o).source with
  | receiver c r =>
      exact False.elim (Tile.Construction.Intake.OwnReceiverPreApart.receiver_pre_apart cert sel bay
          fork
        a ha o c r hreg hown hpos)
  | selectStation r choice =>
      exact Tile.Construction.Select.StationOnPre.selectStation_mem_pre cert sel bay fork hreg hx a
          ha hpos
  | selectReturn r choice =>
      have hs : r.word.sender = Position.translate e.step y := by rw [hreg] at hx; exact hx
      rw [hreg] at hn
      change (r.position,r.tile) = _ at hn
      rw [← hn]
      exact Tile.Construction.Select.ReturnSamePath.return_mem_pre cert sel bay fork hreg hs
  | dispatch d =>
      have hs : d.owner = Position.translate e.step y := by rw [hreg] at hx; exact hx
      rw [hreg] at hn
      change (d.position,d.tile) = _ at hn
      rw [← hn]
      exact Tile.Construction.Dispatch.OffTrunkArm.dispatch_site_mem cert sel bay fork hreg hs a ha
        ((congrArg Prod.fst hn).trans hpos).symm
  | outgoing z =>
      obtain ⟨src,d,b,hsrc,-,-,hO⟩ :=
        Tile.Construction.Labels.ForeignIntakeCoupling.registered_outgoing_dispatch cert.ancestry o
            z hreg
      by_cases hb : b = bay
      · subst b
        have hex := Tile.Construction.Intake.ProductiveOut.outExit_of_bond y e sel bay hface fork t
            ht hbond
        have hm := Tile.Construction.Passes.Out.OutgoingSamePath.registered_outgoing_mem_pre cert
            sel o z hreg hx
          src d hsrc bay hO fork hex
        rwa [(cert.ancestry.registration o).node_eq] at hm
      · exact False.elim (Tile.Construction.Intake.OwnOutgoingPreApart.outgoing_pre_apart cert sel
          bay fork
          a ha o z hreg hown src d b hsrc hO hb hpos)

/-- Exact bond-carrying PreCompatible, with the scoped intrinsic consistency
input as its sole remaining premise. No ownership or writer fact is assumed. -/
theorem preCompatible_of
    (hsite : ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
          (Position.translate e.step y) u)
      (bay : Fin 3), Tile.Construction.Model.ServiceInstallLayout.destination
          (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y →
      ∀ fork : EntryRef, Tile.Construction.Progress.ColoredOneStep.SiteConsistent
          (Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)) :
    Tile.Construction.Intake.DeliveryScriptLocal.PreCompatible code hcode hseed := by
  intro G alpha cert y hy e u sel bay hface t ht hbond fork a ha
  cases hG : G.1 a.1 with
  | none => exact Or.inl rfl
  | some occupied =>
    obtain ⟨o,hpos,htile,howner⟩ :=
      Tile.Construction.Tower.PreSeedForeignApart.occupant_own cert y hy e sel bay hface fork a ha
          hG
    have hmem := own_on_pre cert y hy e sel bay hface t ht hbond fork a ha o howner hpos
    have heq := hsite cert y hy e sel bay hface fork _ hmem a ha hpos
    right
    rw [← htile]
    exact congrArg some heq

#check @own_on_pre
#print axioms own_on_pre
#check @preCompatible_of
#print axioms preCompatible_of
end
end Tile.Construction.Intake.PreCompatible
