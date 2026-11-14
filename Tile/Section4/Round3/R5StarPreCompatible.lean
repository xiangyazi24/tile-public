/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarPreSeedForeignApart
import Tile.Section4.Round3.R5StarDeliveryScriptLocal
import Tile.Section4.Round3.R5StarOwnReceiverPreApart
import Tile.Section4.Round3.R5StarOwnOutgoingPreApart
import Tile.Section4.Round3.R5StarSelectStationOnPre
import Tile.Section4.Round3.R5StarSelectReturnSamePath
import Tile.Section4.Round3.R5StarDispatchOffTrunkArm
import Tile.Section4.Round3.R5StarOutgoingSamePath
import Tile.Section4.Round3.R5StarProductiveOut

/-! Ambient compatibility of the exact original delivery prefix. All owner
cases are supplied by their source-bound producers; only intrinsic prefix
site consistency is an input from the separate arm-consistency lane. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarPreCompatible
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every old owner-x atom at a prefix site is a full original prefix move.
The actual target bond supplies the chosen bay's OUT exit internally. -/
theorem own_on_pre {G : (simulator code hcode hseed).State}
    {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2)
    (hy : alpha.1 y = none) (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay) = y)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hbond : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e)
    (fork : EntryRef) (a : R5StarDeliveryLinks.Move)
    (ha : a ∈ R5StarDeliveryPrefixStock.pre sel bay fork) (o : cert.history.NonseedOccurrence)
    (hown : (cert.ancestry.registration o).source.owner = sel.root.word.sender)
    (hpos : (cert.history.placement o).position = a.1) :
    ((cert.history.placement o).position, (cert.history.placement o).tile) ∈
      R5StarDeliveryPrefixStock.pre sel bay fork := by
  have hx : (cert.ancestry.registration o).source.owner = Position.translate e.step y :=
    hown.trans sel.root_sender
  have hn := (cert.ancestry.registration o).node_eq
  cases hreg : (cert.ancestry.registration o).source with
  | receiver c r =>
      exact False.elim (R5StarOwnReceiverPreApart.receiver_pre_apart cert sel bay fork
        a ha o c r hreg hown hpos)
  | selectStation r choice =>
      exact R5StarSelectStationOnPre.selectStation_mem_pre cert sel bay fork hreg hx a ha hpos
  | selectReturn r choice =>
      have hs : r.word.sender = Position.translate e.step y := by rw [hreg] at hx; exact hx
      rw [hreg] at hn
      change (r.position,r.tile) = _ at hn
      rw [← hn]
      exact R5StarSelectReturnSamePath.return_mem_pre cert sel bay fork hreg hs
  | dispatch d =>
      have hs : d.owner = Position.translate e.step y := by rw [hreg] at hx; exact hx
      rw [hreg] at hn
      change (d.position,d.tile) = _ at hn
      rw [← hn]
      exact R5StarDispatchOffTrunkArm.dispatch_site_mem cert sel bay fork hreg hs a ha
        ((congrArg Prod.fst hn).trans hpos).symm
  | outgoing z =>
      obtain ⟨src,d,b,hsrc,-,-,hO⟩ :=
        R5StarForeignIntakeCoupling.registered_outgoing_dispatch cert.ancestry o z hreg
      by_cases hb : b = bay
      · subst b
        have hex := R5StarProductiveOut.outExit_of_bond y e sel bay hface fork t ht hbond
        have hm := R5StarOutgoingSamePath.registered_outgoing_mem_pre cert sel o z hreg hx
          src d hsrc bay hO fork hex
        rwa [(cert.ancestry.registration o).node_eq] at hm
      · exact False.elim (R5StarOwnOutgoingPreApart.outgoing_pre_apart cert sel bay fork
          a ha o z hreg hown src d b hsrc hO hb hpos)

/-- Exact bond-carrying PreCompatible, with the scoped intrinsic consistency
input as its sole remaining premise. No ownership or writer fact is assumed. -/
theorem preCompatible_of
    (hsite : ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
      (bay : Fin 3), R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay) = y →
      ∀ fork : EntryRef, R5StarColoredOneStep.SiteConsistent (R5StarDeliveryPrefixStock.pre sel bay fork)) :
    R5StarDeliveryScriptLocal.PreCompatible code hcode hseed := by
  intro G alpha cert y hy e u sel bay hface t ht hbond fork a ha
  cases hG : G.1 a.1 with
  | none => exact Or.inl rfl
  | some occupied =>
    obtain ⟨o,hpos,htile,howner⟩ :=
      R5StarPreSeedForeignApart.occupant_own cert y hy e sel bay hface fork a ha hG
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
end Tile.Section4.Round3.R5StarPreCompatible
