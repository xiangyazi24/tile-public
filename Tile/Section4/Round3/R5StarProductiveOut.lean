/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarProspectiveReceiver
import Tile.Section4.Round3.R5StarArmPasses

/-! A requested positive target bond makes its facing OUT bay productive.
No liveness claim is made for an arbitrary bay. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarProductiveOut
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0
open R5StarOutgoingSource (EntryRef OutExit)
open R5StarOutgoingEnvelope (cK framed_cK)
open FanStructuralWord (chainDigits chainId digVal_chainDigits)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : LineageCertificate code hcode hseed G alpha}

/-- The exact requested bond activates the selected record's facing OUT
segment. The returned exit belongs to the same root, bay and fork. -/
theorem outExit_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3) (hface : R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Nonempty (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity)) := by
  have hback : R5ServiceInstallLayout.sideStep (R5StarProspectiveReceiver.edge sel bay).2 = -e.step := by
    apply (R5StarDeliveryGeometry.dest_iff y e (R5StarProspectiveReceiver.edge sel bay).2).mp
    have he : R5StarProspectiveReceiver.edge sel bay=
        (Position.translate e.step y,(R5StarProspectiveReceiver.edge sel bay).2) :=
      Prod.ext sel.root_sender rfl
    rw [he] at hface
    exact hface
  obtain ⟨hp,hrec⟩ := sel.value
  have hbind : t∈Paper.SideEncoder.bindingSet code hcode
      (CarriedWordSelection.recTile code (sel.root.chosen.val+1) hp)
      (CarriedWordSelection.segDir (CarriedWord.outSide sel.root.side (chainId bay))) := by
    rw [←hrec,R5StarProspectiveReceiver.bay_exit_segment]
    exact R5StarDeliveryGeometry.bondSide hcode t u e
      (R5StarProspectiveReceiver.edge sel bay).2 hback ht hbond
  obtain ⟨j,hj,-,-⟩ := R5StarSelectPrefixStations.exists_site_of_mem_bindingSet hp
    (CarriedWord.outSide sel.root.side (chainId bay)) (CarriedWord.outSide sel.root.side (chainId bay)) hbind
  have hjb : Paper.SideEncoder.tileAt code j∈Paper.SideEncoder.bindingSet code hcode
      (CarriedWordSelection.recTile code (sel.root.chosen.val+1) hp)
      (CarriedWordSelection.segDir (CarriedWord.outSide sel.root.side (chainId bay))) := by rw [hj]; exact hbind
  have hmark := (CarriedWordSelection.takeable_iff_mem_bindingSet code hcode _ hp _ j).2 hjb
  have htab := R5StarChainFactsOfEnvelope.renderedEq_cK sel.canonical bay
  have hpositive : 1 ≤ sel.root.chosen.val+1 := Nat.succ_pos _
  have hbound : sel.root.chosen.val+1 ≤ (cK sel.root bay).n := (R5StarBayWord.chosen_range sel.root).2
  have htable := htab.2.2.2.2 (sel.root.chosen.val+1)
    (CarriedWord.outSide sel.root.side (chainId bay)) hpositive hbound
  change sel.root.content.tab (sel.root.chosen.val+1)
      (CarriedWord.outSide sel.root.side (chainId bay)) =
    CarriedWordSelection.codeTab code hcode (sel.root.chosen.val+1)
      (CarriedWord.outSide sel.root.side (chainId bay)) at htable
  have hseg : ((cK sel.root bay).tab (sel.root.chosen.val+1)
      (CarriedWord.outSide sel.root.side (CarriedWord.digVal (cK sel.root bay).dig))).any
      (fun x => decide (x≠Paper.SideEncoder.Mark.n))=true := by
    change (sel.root.content.tab (sel.root.chosen.val+1)
      (CarriedWord.outSide sel.root.side (CarriedWord.digVal (chainDigits bay)))).any _=true
    rw [digVal_chainDigits,htable]
    change (CarriedWordSelection.codeTab code hcode (sel.root.chosen.val+1)
      (CarriedWord.outSide sel.root.side (chainId bay))).any _=true
    apply List.any_eq_true.mpr
    exact ⟨_,List.getElem_mem _,by simpa only [decide_eq_true_eq] using hmark⟩
  exact R5StarOutWord.outExit_live (sel.root.bayWord bay fork) (cK sel.root bay)
    (CarriedWord.stage sel.root.live sel.root.chosen.val sel.root.content.n (sel.root.content.n+1))
    (sel.root.chosen.val+1) (R5StarBayWord.bayWord_bits sel.root bay fork) (framed_cK sel.root bay)
    (R5StarBayWord.stage_fan_sstar _ _ _ sel.root.chosen.isLt)
    (R5StarBayWord.stage_fan_bdag _ _ _ sel.root.chosen.isLt)
    hpositive hbound hseg

#print axioms outExit_of_bond
end
end Tile.Section4.Round3.R5StarProductiveOut
