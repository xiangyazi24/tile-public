/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.ProspectiveReceiver
import Tile.Construction.Arm.Passes

/-! A requested positive target bond makes its facing OUT bay productive.
No liveness claim is made for an arbitrary bay. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.ProductiveOut
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef OutExit)
open Tile.Construction.Passes.Out.OutgoingEnvelope (cK framed_cK)
open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId digVal_chainDigits)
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
variable {cert : LineageCertificate code hcode hseed G alpha}

/-- The exact requested bond activates the selected record's facing OUT
segment. The returned exit belongs to the same root, bay and fork. -/
theorem outExit_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Nonempty (OutExit (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity)) := by
  have hback : Tile.Construction.Model.ServiceInstallLayout.sideStep
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay).2 = -e.step := by
    apply (Tile.Construction.Intake.DeliveryGeometry.dest_iff y e
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay).2).mp
    have he : Tile.Construction.Intake.ProspectiveReceiver.edge sel bay=
        (Position.translate e.step y,(Tile.Construction.Intake.ProspectiveReceiver.edge sel
            bay).2) :=
      Prod.ext sel.root_sender rfl
    rw [he] at hface
    exact hface
  obtain ⟨hp,hrec⟩ := sel.value
  have hbind : t∈Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val+1) hp)
      (Tile.Construction.Select.CarriedWordSelection.segDir
          (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay))) := by
    rw [←hrec,Tile.Construction.Intake.ProspectiveReceiver.bay_exit_segment]
    exact Tile.Construction.Intake.DeliveryGeometry.bondSide hcode t u e
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay).2 hback ht hbond
  obtain ⟨j,hj,-,-⟩ := Tile.Construction.Select.PrefixStations.exists_site_of_mem_bindingSet hp
    (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay))
        (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay)) hbind
  have hjb : Tile.Construction.Encoding.SideEncoder.tileAt code
      j∈Tile.Construction.Encoding.SideEncoder.bindingSet code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code (sel.root.chosen.val+1) hp)
      (Tile.Construction.Select.CarriedWordSelection.segDir
          (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay))) := by
          rw [hj]; exact hbind
  have hmark := (Tile.Construction.Select.CarriedWordSelection.takeable_iff_mem_bindingSet code
      hcode _ hp _ j).2 hjb
  have htab := Tile.Construction.Chain.FactsOfEnvelope.renderedEq_cK sel.canonical bay
  have hpositive : 1 ≤ sel.root.chosen.val+1 := Nat.succ_pos _
  have hbound : sel.root.chosen.val+1 ≤ (cK sel.root bay).n :=
      (Tile.Construction.Transport.BayWord.chosen_range sel.root).2
  have htable := htab.2.2.2.2 (sel.root.chosen.val+1)
    (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay)) hpositive hbound
  change sel.root.content.tab (sel.root.chosen.val+1)
      (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay)) =
    Tile.Construction.Select.CarriedWordSelection.codeTab code hcode (sel.root.chosen.val+1)
      (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay)) at htable
  have hseg : ((cK sel.root bay).tab (sel.root.chosen.val+1)
      (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side
          (Tile.Construction.Passes.Out.CarriedWord.digVal (cK sel.root bay).dig))).any
      (fun x => decide (x≠Tile.Construction.Encoding.SideEncoder.Mark.n))=true := by
    change (sel.root.content.tab (sel.root.chosen.val+1)
      (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side
          (Tile.Construction.Passes.Out.CarriedWord.digVal (chainDigits bay)))).any _=true
    rw [digVal_chainDigits,htable]
    change (Tile.Construction.Select.CarriedWordSelection.codeTab code hcode (sel.root.chosen.val+1)
      (Tile.Construction.Passes.Out.CarriedWord.outSide sel.root.side (chainId bay))).any _=true
    apply List.any_eq_true.mpr
    exact ⟨_,List.getElem_mem _,by simpa only [decide_eq_true_eq] using hmark⟩
  exact Tile.Construction.Passes.Out.Word.outExit_live (sel.root.bayWord bay fork) (cK sel.root bay)
    (Tile.Construction.Passes.Out.CarriedWord.stage sel.root.live sel.root.chosen.val
        sel.root.content.n (sel.root.content.n+1))
    (sel.root.chosen.val+1) (Tile.Construction.Transport.BayWord.bayWord_bits sel.root bay fork)
        (framed_cK sel.root bay)
    (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ sel.root.chosen.isLt)
    (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ sel.root.chosen.isLt)
    hpositive hbound hseg

#print axioms outExit_of_bond
end
end Tile.Construction.Intake.ProductiveOut
