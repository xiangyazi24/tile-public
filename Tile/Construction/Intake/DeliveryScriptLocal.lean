/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.WholePrefixParents
import Tile.Construction.Intake.DeliveryPrefixCube
import Tile.Construction.Head.Vacant
import Tile.Construction.Intake.FacingBay
import Tile.Construction.Seed.Delivery
import Tile.Construction.Intake.Stock
import Tile.Construction.Select.SeamReification

/-! # `DeliveryScriptLocal` from ambient compatibility of the delivery prefix

Every clause of the M4 §2.1 delivery script is supplied
by checked producers except ambient compatibility of the exact non-seed prefix
`pre sel bay fork` with the certificate state (`hpre`):

* seed-centre neighbour: `Tile.Construction.Seed.Delivery.delivery_of_seedCentre` (pre = []);
* otherwise `Tile.Construction.Intake.SourceSelection.sourceSelection` and
  `Tile.Construction.Intake.FacingBay.facing_bay`, stock `pre_stock`, cube `pre_cube`, parents
  `pre_head_parentAt_of_bond`, HEAD vacancy `head_vacant`, HEAD cube `head_cube`, HEAD stock
  `q6_mem_star`. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.DeliveryScriptLocal
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope
open Tile.Construction.Model.ServiceInstallLayout (destination incoming receivingSide)
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The odd HEAD tile of every side is installed. -/
theorem headTile_stock (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) :
    Tile.Construction.Progress.CaseNoHead.headTile c.side ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  obtain ⟨column,index,-,-,hmove⟩ := Tile.Construction.Select.SeamReification.q6FirstMove hcode
      hseed c
  have h := Tile.Construction.Intake.Stock.q6_mem_star c column index
  change ((ReceiverRole.q6 column index : ReceiverRole hcode hseed c).move).2 ∈ _ at h
  rw [hmove] at h
  exact (Tile.Construction.Progress.CaseNoHead.headTile_eq c) ▸ h

/-- Ambient compatibility of the exact prefix on the original positive-bond bay. -/
def PreCompatible (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
    alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3), destination (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y →
    ∀ (t : TileType 2 (GluePort code.Label)), t ∈ (code.system hcode).tileSet →
    0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
    ∀ fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef,
      Tile.Construction.Progress.FirstMissing.Compatible G.1
          (Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)

theorem deliveryScriptLocal_of_preCompatible (hpre : PreCompatible code hcode hseed) :
    Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed := by
  intro st placements run raw ancestry _materials y hund _hnr _hnc _hns t ht e u hx hbond
    G alpha cert hext
  have hdec : alpha.1 = (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 :=
    hext.1
  have hy : alpha.1 y = none := by rw [hdec]; exact hund
  have hxu : alpha.1 (Position.translate e.step y) = some u := by rw [hdec]; exact hx
  rcases Tile.Construction.Intake.SourceSelection.sourceSelection cert hxu with ⟨tau,hp,hd⟩ | hsel
  · -- the native seed neighbour: the empty prefix
    obtain ⟨w,-⟩ := Tile.Construction.Seed.Delivery.delivery_of_seedCentre cert y e u t hy ht hbond
        tau hp hd
    let script := w.pre ++ [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y
        w.side]
    have hmem : ∀ a ∈ script, a ∈ script ++ w.rest := fun a ha => List.mem_append_left _ ha
    refine ⟨script,w.side,w.edge,⟨w.pre,rfl⟩,w.head_vacant,
      fun a ha => w.stock a (hmem a ha),?_,fun a ha => w.compatible a (hmem a ha),?_⟩
    · intro i
      exact Tile.Construction.Intake.DeliveryScript.parentAt_prefix _ _ script w.rest i (w.parent _)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact w.pre_cube a ha
      · rw [List.mem_singleton.mp ha]
        exact Or.inr w.head_cube
  · obtain ⟨sel⟩ := hsel
    obtain ⟨bay,hface⟩ := Tile.Construction.Intake.FacingBay.facing_bay cert y e u hy sel
    let fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef := .birth 0
    let side : Fin 4 := receivingSide (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)
    have hedge : Tile.Construction.Intake.ProspectiveReceiver.edge sel bay = incoming y side :=
      (Tile.Construction.Model.ServiceInstallLayout.incoming_destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)).symm.trans
          (congrArg (fun z => incoming z side) hface)
    have hsender : sel.root.word.sender = Position.translate e.step y := sel.root_sender
    refine ⟨Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork ++
      [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y side],side,?_,
      ⟨Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork,rfl⟩,
      Tile.Construction.Head.Vacant.head_vacant cert hy side,?_,
      Tile.Construction.Intake.WholePrefixParents.pre_head_parentAt_of_bond y e sel bay hface fork t
          ht hbond,?_,?_⟩
    · rw [← hedge]
      exact hsender
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact Tile.Construction.Intake.DeliveryPrefixStock.pre_stock sel bay fork a ha
      · rw [List.mem_singleton.mp ha]
        have h := headTile_stock hcode hseed
          (Tile.Construction.Intake.ProspectiveReceiver.context sel bay fork fork 0)
        exact h
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hpre cert y hy e sel bay hface t ht hbond fork a ha
      · rw [List.mem_singleton.mp ha]
        exact Or.inl (Tile.Construction.Head.Vacant.head_vacant cert hy side)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases Tile.Construction.Intake.DeliveryPrefixCube.pre_cube sel bay fork a ha with h | h
        · left; rw [← hsender]; exact h
        · right; rw [← hface]; exact h
      · rw [List.mem_singleton.mp ha]
        exact Or.inr (Tile.Construction.Intake.DeliveryGeometry.head_cube y side)

end Tile.Construction.Intake.DeliveryScriptLocal

open Tile.Construction.Intake.DeliveryScriptLocal in
#print axioms headTile_stock
open Tile.Construction.Intake.DeliveryScriptLocal in
#print axioms deliveryScriptLocal_of_preCompatible

#check @Tile.Construction.Intake.DeliveryScriptLocal.PreCompatible
#check @Tile.Construction.Intake.DeliveryScriptLocal.deliveryScriptLocal_of_preCompatible
