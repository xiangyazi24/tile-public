/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarWholePrefixParents
import Tile.Section4.Round3.R5StarDeliveryPrefixCube
import Tile.Section4.Round3.R5StarHeadVacant
import Tile.Section4.Round3.R5StarFacingBay
import Tile.Section4.Round3.R5StarSeedDelivery
import Tile.Section4.Round3.R5StarIntakeStock
import Tile.Section4.Round3.R5StarSeamReification

/-! # `DeliveryScriptLocal` from ambient compatibility of the delivery prefix

Every clause of the M4 §2.1 delivery script is supplied
by checked producers except ambient compatibility of the exact non-seed prefix
`pre sel bay fork` with the certificate state (`hpre`):

* seed-centre neighbour: `R5StarSeedDelivery.delivery_of_seedCentre` (pre = []);
* otherwise `R5StarSourceSelection.sourceSelection` and `R5StarFacingBay.facing_bay`,
  stock `pre_stock`, cube `pre_cube`, parents `pre_head_parentAt_of_bond`,
  HEAD vacancy `head_vacant`, HEAD cube `head_cube`, HEAD stock `q6_mem_star`. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDeliveryScriptLocal
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarFiniteEnvelope
open R5ServiceInstallLayout (destination incoming receivingSide)
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
attribute [local irreducible] DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The odd HEAD tile of every side is installed. -/
theorem headTile_stock (hcode : code.Valid) (hseed : code.seed.length = 1) (c : ReceiverContext code) :
    R5StarCaseNoHead.headTile c.side ∈ DelayDepositRepairStock.starInventory.stock := by
  obtain ⟨column,index,-,-,hmove⟩ := R5StarSeamReification.q6FirstMove hcode hseed c
  have h := R5StarIntakeStock.q6_mem_star c column index
  change ((ReceiverRole.q6 column index : ReceiverRole hcode hseed c).move).2 ∈ _ at h
  rw [hmove] at h
  exact (R5StarCaseNoHead.headTile_eq c) ▸ h

/-- Ambient compatibility of the exact prefix on the original positive-bond bay. -/
def PreCompatible (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
    alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3), destination (R5StarProspectiveReceiver.edge sel bay) = y →
    ∀ (t : TileType 2 (GluePort code.Label)), t ∈ (code.system hcode).tileSet →
    0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
    ∀ fork : R5StarOutgoingSource.EntryRef,
      R5StarFirstMissing.Compatible G.1 (R5StarDeliveryPrefixStock.pre sel bay fork)

theorem deliveryScriptLocal_of_preCompatible (hpre : PreCompatible code hcode hseed) :
    R5StarCaseNoHead.DeliveryScriptLocal code hcode hseed := by
  intro st placements run raw ancestry _materials y hund _hnr _hnc _hns t ht e u hx hbond
    G alpha cert hext
  have hdec : alpha.1 = (representation code hcode hseed).represented Paper.GridLayout.slice st.1 :=
    hext.1
  have hy : alpha.1 y = none := by rw [hdec]; exact hund
  have hxu : alpha.1 (Position.translate e.step y) = some u := by rw [hdec]; exact hx
  rcases R5StarSourceSelection.sourceSelection cert hxu with ⟨tau,hp,hd⟩ | hsel
  · -- the native seed neighbour: the empty prefix
    obtain ⟨w,-⟩ := R5StarSeedDelivery.delivery_of_seedCentre cert y e u t hy ht hbond tau hp hd
    let script := w.pre ++ [R5StarDeliveryScript.headEntry code.tiles.length y w.side]
    have hmem : ∀ a ∈ script, a ∈ script ++ w.rest := fun a ha => List.mem_append_left _ ha
    refine ⟨script,w.side,w.edge,⟨w.pre,rfl⟩,w.head_vacant,
      fun a ha => w.stock a (hmem a ha),?_,fun a ha => w.compatible a (hmem a ha),?_⟩
    · intro i
      exact R5StarDeliveryScript.parentAt_prefix _ _ script w.rest i (w.parent _)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact w.pre_cube a ha
      · rw [List.mem_singleton.mp ha]
        exact Or.inr w.head_cube
  · obtain ⟨sel⟩ := hsel
    obtain ⟨bay,hface⟩ := R5StarFacingBay.facing_bay cert y e u hy sel
    let fork : R5StarOutgoingSource.EntryRef := .birth 0
    let side : Fin 4 := receivingSide (R5StarProspectiveReceiver.edge sel bay)
    have hedge : R5StarProspectiveReceiver.edge sel bay = incoming y side :=
      (R5ServiceInstallLayout.incoming_destination
        (R5StarProspectiveReceiver.edge sel bay)).symm.trans
          (congrArg (fun z => incoming z side) hface)
    have hsender : sel.root.word.sender = Position.translate e.step y := sel.root_sender
    refine ⟨R5StarDeliveryPrefixStock.pre sel bay fork ++
      [R5StarDeliveryScript.headEntry code.tiles.length y side],side,?_,
      ⟨R5StarDeliveryPrefixStock.pre sel bay fork,rfl⟩,
      R5StarHeadVacant.head_vacant cert hy side,?_,
      R5StarWholePrefixParents.pre_head_parentAt_of_bond y e sel bay hface fork t ht hbond,?_,?_⟩
    · rw [← hedge]
      exact hsender
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact R5StarDeliveryPrefixStock.pre_stock sel bay fork a ha
      · rw [List.mem_singleton.mp ha]
        have h := headTile_stock hcode hseed
          (R5StarProspectiveReceiver.context sel bay fork fork 0)
        exact h
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hpre cert y hy e sel bay hface t ht hbond fork a ha
      · rw [List.mem_singleton.mp ha]
        exact Or.inl (R5StarHeadVacant.head_vacant cert hy side)
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases R5StarDeliveryPrefixCube.pre_cube sel bay fork a ha with h | h
        · left; rw [← hsender]; exact h
        · right; rw [← hface]; exact h
      · rw [List.mem_singleton.mp ha]
        exact Or.inr (R5StarDeliveryGeometry.head_cube y side)

end Tile.Section4.Round3.R5StarDeliveryScriptLocal

open Tile.Section4.Round3.R5StarDeliveryScriptLocal in
#print axioms headTile_stock
open Tile.Section4.Round3.R5StarDeliveryScriptLocal in
#print axioms deliveryScriptLocal_of_preCompatible

#check @Tile.Section4.Round3.R5StarDeliveryScriptLocal.PreCompatible
#check @Tile.Section4.Round3.R5StarDeliveryScriptLocal.deliveryScriptLocal_of_preCompatible
