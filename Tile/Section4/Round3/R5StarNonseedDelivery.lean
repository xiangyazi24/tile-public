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
import Tile.Section4.Round3.R5StarProspectiveReceiverAmbient
import Tile.Section4.Round3.R5StarDeliveryReceiverDisjoint
import Tile.Section4.Round3.R5StarPreCompatible

/-! # Complete delivery from the original nonseed source selection

The prospective receiver is constructed for the requested binding tile. Its
HEAD and continuation retain the exact source word and receiving frame. All
receiver stock, parents, ambient compatibility, cube and decoding clauses are
proved here using the checked receiver producers. The only supplied clauses
are compatibility of the delivery prefix with the original state, and
consistency within that prefix.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarNonseedDelivery
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarFiniteEnvelope
open R5StarDeliveryScript R5StarDeliveryLinks
open R5ServiceInstallLayout (destination incoming receivingSide)
open R5StarDeliveryPrefixStock (pre)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
attribute [local irreducible] DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-- Continue a linked prefix through its last HEAD using the serial receiver
list. The original HEAD occurs once in the resulting program. -/
private theorem linked_receiver {ctx : Move → Prop} (before rest : List Move) (head : Move)
    (parents : Linked ctx (before ++ [head])) (serial : Serial (head :: rest)) :
    Linked ctx ((before ++ [head]) ++ rest) := by
  apply parents.append
  apply linked_of_serial
  · intro i hi
    have step := serial (i+1) (by simp only [List.length_cons]; omega)
    simpa only [List.getElem_cons_succ] using step
  · intro positive
    refine ⟨head, Or.inr (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
    have step := serial 0 (by simp only [List.length_cons]; omega)
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using step

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Complete original nonseed branch. No future registration, receiver
occupancy, writer, output or selected-root hypothesis is added. -/
theorem delivery_of_selection (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (hy : alpha.1 y = none)
    (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3) (hface : destination (R5StarProspectiveReceiver.edge sel bay) = y)
    (fork : R5StarOutgoingSource.EntryRef)
    (t : TileType 2 (GluePort code.Label)) (ht : t ∈ (code.system hcode).tileSet)
    (hbond : 0 < bondStrength (code.system hcode).glue.interactionLaw t u e)
    (hcompatible : R5StarFirstMissing.Compatible G.1 (pre sel bay fork))
    (hconsistent : R5StarColoredOneStep.SiteConsistent (pre sel bay fork)) :
    ∃ w : DeliveryWitness (hcode := hcode) G y e t, w.pre = pre sel bay fork := by
  let future : R5StarOutgoingSource.EntryRef := .birth 0
  let c := R5StarProspectiveReceiver.context sel bay future future 0
  obtain ⟨take,rest,hrole,htake,hsplit,hlast,hserial,hstock,hcube,hsc,hdecode⟩ :=
    R5StarDesiredTakeContinuation.specified_continuation_exists y e sel bay hface
      future future 0 t ht hbond
  let receiver := R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed) c take
  have receiverEq : receiver = headEntry code.tiles.length y c.side :: rest := hsplit
  have hside : c.side = receivingSide (R5StarProspectiveReceiver.edge sel bay) := rfl
  have hlist : ((pre sel bay fork ++ [headEntry code.tiles.length y c.side]) ++ rest) =
      pre sel bay fork ++ receiver := by
    rw [receiverEq]
    simp only [List.append_assoc, List.singleton_append]
  have linked : Linked (fun a => G.1 a.1 = some a.2)
      ((pre sel bay fork ++ [headEntry code.tiles.length y c.side]) ++ rest) := by
    apply linked_receiver
    · rw [hside]
      exact R5StarWholePrefixParents.pre_head_linked_of_bond y e sel bay hface fork t ht hbond
    · rw [← receiverEq]
      exact hserial
  have hedge : R5StarProspectiveReceiver.edge sel bay = incoming y c.side := by
    rw [hside]
    exact (R5ServiceInstallLayout.incoming_destination (R5StarProspectiveReceiver.edge sel bay)).symm.trans
      (congrArg (fun z => incoming z (receivingSide (R5StarProspectiveReceiver.edge sel bay))) hface)
  have hcross := R5StarDeliveryReceiverDisjoint.consistent sel bay fork future future 0 take hrole
  have hamb := R5StarProspectiveReceiverAmbient.compatible cert y hy e sel bay hface
    future future 0 take hrole
  refine ⟨{
    pre := pre sel bay fork
    side := c.side
    rest := rest
    edge := ?_
    head_vacant := R5StarHeadVacant.head_vacant cert hy c.side
    head_cube := R5StarDeliveryGeometry.head_cube y c.side
    stock := ?_
    parent := parentAt_of_linked code hcode hseed G.1 _ linked
    compatible := ?_
    consistent := ?_
    pre_cube := ?_
    rest_cube := ?_
    decodes := ?_
  }, rfl⟩
  · rw [← hedge]
    exact sel.root_sender
  · rw [hlist]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact R5StarDeliveryPrefixStock.pre_stock sel bay fork a ha
    · exact hstock a ha
  · rw [hlist]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcompatible a ha
    · exact hamb a ha
  · rw [hlist]
    intro a ha b hb hp
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp hb with hb | hb
      · exact hconsistent a ha b hb hp
      · exact hcross a ha b hb hp
    · rcases List.mem_append.mp hb with hb | hb
      · exact (hcross b hb a ha hp.symm).symm
      · exact hsc a ha b hb hp
  · intro a ha
    rcases R5StarDeliveryPrefixCube.pre_cube sel bay fork a ha with hs | hd
    · left
      rw [← sel.root_sender]
      exact hs
    · right
      rw [← hface]
      exact hd
  · intro a ha
    exact hcube a (by change a ∈ receiver; rw [receiverEq]; exact List.mem_cons_of_mem _ ha)
  · intro X _ hall
    apply hdecode X
    intro a ha
    apply hall a
    rw [hlist]
    exact List.mem_append_right _ ha

/-- Assemble both original neighbour branches. The first supplied input is
the canonical bond-carrying `PreCompatible`.
The second is the whole-prefix consistency supplied by lane A. -/
theorem deliveryScript_of_prefix
    (hcompatible : R5StarDeliveryScriptLocal.PreCompatible code hcode hseed)
    (hconsistent : ∀ {G : (simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
      (bay : Fin 3), destination (R5StarProspectiveReceiver.edge sel bay) = y →
      ∀ fork : R5StarOutgoingSource.EntryRef,
        R5StarColoredOneStep.SiteConsistent (pre sel bay fork)) :
    DeliveryScript code hcode hseed := by
  intro G alpha cert y e u t hy hx ht hbond
  rcases R5StarSourceSelection.sourceSelection cert hx with ⟨tau,hp,hd⟩ | hsel
  · obtain ⟨w,_⟩ := R5StarSeedDelivery.delivery_of_seedCentre cert y e u t hy ht hbond tau hp hd
    exact ⟨w⟩
  · obtain ⟨sel⟩ := hsel
    obtain ⟨bay,hface⟩ := R5StarFacingBay.facing_bay cert y e u hy sel
    let fork : R5StarOutgoingSource.EntryRef := .birth 0
    obtain ⟨w,_⟩ := delivery_of_selection cert y e hy sel bay hface fork t ht hbond
      (hcompatible cert y hy e sel bay hface t ht hbond fork)
      (hconsistent cert y hy e sel bay hface fork)
    exact ⟨w⟩

/-- The exact colored-one-step field, with only the original scoped prefix
consistency input left. The complete receiver and ambient prefix are produced. -/
theorem colored_one_step_of_pre_site
    (hsite : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
      (bay : Fin 3), destination (R5StarProspectiveReceiver.edge sel bay) = y →
      ∀ fork : R5StarOutgoingSource.EntryRef,
        R5StarColoredOneStep.SiteConsistent (pre sel bay fork)) :
    ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      R5StarSemantics.CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      R5StarSemantics.CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  apply R5StarDeliveryScript.colored_one_step_of_delivery
  intro _certificate _valid _hprefix _hheader _hkeys _hclosures _hresidue _hlft _htrv
    code hcode h1 hseed
  exact deliveryScript_of_prefix
    (R5StarPreCompatible.preCompatible_of (hsite code hcode h1 hseed))
    (hsite code hcode h1 hseed)

#check @colored_one_step_of_pre_site
#print axioms colored_one_step_of_pre_site

#check @delivery_of_selection
#print axioms delivery_of_selection
#check @deliveryScript_of_prefix
#print axioms deliveryScript_of_prefix

end
end Tile.Section4.Round3.R5StarNonseedDelivery
