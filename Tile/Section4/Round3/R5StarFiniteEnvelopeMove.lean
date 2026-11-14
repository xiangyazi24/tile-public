/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCaseEntrySfClosed
import Tile.Section4.Round3.R5StarPreEntryScript
import Tile.Section4.Round3.R5StarCaseHeadNoClaimClosed
import Tile.Section4.Round3.R5StarDecodedOwnerExtraction
import Tile.Section4.Round3.R5StarPreCompatible

/-! # M4 field `finite_envelope_move` from the delivery prefix alone

The exact M4 reduction retains its delivery-script input explicitly.
Three of the four M4 cases are closed (`caseEntry`, `caseClaimNoEntry`,
`caseHeadNoClaim`); CaseNoHead's other inputs are closed terms
(`outgoingFromDispatch`, `rootsCanonical`, `noPostSelectBeforeDecode_of_encoded`,
`decodedOwnerExtraction_of` from the field's own premises). -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFiniteEnvelopeMove
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation Tile.Section4.U4
open R5StarHistory R5StarDecoderWitness R5StarSource R5StarAdm0 R5StarSemantics
open R5StarFiniteEnvelope R5StarRootOwnership
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- CaseNoHead with every input except the delivery prefix supplied. -/
theorem caseNoHead_of_delivery {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (h1 : code.temperature = 1)
    (clean : CleanAndRootOwnership code hcode hseed)
    (commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Paper.GridLayout.slice (simulator code hcode hseed) (code.system hcode))
    (delivery : R5StarCaseNoHead.DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed :=
  R5StarCaseAssembly.caseNoHead_reduced h1 R5StarOutgoingEnvelope.outgoingFromDispatch
    (R5StarSenderPrime.rootsCanonical (R5StarCleanRoot.chainFacts code hcode hseed))
    (R5StarReturnTake.noPostSelectBeforeDecode_of_encoded
      (R5StarSenderPrime.cdInputEncoded (R5StarCleanRoot.chainFacts code hcode hseed)))
    (R5StarDecodedOwnerExtraction.decodedOwnerExtraction_of clean commit) delivery

/-- The four cases under the field's premises, given the delivery prefix. -/
theorem finiteEnvelopeCases_of_delivery
    (hdelivery : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      R5StarCaseNoHead.DeliveryScriptLocal code hcode hseed) :
    FiniteEnvelopeCases := by
  intro _certificate _valid _hsp _hqc _hlk _hhc _hra _hcb _htc code hcode h1 hseed _hbirth hclean
    hcommit
  exact ⟨R5StarCaseEntrySfClosed.caseEntry h1, R5StarPreEntryScript.caseClaimNoEntry h1,
    R5StarCaseHeadNoClaimClosed.caseHeadNoClaim h1,
    caseNoHead_of_delivery h1 hclean hcommit (hdelivery code hcode h1 hseed)⟩

/-- Exact type of `I2Open.finite_envelope_move` from the delivery prefix. -/
theorem finite_envelope_move_of_delivery
    (hdelivery : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      R5StarCaseNoHead.DeliveryScriptLocal code hcode hseed) :
    ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Paper.GridLayout.slice (simulator code hcode hseed) (code.system hcode) →
      FiniteEnvelopeMoves code hcode hseed :=
  finite_envelope_move_of (finiteEnvelopeCases_of_delivery hdelivery)

/-- The exact finite-envelope field consumer, with only the original scoped
prefix consistency input left. Ambient ownership and delivery are produced. -/
theorem finite_envelope_move_of_pre_site
    (hsite : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      ∀ {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
      (cert : LineageCertificate code hcode hseed G alpha) (y : Position 2),
      alpha.1 y = none → ∀ (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
      (sel : R5StarSourceSelection.SourceSelection cert (Position.translate e.step y) u)
      (bay : Fin 3), R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay) = y →
      ∀ fork : R5StarOutgoingSource.EntryRef,
        R5StarColoredOneStep.SiteConsistent (R5StarDeliveryPrefixStock.pre sel bay fork)) :
    ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Paper.GridLayout.slice (simulator code hcode hseed) (code.system hcode) →
      FiniteEnvelopeMoves code hcode hseed :=
  finite_envelope_move_of_delivery fun code hcode h1 hseed =>
    R5StarDeliveryScriptLocal.deliveryScriptLocal_of_preCompatible
      (R5StarPreCompatible.preCompatible_of (hsite code hcode h1 hseed))

end Tile.Section4.Round3.R5StarFiniteEnvelopeMove

open Tile.Section4.Round3.R5StarFiniteEnvelopeMove in
#print axioms caseNoHead_of_delivery
open Tile.Section4.Round3.R5StarFiniteEnvelopeMove in
#print axioms finiteEnvelopeCases_of_delivery
open Tile.Section4.Round3.R5StarFiniteEnvelopeMove in
#print axioms finite_envelope_move_of_delivery

#check @Tile.Section4.Round3.R5StarFiniteEnvelopeMove.finite_envelope_move_of_delivery

#check @Tile.Section4.Round3.R5StarFiniteEnvelopeMove.finite_envelope_move_of_pre_site
#print axioms Tile.Section4.Round3.R5StarFiniteEnvelopeMove.finite_envelope_move_of_pre_site
