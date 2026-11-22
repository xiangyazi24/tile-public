/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseEntrySfClosed
import Tile.Construction.Intake.PreEntryScript
import Tile.Construction.Progress.CaseHeadNoClaimClosed
import Tile.Construction.Progress.DecodedOwnerExtraction
import Tile.Construction.Intake.PreCompatible

/-! # M4 field `finite_envelope_move` from the delivery prefix alone

The exact M4 reduction retains its delivery-script input explicitly.
Three of the four M4 cases are closed (`caseEntry`, `caseClaimNoEntry`,
`caseHeadNoClaim`); CaseNoHead's other inputs are closed terms
(`outgoingFromDispatch`, `rootsCanonical`, `noPostSelectBeforeDecode_of_encoded`,
`decodedOwnerExtraction_of` from the field's own premises). -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.FiniteEnvelopeMove
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Platform.Semantics
open Tile.Construction.Progress.FiniteEnvelope Tile.Construction.Invariant.RootOwnership
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- CaseNoHead with every input except the delivery prefix supplied. -/
theorem caseNoHead_of_delivery {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (h1 : code.temperature = 1)
    (clean : CleanAndRootOwnership code hcode hseed)
    (commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed) (code.system hcode))
    (delivery : Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed :=
  Tile.Construction.Progress.CaseAssembly.caseNoHead_reduced h1
      Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
    (Tile.Construction.Return.Take.noPostSelectBeforeDecode_of_encoded
      (Tile.Construction.Transport.SenderPrime.cdInputEncoded
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)))
    (Tile.Construction.Progress.DecodedOwnerExtraction.decodedOwnerExtraction_of clean commit)
        delivery

/-- The four cases under the field's premises, given the delivery prefix. -/
theorem finiteEnvelopeCases_of_delivery
    (hdelivery : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed) :
    FiniteEnvelopeCases := by
  intro _certificate _valid _hsp _hqc _hlk _hhc _hra _hcb _htc code hcode h1 hseed _hbirth hclean
    hcommit
  exact ⟨Tile.Construction.Progress.CaseEntrySfClosed.caseEntry h1,
      Tile.Construction.Intake.PreEntryScript.caseClaimNoEntry h1,
    Tile.Construction.Progress.CaseHeadNoClaimClosed.caseHeadNoClaim h1,
    caseNoHead_of_delivery h1 hclean hcommit (hdelivery code hcode h1 hseed)⟩

/-- Exact type of `I2Open.finite_envelope_move` from the delivery prefix. -/
theorem finite_envelope_move_of_delivery
    (hdelivery : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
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
      (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
          (Position.translate e.step y) u)
      (bay : Fin 3), Tile.Construction.Model.ServiceInstallLayout.destination
          (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y →
      ∀ fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef,
        Tile.Construction.Progress.ColoredOneStep.SiteConsistent
            (Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      FiniteEnvelopeMoves code hcode hseed :=
  finite_envelope_move_of_delivery fun code hcode h1 hseed =>
    Tile.Construction.Intake.DeliveryScriptLocal.deliveryScriptLocal_of_preCompatible
      (Tile.Construction.Intake.PreCompatible.preCompatible_of (hsite code hcode h1 hseed))

end Tile.Construction.Passes.Cbp.FiniteEnvelopeMove

open Tile.Construction.Passes.Cbp.FiniteEnvelopeMove in
#print axioms caseNoHead_of_delivery
open Tile.Construction.Passes.Cbp.FiniteEnvelopeMove in
#print axioms finiteEnvelopeCases_of_delivery
open Tile.Construction.Passes.Cbp.FiniteEnvelopeMove in
#print axioms finite_envelope_move_of_delivery

#check @Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.finite_envelope_move_of_delivery

#check @Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.finite_envelope_move_of_pre_site
#print axioms Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.finite_envelope_move_of_pre_site
