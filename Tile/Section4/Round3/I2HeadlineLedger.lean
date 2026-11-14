/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarAdm0
import Tile.Section4.Round3.R5StarSemantics
import Tile.Section4.Round3.R5StarStaticContracts
import Tile.Section4.Round3.R5StarRawCbp
import Tile.Section4.Round3.R5StarRawCbpCorrect
import Tile.Section4.Round3.R5StarLftCodebook
import Tile.Section4.Round3.R5TravelRouteOK
import Tile.Section4.Round3.R5StarTrvCodebook
import Tile.Section4.Round3.R5StarCbpResidue
import Tile.Section4.Round3.R5StarCbpHeaders
import Tile.Section4.Round3.R5StarCbpKeys
import Tile.Section4.Round3.R5StarCbpInstalledContracts
import Tile.Section4.Round3.R5StarHseExtraction
import Tile.Section4.Round3.R5StarReceiverGeometry
import Tile.Section4.Round3.R5StarCleanRoot
import Tile.Section4.Round3.R5StarTowerEmbedding
import Tile.Section4.Round3.R5StarNonseedDelivery
import Tile.Section4.Round3.R5StarFiniteEnvelopeMove
import Tile.Section4.Round3.R5StarWholeArmConsistent
import Tile.Section4.Round3.R5StarSourceRegistrationTotal

/-! The paper-stage I2 boundary for the repaired stock, prime decoder and
unchanged physical native seed. All witness data are fixed by the imported
construction. This record leaves paper theorem proofs open; it does not
assert that the record is inhabited. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.I2HeadlineLedger
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarDecoderWitness R5StarSource R5StarAdm0 R5StarSemantics
universe u
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- The paper's remaining theorem stages, over the installed S* construction.
The static finite certificate is chosen once, before every target code and
history. Later fields consume that same certificate and the fixed source
contracts; no source model, role universe, world or service interpretation
is an independent datum. -/
structure I2Open : Prop where
  /-- Stage 2 orientation, `docs/r5-m1m2-proof.md:46–59` and CP30
  `GLOBAL-ORIENTATION-PROOF.md`: full nonblank stock coverage, all-role PNI,
  native seed occupancy and ordinary HEAD predecessor zm. -/
  orientation : R5StarOutgoingSource.PaperStatic.ExistsCertificate

/-- Stage 4 joint sender/material/prior-Commit authentication,
`docs/r5-m1m2-proof.md:340–380` and `docs/r5-m3-proof.md:82–120`, now produced
from the complete original `SourceRegistration`. The former ledger conclusion
is unchanged. -/
theorem joint_sender_material :
    ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed :=
  R5StarRelativeExtension.joint_sender_material_of_sourceRegistration
    R5StarSourceRegistrationTotal.sourceRegistration

/-- Stage 6 given-certificate relative extension,
`docs/r5-m3-proof.md:122–144`, now produced from the same original
`SourceRegistration`. The former ledger conclusion is unchanged. -/
theorem relative_extension :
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
      RelativeExtension code hcode hseed :=
  R5StarRelativeExtension.relative_extension_of_sourceRegistration
    R5StarSourceRegistrationTotal.sourceRegistration

/-- Stage 8 colored one-step lift, now produced from the complete original
prefix and receiver. The former ledger conclusion is unchanged. -/
theorem colored_one_step :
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
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  R5StarNonseedDelivery.colored_one_step_of_pre_site
    (by
      intro code hcode _h1 hseed G alpha cert y _hy e u sel bay _hface fork
      exact R5StarWholeArmConsistent.pre_siteConsistent sel bay fork)

/-- Stage 9 finite fixed-envelope move, now produced from the same prefix.
No additional caller site-consistency or delivery premise remains. -/
theorem finite_envelope_move :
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
  R5StarFiniteEnvelopeMove.finite_envelope_move_of_pre_site
    (by
      intro code hcode _h1 hseed G alpha cert y _hy e u sel bay _hface fork
      exact R5StarWholeArmConsistent.pre_siteConsistent sel bay fork)

/-- The unchanged I2 scope on S*: temperature one and arbitrary finite
stable target seeds, at every target-label universe. Generic CFF/HSE and
fixed-envelope omega adapters consume the exact same lineage family. -/
theorem i2_of_open (h : I2Open) :
    PointwiseUniversalAt R5StarPlatform.platform 1 Paper.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} := by
  have residue : R5StarStaticContracts.InstalledCbp.ResidueAbsorption :=
    R5StarCbpInstalledContracts.residueAbsorption
  have headers : R5StarStaticContracts.InstalledCbp.HeaderClosures :=
    R5StarCbpInstalledContracts.headerClosures
  apply R5StarSemantics.pointwise_of_certified
  obtain ⟨certificate,valid⟩ := h.orientation
  intro code hcode admissible
  obtain ⟨h1,hseed⟩ := admissible
  have authenticated := joint_sender_material certificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
  have cleanRoots := R5StarCleanRoot.finite_clean_and_root_ownership certificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed authenticated
  have commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Paper.GridLayout.slice (simulator code hcode hseed) (code.system hcode) := by
    intro before after event beforeProduced x tile wasNone isSome alpha alphaProduced image_eq
    have step : (simulator code hcode hseed).OneStep before after := by
      refine ⟨event.position,event.tile,event.canAttach.1,event.canAttach.2.1,?_⟩
      exact RepresentationCommitSound.event_after_val (simulator code hcode hseed) event
    have afterProduced : (simulator code hcode hseed).Producible after :=
      beforeProduced.trans _ (System.FiniteProduces.toProduces _ (Relation.ReflTransGen.single step))
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible afterProduced
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated after history
    exact R5StarReceiverGeometry.first_decode_legality certificate valid
      R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
      residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
      event beforeProduced history raw ancestry materials x tile wasNone isSome
      alpha alphaProduced image_eq
  have clean : ∀ source : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState source →
      (representation code hcode hseed).MapsCleanly Paper.GridLayout.slice source.1 := by
    intro source produced
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible
      (System.FiniteProduces.toProduces _ produced)
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated source history
    exact (cleanRoots source history raw ancestry materials).2 produced
  have extension : RelativeExtension code hcode hseed := relative_extension certificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  have hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := R5StarHseExtraction.hereditary_safe_extraction certificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
    extension cleanRoots commit
  have step : CertifiedSteps.Step (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := colored_one_step certificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed extension hse
  have tower : CertifiedSteps.Tower (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := R5StarTowerSites.coherent_tower cleanRoots
  let family := R5StarSemantics.canonical_of_certified_steps
    (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed)
    (seedLineage code hcode hseed) (fun certificate => certificate.typed) step hse tower
  have moves := finite_envelope_move certificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  refine ⟨R5StarSemantics.canonical_of_semantics code hcode hseed commit clean
    family.1 family.2 moves,?_⟩
  change (representation code hcode hseed).RangeIn (code.system hcode).tileSet
  exact R5StarConstruction.rangeIn code hcode hseed 0 []

/-- One entry per independent paper theorem field; no witness datum or
proved structural helper is counted as an additional obligation. -/
def openPropNames : List String :=
  ["orientation"]

theorem openPropNames_length : openPropNames.length = 1 := rfl

#check @joint_sender_material
#print axioms joint_sender_material
#check @relative_extension
#print axioms relative_extension
#check @colored_one_step
#print axioms colored_one_step
#check @finite_envelope_move
#print axioms finite_envelope_move

#print axioms I2Open
#print axioms i2_of_open
#print axioms openPropNames
#print axioms openPropNames_length
#check @I2Open
#check @i2_of_open
#check @openPropNames_length
end
end Tile.Section4.Round3.I2HeadlineLedger
