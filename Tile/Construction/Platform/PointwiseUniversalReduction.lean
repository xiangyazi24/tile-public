/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Adm0
import Tile.Construction.Platform.Semantics
import Tile.Construction.Platform.StaticContracts
import Tile.Construction.Passes.Cbp.RawCbp
import Tile.Construction.Passes.Cbp.RawCbpCorrect
import Tile.Construction.Passes.Lift.LftCodebook
import Tile.Construction.Travel.RouteOK
import Tile.Construction.Travel.TrvCodebook
import Tile.Construction.Passes.Cbp.Residue
import Tile.Construction.Passes.Cbp.Headers
import Tile.Construction.Passes.Cbp.Keys
import Tile.Construction.Passes.Cbp.InstalledContracts
import Tile.Construction.Tower.HseExtraction
import Tile.Construction.Transport.ReceiverGeometry
import Tile.Construction.Invariant.CleanRoot
import Tile.Construction.Tower.Embedding
import Tile.Construction.Intake.NonseedDelivery
import Tile.Construction.Passes.Cbp.FiniteEnvelopeMove
import Tile.Construction.Arm.WholeArmConsistent
import Tile.Construction.Travel.SourceRegistrationTotal

/-! The paper-stage I2 boundary for the repaired stock, prime decoder and
unchanged physical native seed. All witness data are fixed by the imported
construction. This record leaves paper theorem proofs open; it does not
assert that the record is inhabited. -/
set_option autoImplicit false
namespace Tile.Construction.Platform.PointwiseUniversalReduction
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Platform.Semantics
universe u
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The paper's remaining theorem stages, over the installed S* construction.
The static finite certificate is chosen once, before every target code and
history. Later fields consume that same certificate and the fixed source
contracts; no source model, role universe, world or service interpretation
is an independent datum. -/
structure I2Open : Prop where
  /-- Stage 2 orientation, `docs/r5-m1m2-proof.md:46–59` and CP30
  `GLOBAL-ORIENTATION-PROOF.md`: full nonblank stock coverage, all-role PNI,
  native seed occupancy and ordinary HEAD predecessor zm. -/
  orientation : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate

/-- Stage 4 joint sender/material/prior-Commit authentication,
`docs/r5-m1m2-proof.md:340–380` and `docs/r5-m3-proof.md:82–120`, now produced
from the complete original `SourceRegistration`. The former ledger conclusion
is unchanged. -/
theorem joint_sender_material :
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
      BirthAuthentication code hcode hseed :=
  Tile.Construction.Return.RelativeExtension.joint_sender_material_of_sourceRegistration
    Tile.Construction.Travel.SourceRegistrationTotal.sourceRegistration

/-- Stage 6 given-certificate relative extension,
`docs/r5-m3-proof.md:122–144`, now produced from the same original
`SourceRegistration`. The former ledger conclusion is unchanged. -/
theorem relative_extension :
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
      RelativeExtension code hcode hseed :=
  Tile.Construction.Return.RelativeExtension.relative_extension_of_sourceRegistration
    Tile.Construction.Travel.SourceRegistrationTotal.sourceRegistration

/-- Stage 8 colored one-step lift, now produced from the complete original
prefix and receiver. The former ledger conclusion is unchanged. -/
theorem colored_one_step :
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
      RelativeExtension code hcode hseed →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  Tile.Construction.Intake.NonseedDelivery.colored_one_step_of_pre_site
    (by
      intro code hcode _h1 hseed G alpha cert y _hy e u sel bay _hface fork
      exact Tile.Construction.Arm.WholeArmConsistent.pre_siteConsistent sel bay fork)

/-- Stage 9 finite fixed-envelope move, now produced from the same prefix.
No additional caller site-consistency or delivery premise remains. -/
theorem finite_envelope_move :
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
  Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.finite_envelope_move_of_pre_site
    (by
      intro code hcode _h1 hseed G alpha cert y _hy e u sel bay _hface fork
      exact Tile.Construction.Arm.WholeArmConsistent.pre_siteConsistent sel bay fork)

/-- The unchanged I2 scope on S*: temperature one and arbitrary finite
stable target seeds, at every target-label universe. Generic CFF/HSE and
fixed-envelope omega adapters consume the exact same lineage family. -/
theorem i2_of_open (h : I2Open) :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} := by
  have residue : Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption :=
    Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption
  have headers : Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures :=
    Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures
  apply Tile.Construction.Platform.Semantics.pointwise_of_certified
  obtain ⟨certificate,valid⟩ := h.orientation
  intro code hcode admissible
  obtain ⟨h1,hseed⟩ := admissible
  have authenticated := joint_sender_material certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
  have cleanRoots := Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership
      certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed authenticated
  have commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
          (code.system hcode) := by
    intro before after event beforeProduced x tile wasNone isSome alpha alphaProduced image_eq
    have step : (simulator code hcode hseed).OneStep before after := by
      refine ⟨event.position,event.tile,event.canAttach.1,event.canAttach.2.1,?_⟩
      exact RepresentationCommitSound.event_after_val (simulator code hcode hseed) event
    have afterProduced : (simulator code hcode hseed).Producible after :=
      beforeProduced.trans _ (System.FiniteProduces.toProduces _
          (Relation.ReflTransGen.single step))
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible afterProduced
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated after history
    exact Tile.Construction.Transport.ReceiverGeometry.first_decode_legality certificate valid
      Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
          Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
          Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
      residue Tile.Construction.Passes.Lift.LftCodebook.codebook
          Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
      event beforeProduced history raw ancestry materials x tile wasNone isSome
      alpha alphaProduced image_eq
  have clean : ∀ source : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState source →
      (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
          source.1 := by
    intro source produced
    obtain ⟨history⟩ := SourceHistory.nonempty_of_producible
      (System.FiniteProduces.toProduces _ produced)
    obtain ⟨raw,ancestry,⟨materials⟩⟩ := authenticated source history
    exact (cleanRoots source history raw ancestry materials).2 produced
  have extension : RelativeExtension code hcode hseed := relative_extension certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  have hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) :=
          Tile.Construction.Tower.HseExtraction.hereditary_safe_extraction certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    extension cleanRoots commit
  have step : CertifiedSteps.Step (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := colored_one_step certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed extension hse
  have tower : CertifiedSteps.Tower (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := Tile.Construction.Tower.Sites.coherent_tower cleanRoots
  let family := Tile.Construction.Platform.Semantics.canonical_of_certified_steps
    (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed)
    (seedLineage code hcode hseed) (fun certificate => certificate.typed) step hse tower
  have moves := finite_envelope_move certificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  refine ⟨Tile.Construction.Platform.Semantics.canonical_of_semantics code hcode hseed commit clean
    family.1 family.2 moves,?_⟩
  change (representation code hcode hseed).RangeIn (code.system hcode).tileSet
  exact Tile.Construction.Platform.Construction.rangeIn code hcode hseed 0 []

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
end Tile.Construction.Platform.PointwiseUniversalReduction
