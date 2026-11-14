/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.I2HeadlineLedger
import Tile.Section4.Round3.R5StarOrientationFinal

/-!
# The installed R5Star canonical certificate

The certificate and its reseeding invariant share the same canonical fiber
family. The installed simulator and prime representation are retained
definitionally, and the pointwise package exposes their physical readbacks.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCanonicalCertificate

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarDecoderWitness R5StarSource R5StarAdm0 R5StarSemantics

universe u

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths
  DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- The certificate constructor used by the installed semantic assembly.
Its fiber projection is definitionally the supplied family. -/
private def certificateOfSemantics
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    (hcommit : RepresentationCommitSound.CommitAttachable
      (representation code hcode hseed) Paper.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (hclean : ∀ source : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces
        (simulator code hcode hseed).seedState source →
      (representation code hcode hseed).MapsCleanly
        Paper.GridLayout.slice source.1)
    (fibers : CanonicalFiberFamily
      (representation code hcode hseed) Paper.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (hmoves : FiniteEnvelopeMoves code hcode hseed) :
    CanonicalSimulationCertificate
      (representation code hcode hseed) Paper.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) := by
  have hM1 :=
    RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable
      (representation code hcode hseed) Paper.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) hcommit
  have hsound :=
    Paper.Simulation.representedImageSound_of_paperOneStepCommitSound
      (R5StarSemantics.decodedSeed code hcode hseed) hM1
  exact {
    image_sound := hsound
    terminal_sound := terminal_sound_of_openFrontier hsound
      (R5StarSemantics.openFrontier_of_finiteEnvelope code hcode hseed hmoves)
    clean := R5StarSemantics.clean_of_finite code hcode hseed hclean
    follows := Paper.Simulation.follows_of_paperOneStepCommitSound
      (R5StarSemantics.decodedSeed code hcode hseed) hM1
    fibers := fibers }

/-- The ledger construction before its certificate is packaged pointwise. -/
private def assembled
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    Σ' cert : CanonicalSimulationCertificate
        (representation code hcode hseed) Paper.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode),
      CanonicalReseedInvariant
        (representation code hcode hseed) Paper.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode) cert.fibers := by
  let orientationCertificate : R5StarOutgoingSource.PaperStatic.Certificate :=
    Classical.choose R5StarOrientationFinal.orientation
  have valid : R5StarOutgoingSource.PaperStatic.Valid orientationCertificate :=
    Classical.choose_spec R5StarOrientationFinal.orientation
  have residue : R5StarStaticContracts.InstalledCbp.ResidueAbsorption :=
    R5StarCbpInstalledContracts.residueAbsorption
  have headers : R5StarStaticContracts.InstalledCbp.HeaderClosures :=
    R5StarCbpInstalledContracts.headerClosures
  have authenticated := I2HeadlineLedger.joint_sender_material orientationCertificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
  have cleanRoots := R5StarCleanRoot.finite_clean_and_root_ownership orientationCertificate valid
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
    exact R5StarReceiverGeometry.first_decode_legality orientationCertificate valid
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
  have extension : RelativeExtension code hcode hseed := I2HeadlineLedger.relative_extension orientationCertificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  have hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := R5StarHseExtraction.hereditary_safe_extraction orientationCertificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
    extension cleanRoots commit
  have step : CertifiedSteps.Step (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := I2HeadlineLedger.colored_one_step orientationCertificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed extension hse
  have tower : CertifiedSteps.Tower (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) := R5StarTowerSites.coherent_tower cleanRoots
  let family := R5StarSemantics.canonical_of_certified_steps
    (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed)
    (seedLineage code hcode hseed) (fun certificate => certificate.typed) step hse tower
  have moves := I2HeadlineLedger.finite_envelope_move orientationCertificate valid
    R5StarRawCbpCorrect.source_prefix_correct R5StarCbpInstalledContracts.installedHeaderFacts R5StarCbpKeys.liveKeyTables headers
    residue R5StarLftCodebook.codebook R5StarTrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  exact ⟨certificateOfSemantics code hcode hseed
    commit clean family.1 moves, family.2⟩

attribute [local irreducible] assembled

/-- The canonical certificate for the exact installed simulator and decoder. -/
def certificate
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalSimulationCertificate
      (R5StarHistory.representation code hcode hseed) Paper.GridLayout.slice
      (R5StarHistory.simulator code hcode hseed) (code.system hcode) :=
  (assembled code hcode h1 hseed).1

/-- The actual fiber family stored in the installed certificate. -/
abbrev fibers
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalFiberFamily
      (R5StarHistory.representation code hcode hseed) Paper.GridLayout.slice
      (R5StarHistory.simulator code hcode hseed) (code.system hcode) :=
  (certificate code hcode h1 hseed).fibers

theorem certificate_fibers
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (certificate code hcode h1 hseed).fibers =
      fibers code hcode h1 hseed := rfl

/-- The hereditary interval invariant for this certificate's own fibers. -/
theorem reseedInvariant
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalReseedInvariant
      (R5StarHistory.representation code hcode hseed) Paper.GridLayout.slice
      (R5StarHistory.simulator code hcode hseed) (code.system hcode)
      (certificate code hcode h1 hseed).fibers :=
  (assembled code hcode h1 hseed).2

/-- The installed simulator is programmed on the fixed repaired platform. -/
theorem programmed
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    R5StarPlatform.platform.ProgramsAt 1
      (R5StarHistory.simulator code hcode hseed) := by
  unfold R5StarHistory.simulator R5StarConstruction.simulator
  exact (R5StarHistory.data code hcode hseed).programmed

/-- Pointwise packaging of the exposed certificate and its own invariant. -/
def pointwise
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalPointwiseSimulation R5StarPlatform.platform 1
      Paper.GridLayout.slice (code.packed hcode) :=
  CanonicalPointwiseSimulation.ofCertificate
    (simulator := R5StarHistory.simulator code hcode hseed)
    (R := R5StarHistory.representation code hcode hseed)
    (target := code.packed hcode)
    (programmed code hcode hseed)
    (certificate code hcode h1 hseed)
    (reseedInvariant code hcode h1 hseed)

/-- The scale is the installed geometric scale. -/
theorem pointwise_scale
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.scale =
      ReprR5.blockScale code.tiles.length := rfl

/-- The initialized system is definitionally the installed history system. -/
theorem pointwise_simulator
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator =
      R5StarHistory.simulator code hcode hseed := rfl

/-- The decoder is definitionally the installed history representation. -/
theorem pointwise_representation
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation =
      R5StarHistory.representation code hcode hseed := rfl

theorem pointwise_programmed
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    R5StarPlatform.platform.ProgramsAt 1
      (pointwise code hcode h1 hseed).pointwise.simulator :=
  (pointwise code hcode h1 hseed).pointwise.programmed

theorem pointwise_temperature
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.temperature = 1 := by
  change (R5StarHistory.simulator code hcode hseed).temperature = 1
  exact R5StarConstruction.simulator_temperature code hcode hseed 0 []

theorem pointwise_platform_stock
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.tileSet =
      R5StarPlatform.platform.tileSet := by
  change (R5StarHistory.simulator code hcode hseed).tileSet =
    R5StarPlatform.platform.tileSet
  exact (R5StarConstruction.simulator_stock code hcode hseed 0 []).trans
    R5StarPlatform.platform_stock.symm

theorem pointwise_platform_glue
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.glue =
      R5StarPlatform.platform.glue := by
  change (R5StarHistory.simulator code hcode hseed).glue =
    R5StarPlatform.platform.glue
  exact (R5StarConstruction.simulator_glue code hcode hseed 0 []).trans
    R5StarPlatform.platform_glue.symm

/-- The emitted seed has exactly the native physical manifest. -/
theorem pointwise_seed_raw
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.seed =
      let input := R5CodeBuilderSeedInput.ofSingleton code hseed
      (MacroSeedR5Valid.fullM R5SeedInventory.runtimeLabel
        code.tiles.length input.origin
        (input.mask hcode) (input.words hcode)).raw := by
  change (R5StarHistory.simulator code hcode hseed).seed = _
  exact R5StarConstruction.simulator_seed_raw code hcode hseed 0 []

theorem pointwise_seed_eq_native
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.seed =
      (R5TakeLastNative.ND code hcode hseed 0 []).simulator.seed := by
  change (R5StarHistory.simulator code hcode hseed).seed = _
  exact R5StarConstruction.simulator_seed_eq_native code hcode hseed 0 []

theorem pointwise_prime_layout
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation =
      (R5StarConstruction.layout code hcode hseed 0 []).toRepresentation := by
  change R5StarConstruction.representation code hcode hseed 0 [] = _
  exact R5StarConstruction.representation_eq code hcode hseed 0 []

/-- Read back every prime table and the unchanged positional reader. -/
theorem pointwise_prime_representation
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation =
      (R5CommitLegal.positionalLayout
        (ReprR5.centerOff code.tiles.length)
        (R5PrimeLayout.primeDecodeTables code hcode hseed).seedOf
        (R5PrimeLayout.primeDecodeTables code hcode hseed).sideOf
        (fun _ => R5SelectSites.siteCount code.tiles.length)
        (R5SelectSites.station code.tiles.length)
        (R5PrimeLayout.primeDecodeTables code hcode hseed).IsTake
        (R5PrimeLayout.primeDecodeTables code hcode hseed).IsPass
        (R5PrimeLayout.primeDecodeTables code hcode hseed).take_not_pass
        (R5SelectSites.cand code code.tiles.length)).toRepresentation := by
  change R5StarConstruction.representation code hcode hseed 0 [] = _
  rw [R5StarConstruction.representation_eq code hcode hseed 0 [],
    R5StarConstruction.layout_eq_positional code hcode hseed 0 []]

theorem pointwise_rangeIn
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation.RangeIn
      (code.system hcode).tileSet := by
  change (R5StarHistory.representation code hcode hseed).RangeIn
    (code.system hcode).tileSet
  exact R5StarConstruction.rangeIn code hcode hseed 0 []

/-- The exposed basis also supplies the existing canonical-code interface. -/
theorem certified :
    CanonicalCodeCertified R5StarPlatform.platform Paper.GridLayout.slice := by
  intro code hcode admissible
  obtain ⟨h1, hseed⟩ := admissible
  exact ⟨pointwise code hcode h1 hseed,
    pointwise_rangeIn code hcode h1 hseed⟩

/-- The unchanged I2 conclusion, derived from this installed basis. -/
theorem i2 :
    PointwiseUniversalAt R5StarPlatform.platform 1 Paper.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  R5StarSemantics.pointwise_of_certified certified

#print axioms certificateOfSemantics
#print axioms assembled
#print axioms certificate
#print axioms fibers
#print axioms certificate_fibers
#print axioms reseedInvariant
#print axioms programmed
#print axioms pointwise
#print axioms pointwise_scale
#print axioms pointwise_simulator
#print axioms pointwise_representation
#print axioms pointwise_programmed
#print axioms pointwise_temperature
#print axioms pointwise_platform_stock
#print axioms pointwise_platform_glue
#print axioms pointwise_seed_raw
#print axioms pointwise_seed_eq_native
#print axioms pointwise_prime_layout
#print axioms pointwise_prime_representation
#print axioms pointwise_rangeIn
#print axioms certified
#print axioms i2

#check @certificate
#check @fibers
#check @reseedInvariant
#check @pointwise
#check @pointwise_representation
#check @certified
#check @i2

end
end Tile.Section4.Round3.R5StarCanonicalCertificate
