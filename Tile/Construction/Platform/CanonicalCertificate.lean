/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Platform.PointwiseUniversalReduction
import Tile.Construction.Orientation.Certificate

/-!
# The installed R5Star canonical certificate

The certificate and its reseeding invariant share the same canonical fiber
family. The installed simulator and prime representation are retained
definitionally, and the pointwise package exposes their physical readbacks.
-/

set_option autoImplicit false

namespace Tile.Construction.Platform.CanonicalCertificate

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
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The certificate constructor used by the installed semantic assembly.
Its fiber projection is definitionally the supplied family. -/
private def certificateOfSemantics
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    (hcommit : RepresentationCommitSound.CommitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (hclean : ∀ source : (simulator code hcode hseed).State,
      (simulator code hcode hseed).FiniteProduces
        (simulator code hcode hseed).seedState source →
      (representation code hcode hseed).MapsCleanly
        Tile.Construction.Encoding.GridLayout.slice source.1)
    (fibers : CanonicalFiberFamily
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (hmoves : FiniteEnvelopeMoves code hcode hseed) :
    CanonicalSimulationCertificate
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) := by
  have hM1 :=
    RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode) hcommit
  have hsound :=
    Tile.Simulation.Simulation.representedImageSound_of_paperOneStepCommitSound
      (Tile.Construction.Platform.Semantics.decodedSeed code hcode hseed) hM1
  exact {
    image_sound := hsound
    terminal_sound := terminal_sound_of_openFrontier hsound
      (Tile.Construction.Platform.Semantics.openFrontier_of_finiteEnvelope code hcode hseed hmoves)
    clean := Tile.Construction.Platform.Semantics.clean_of_finite code hcode hseed hclean
    follows := Tile.Simulation.Simulation.follows_of_paperOneStepCommitSound
      (Tile.Construction.Platform.Semantics.decodedSeed code hcode hseed) hM1
    fibers := fibers }

/-- The ledger construction before its certificate is packaged pointwise. -/
private def assembled
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    Σ' cert : CanonicalSimulationCertificate
        (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode),
      CanonicalReseedInvariant
        (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed) (code.system hcode) cert.fibers := by
  let orientationCertificate :
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate :=
    Classical.choose Tile.Construction.Orientation.Certificate.orientation
  have valid : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid
      orientationCertificate :=
    Classical.choose_spec Tile.Construction.Orientation.Certificate.orientation
  have residue : Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption :=
    Tile.Construction.Passes.Cbp.InstalledContracts.residueAbsorption
  have headers : Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures :=
    Tile.Construction.Passes.Cbp.InstalledContracts.headerClosures
  have authenticated := Tile.Construction.Platform.PointwiseUniversalReduction.joint_sender_material
      orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
  have cleanRoots := Tile.Construction.Invariant.CleanRoot.finite_clean_and_root_ownership
      orientationCertificate valid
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
    exact Tile.Construction.Transport.ReceiverGeometry.first_decode_legality orientationCertificate
        valid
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
  have extension : RelativeExtension code hcode hseed :=
      Tile.Construction.Platform.PointwiseUniversalReduction.relative_extension
      orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  have hse : CertifiedSteps.HSE (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) :=
          Tile.Construction.Tower.HseExtraction.hereditary_safe_extraction orientationCertificate
          valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    extension cleanRoots commit
  have step : CertifiedSteps.Step (LineageCertificate code hcode hseed)
      (@LineageEmb code hcode hseed) :=
          Tile.Construction.Platform.PointwiseUniversalReduction.colored_one_step
          orientationCertificate valid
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
  have moves := Tile.Construction.Platform.PointwiseUniversalReduction.finite_envelope_move
      orientationCertificate valid
    Tile.Construction.Passes.Cbp.RawCbpCorrect.source_prefix_correct
        Tile.Construction.Passes.Cbp.InstalledContracts.installedHeaderFacts
        Tile.Construction.Passes.Cbp.Keys.liveKeyTables headers
    residue Tile.Construction.Passes.Lift.LftCodebook.codebook
        Tile.Construction.Travel.TrvCodebook.codebook code hcode h1 hseed
    authenticated cleanRoots commit
  exact ⟨certificateOfSemantics code hcode hseed
    commit clean family.1 moves, family.2⟩

attribute [local irreducible] assembled

/-- The canonical certificate for the exact installed simulator and decoder. -/
def certificate
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalSimulationCertificate
      (Tile.Construction.Tower.History.representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
      (Tile.Construction.Tower.History.simulator code hcode hseed) (code.system hcode) :=
  (assembled code hcode h1 hseed).1

/-- The actual fiber family stored in the installed certificate. -/
abbrev fibers
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalFiberFamily
      (Tile.Construction.Tower.History.representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
      (Tile.Construction.Tower.History.simulator code hcode hseed) (code.system hcode) :=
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
      (Tile.Construction.Tower.History.representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
      (Tile.Construction.Tower.History.simulator code hcode hseed) (code.system hcode)
      (certificate code hcode h1 hseed).fibers :=
  (assembled code hcode h1 hseed).2

/-- The installed simulator is programmed on the fixed repaired platform. -/
theorem programmed
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    Tile.Construction.Platform.Platform.platform.ProgramsAt 1
      (Tile.Construction.Tower.History.simulator code hcode hseed) := by
  unfold Tile.Construction.Tower.History.simulator Tile.Construction.Platform.Construction.simulator
  exact (Tile.Construction.Tower.History.data code hcode hseed).programmed

/-- Pointwise packaging of the exposed certificate and its own invariant. -/
def pointwise
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    CanonicalPointwiseSimulation Tile.Construction.Platform.Platform.platform 1
      Tile.Construction.Encoding.GridLayout.slice (code.packed hcode) :=
  CanonicalPointwiseSimulation.ofCertificate
    (simulator := Tile.Construction.Tower.History.simulator code hcode hseed)
    (R := Tile.Construction.Tower.History.representation code hcode hseed)
    (target := code.packed hcode)
    (programmed code hcode hseed)
    (certificate code hcode h1 hseed)
    (reseedInvariant code hcode h1 hseed)

/-- The scale is the installed geometric scale. -/
theorem pointwise_scale
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.scale =
      Tile.Construction.Model.Repr.blockScale code.tiles.length :=
  CanonicalPointwiseSimulation.ofCertificate_scale (target := code.packed hcode)
    (programmed code hcode hseed)
    (certificate code hcode h1 hseed) (reseedInvariant code hcode h1 hseed)

/-- The initialized system is definitionally the installed history system. -/
theorem pointwise_simulator
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator =
      Tile.Construction.Tower.History.simulator code hcode hseed :=
  CanonicalPointwiseSimulation.ofCertificate_simulator (target := code.packed hcode)
    (programmed code hcode hseed)
    (certificate code hcode h1 hseed) (reseedInvariant code hcode h1 hseed)

/-- The decoder is definitionally the installed history representation. -/
theorem pointwise_representation
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation =
      Tile.Construction.Tower.History.representation code hcode hseed :=
  CanonicalPointwiseSimulation.ofCertificate_representation (target := code.packed hcode)
    (programmed code hcode hseed)
    (certificate code hcode h1 hseed) (reseedInvariant code hcode h1 hseed)

theorem pointwise_programmed
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    Tile.Construction.Platform.Platform.platform.ProgramsAt 1
      (pointwise code hcode h1 hseed).pointwise.simulator :=
  (pointwise code hcode h1 hseed).pointwise.programmed

theorem pointwise_temperature
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.temperature = 1 := by
  change (Tile.Construction.Tower.History.simulator code hcode hseed).temperature = 1
  exact Tile.Construction.Platform.Construction.simulator_temperature code hcode hseed 0 []

theorem pointwise_platform_stock
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.tileSet =
      Tile.Construction.Platform.Platform.platform.tileSet := by
  change (Tile.Construction.Tower.History.simulator code hcode hseed).tileSet =
    Tile.Construction.Platform.Platform.platform.tileSet
  exact (Tile.Construction.Platform.Construction.simulator_stock code hcode hseed 0 []).trans
    Tile.Construction.Platform.Platform.platform_stock.symm

theorem pointwise_platform_glue
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.glue =
      Tile.Construction.Platform.Platform.platform.glue := by
  change (Tile.Construction.Tower.History.simulator code hcode hseed).glue =
    Tile.Construction.Platform.Platform.platform.glue
  exact (Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []).trans
    Tile.Construction.Platform.Platform.platform_glue.symm

/-- The emitted seed has exactly the native physical manifest. -/
theorem pointwise_seed_raw
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.seed =
      let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
      (Tile.Construction.Seed.MacroSeedValid.fullM Tile.Construction.Seed.Inventory.runtimeLabel
        code.tiles.length input.origin
        (input.mask hcode) (input.words hcode)).raw := by
  change (Tile.Construction.Tower.History.simulator code hcode hseed).seed = _
  exact Tile.Construction.Platform.Construction.simulator_seed_raw code hcode hseed 0 []

theorem pointwise_seed_eq_native
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.simulator.seed =
      (Tile.Construction.Take.LastNative.ND code hcode hseed 0 []).simulator.seed := by
  change (Tile.Construction.Tower.History.simulator code hcode hseed).seed = _
  exact Tile.Construction.Platform.Construction.simulator_seed_eq_native code hcode hseed 0 []

theorem pointwise_prime_layout
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation := by
  change Tile.Construction.Platform.Construction.representation code hcode hseed 0 [] = _
  exact Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []

/-- Read back every prime table and the unchanged positional reader. -/
theorem pointwise_prime_representation
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation =
      (Tile.Construction.Native.CommitLegal.positionalLayout
        (Tile.Construction.Model.Repr.centerOff code.tiles.length)
        (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).seedOf
        (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).sideOf
        (fun _ => Tile.Construction.Select.Sites.siteCount code.tiles.length)
        (Tile.Construction.Select.Sites.station code.tiles.length)
        (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).IsTake
        (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).IsPass
        (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).take_not_pass
        (Tile.Construction.Select.Sites.cand code code.tiles.length)).toRepresentation := by
  change Tile.Construction.Platform.Construction.representation code hcode hseed 0 [] = _
  rw [Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 [],
    Tile.Construction.Platform.Construction.layout_eq_positional code hcode hseed 0 []]

theorem pointwise_rangeIn
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (h1 : code.temperature = 1) (hseed : code.seed.length = 1) :
    (pointwise code hcode h1 hseed).pointwise.representation.RangeIn
      (code.system hcode).tileSet := by
  change (Tile.Construction.Tower.History.representation code hcode hseed).RangeIn
    (code.system hcode).tileSet
  exact Tile.Construction.Platform.Construction.rangeIn code hcode hseed 0 []

/-- The exposed basis also supplies the existing canonical-code interface. -/
theorem certified :
    CanonicalCodeCertified Tile.Construction.Platform.Platform.platform
        Tile.Construction.Encoding.GridLayout.slice := by
  intro code hcode admissible
  obtain ⟨h1, hseed⟩ := admissible
  exact ⟨pointwise code hcode h1 hseed,
    pointwise_rangeIn code hcode h1 hseed⟩

/-- The unchanged I2 conclusion, derived from this installed basis. -/
theorem i2 :
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      FiniteSeedTemperatureOneATAM.{u} :=
  Tile.Construction.Platform.Semantics.pointwise_of_certified certified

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
end Tile.Construction.Platform.CanonicalCertificate
