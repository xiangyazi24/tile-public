/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6ChainRegistration
import Tile.Section4.Round3.R5StarChainProbeRegistration
import Tile.Section4.Round3.R5StarProbeRegistration
import Tile.Section4.Round3.R5StarResetRegistration
import Tile.Section4.Round3.R5StarApexClaimRegistration
import Tile.Section4.Round3.R5StarRetRegistration
import Tile.Section4.Round3.R5StarCdRegistration
import Tile.Section4.Round3.R5StarCdSelectRawRegistration
import Tile.Section4.Round3.R5StarSelectReturnRegistration
import Tile.Section4.Round3.R5StarSelectReturnDispatchRegistration
import Tile.Section4.Round3.R5StarOrderedMerge
import Tile.Section4.Round3.R5StarEntryRecipeCover
import Tile.Section4.Round3.R5StarDelayHandoffEntry

/-! the source analysis §7: given-certificate relative extension from frozen finite birth.

Along any relative production `G => X`, the ordered merge
(`orderedMergeHistory`) gives an actual seed history `J` of `X` exactly that
keeps every old event with its placement and the old order; the records of
`J` are built on it from `FrozenFiniteBirth` (`recordsOnOrderedHistory`), with
the source embedding of the given certificate. `FrozenFiniteBirth` is the only
premise beyond the clean/root ownership that packs the roots. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarRelativeExtension
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarFrozenBirthContract
open R5StarRecordsOnOrderedHistory R5StarOrderedMerge
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every original receiver-parent role admits the actual next birth.
The actual bounded source index selects all internal and terminal cases;
no future registration or completed-receiver hypothesis is assumed. -/
theorem raw_receiver_admitted
    {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    (raw : RawSkeleton history) {n : Nat} (T : R5StarBirthChain.Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
    (source : (R5StarBirthStep.prevOf T child atRank parent earlier).source =
      .receiver context role) :
    R5StarSeamLifts.Admitted raw child (R5StarBirthStep.prevOf T child atRank) := by
  cases role with
  | q6 column index =>
      exact R5StarQ6ChainRegistration.raw_q6_admitted raw T child atRank
        parent earlier parentRef context column index source
  | chain index =>
      exact R5StarChainProbeRegistration.raw_chain_any_admitted raw T child atRank
        parent earlier parentRef context index source
  | probe row index =>
      exact R5StarProbeRegistration.raw_probe_admitted raw T child atRank
        parent earlier parentRef context row index source
  | reset row index =>
      exact R5StarResetRegistration.raw_reset_admitted raw T child atRank
        parent earlier parentRef context row index source
  | apex index =>
      exact R5StarApexClaimRegistration.raw_apex_admitted raw T child atRank
        parent earlier parentRef context index source
  | claim =>
      exact R5StarApexClaimRegistration.raw_claim_admitted raw T child atRank
        parent earlier parentRef context source
  | ret index =>
      exact R5StarRetRegistration.raw_ret_admitted raw T child atRank
        parent earlier parentRef context index source
  | cd index =>
      by_cases next : index.val + 1 < (context.cdMoves hcode hseed).length
      · exact R5StarCdRegistration.raw_cd_admitted raw T child atRank
          parent earlier parentRef context index next source
      · have last : index.val + 1 = (context.cdMoves hcode hseed).length := by
          have bound := index.isLt
          omega
        exact R5StarCdSelectRawRegistration.raw_cd_select_admitted raw T child atRank
          parent earlier parentRef context index source last

/-- Every original SELECT-return parent admits the actual next birth.
The terminal body head starts the original dispatch; all other body and
extra cells use the unchanged return successor. -/
theorem raw_select_return_admitted
    {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    (raw : RawSkeleton history) {n : Nat} (T : R5StarBirthChain.Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (role : SelectReturnRole) (choice : R5StarOutgoingSource.EntryRef)
    (source : (R5StarBirthStep.prevOf T child atRank parent earlier).source =
      .selectReturn role choice) :
    R5StarSeamLifts.Admitted raw child (R5StarBirthStep.prevOf T child atRank) := by
  by_cases terminal : role.extra = false ∧ role.index.val + 1 = role.moves.length
  · exact R5StarSelectReturnDispatchRegistration.select_return_dispatch_admitted
      raw n T child atRank parent earlier parentRef role choice source terminal.1 terminal.2
  · exact R5StarSelectReturnRegistration.raw_select_return_admitted
      raw T child atRank parent earlier parentRef role choice source terminal

/-- the source analysis §7: `RelativeExtension` from `FrozenFiniteBirth`. -/
theorem relativeExtension_of_frozenBirth (clean : CleanAndRootOwnership code hcode hseed)
    (birth : FrozenFiniteBirth code hcode hseed clean) : RelativeExtension code hcode hseed := by
  intro G X c rel
  obtain ⟨J,h,io,hrank,hnode,horder⟩ := orderedMergeHistory c.history rel
  obtain ⟨raw,anc,mat,e,-⟩ := recordsOnOrderedHistory clean birth c J h io hrank hnode horder
  exact ⟨packSource clean J raw anc mat,⟨e⟩⟩


/-! The concrete entry cover and actual handoff entry theorem discharge
both material inputs. SourceRegistration remains the sole registration
hypothesis in these original joint-authentication and extension exports. -/

/-- Every original material step is supplied by actual earlier recipe
writers and the source-specific entry classification. -/
theorem materialStep : R5StarBirthStep.MaterialStep code hcode hseed :=
  R5StarMaterialStep.materialStep_of
    (R5StarEntryRecipeCover.entryRecipeCover code hcode hseed)
    (R5StarDelayHandoffEntry.handoffEntry code hcode hseed)

/-- Joint sender/material authentication, conditional only on the
remaining original source-registration producer. -/
theorem birthAuthentication_of_sourceRegistration
    (hsrc : R5StarBirthStep.SourceRegistration code hcode hseed) :
    BirthAuthentication code hcode hseed :=
  R5StarMaterialStep.birthAuthentication_of hsrc
    (R5StarEntryRecipeCover.entryRecipeCover code hcode hseed)
    (R5StarDelayHandoffEntry.handoffEntry code hcode hseed)

/-- Frozen finite birth with the original clean/root parameter and only
source registration still supplied by the caller. -/
theorem frozenFiniteBirth_of_sourceRegistration
    (hsrc : R5StarBirthStep.SourceRegistration code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    FrozenFiniteBirth code hcode hseed clean :=
  R5StarMaterialStep.frozenFiniteBirth_of' hsrc
    (R5StarEntryRecipeCover.entryRecipeCover code hcode hseed)
    (R5StarDelayHandoffEntry.handoffEntry code hcode hseed) clean

/-- Relative extension of the original records and unchanged simulator. -/
theorem relativeExtension_of_sourceRegistration
    (hsrc : R5StarBirthStep.SourceRegistration code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) : RelativeExtension code hcode hseed :=
  relativeExtension_of_frozenBirth clean (frozenFiniteBirth_of_sourceRegistration hsrc clean)

/-- Exact original joint_sender_material conclusion. The explicit
remaining hypothesis is the original SourceRegistration, for each code. -/
theorem joint_sender_material_of_sourceRegistration
    (hsrc : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (hseed : code.seed.length = 1), R5StarBirthStep.SourceRegistration code hcode hseed) :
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
  fun _ _ _ _ _ _ _ _ _ code hcode _ hseed =>
    birthAuthentication_of_sourceRegistration (hsrc code hcode hseed)

/-- Exact original relative_extension conclusion, preserving its existing
certificate, authentication, clean and attachability binders. -/
theorem relative_extension_of_sourceRegistration
    (hsrc : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (hseed : code.seed.length = 1), R5StarBirthStep.SourceRegistration code hcode hseed) :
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
  fun _ _ _ _ _ _ _ _ _ code hcode _ hseed _ clean _ =>
    relativeExtension_of_sourceRegistration (hsrc code hcode hseed) clean

end

#check raw_receiver_admitted
#print axioms raw_receiver_admitted
#check raw_select_return_admitted
#print axioms raw_select_return_admitted
#print axioms relativeExtension_of_frozenBirth
#check R5StarEntryRecipeCover.entryRecipeCover
#check materialStep
#check birthAuthentication_of_sourceRegistration
#check frozenFiniteBirth_of_sourceRegistration
#check relativeExtension_of_sourceRegistration
#check joint_sender_material_of_sourceRegistration
#check relative_extension_of_sourceRegistration
#print axioms materialStep
#print axioms birthAuthentication_of_sourceRegistration
#print axioms frozenFiniteBirth_of_sourceRegistration
#print axioms relativeExtension_of_sourceRegistration
#print axioms joint_sender_material_of_sourceRegistration
#print axioms relative_extension_of_sourceRegistration

end Tile.Section4.Round3.R5StarRelativeExtension
