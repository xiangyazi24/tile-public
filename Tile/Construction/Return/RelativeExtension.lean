/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.ChainRegistration
import Tile.Construction.Chain.ProbeRegistration
import Tile.Construction.Probe.Registration
import Tile.Construction.Reset.Registration
import Tile.Construction.Race.ApexClaimRegistration
import Tile.Construction.Return.RetRegistration
import Tile.Construction.Return.CdRegistration
import Tile.Construction.Select.CdSelectRawRegistration
import Tile.Construction.Select.ReturnRegistration
import Tile.Construction.Select.ReturnDispatchRegistration
import Tile.Construction.Return.OrderedMerge
import Tile.Construction.Return.EntryRecipeCover
import Tile.Construction.Passes.Delay.HandoffEntry

/-! the source analysis §7: given-certificate relative extension from frozen finite birth.

Along any relative production `G => X`, the ordered merge
(`orderedMergeHistory`) gives an actual seed history `J` of `X` exactly that
keeps every old event with its placement and the old order; the records of
`J` are built on it from `FrozenFiniteBirth` (`recordsOnOrderedHistory`), with
the source embedding of the given certificate. `FrozenFiniteBirth` is the only
premise beyond the clean/root ownership that packs the roots. -/
set_option autoImplicit false
namespace Tile.Construction.Return.RelativeExtension
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.FrozenBirthContract
open Tile.Construction.Tower.RecordsOnOrderedHistory Tile.Construction.Return.OrderedMerge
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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every original receiver-parent role admits the actual next birth.
The actual bounded source index selects all internal and terminal cases;
no future registration or completed-receiver hypothesis is assumed. -/
theorem raw_receiver_admitted
    {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    (raw : RawSkeleton history) {n : Nat} (T : Tile.Construction.Tower.BirthChain.Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
    (source : (Tile.Construction.Tower.BirthStep.prevOf T child atRank parent earlier).source =
      .receiver context role) :
    Tile.Construction.Select.SeamLifts.Admitted raw child
        (Tile.Construction.Tower.BirthStep.prevOf T child atRank) := by
  cases role with
  | q6 column index =>
      exact Tile.Construction.Prefix.ChainRegistration.raw_q6_admitted raw T child atRank
        parent earlier parentRef context column index source
  | chain index =>
      exact Tile.Construction.Chain.ProbeRegistration.raw_chain_any_admitted raw T child atRank
        parent earlier parentRef context index source
  | probe row index =>
      exact Tile.Construction.Probe.Registration.raw_probe_admitted raw T child atRank
        parent earlier parentRef context row index source
  | reset row index =>
      exact Tile.Construction.Reset.Registration.raw_reset_admitted raw T child atRank
        parent earlier parentRef context row index source
  | apex index =>
      exact Tile.Construction.Race.ApexClaimRegistration.raw_apex_admitted raw T child atRank
        parent earlier parentRef context index source
  | claim =>
      exact Tile.Construction.Race.ApexClaimRegistration.raw_claim_admitted raw T child atRank
        parent earlier parentRef context source
  | ret index =>
      exact Tile.Construction.Return.RetRegistration.raw_ret_admitted raw T child atRank
        parent earlier parentRef context index source
  | cd index =>
      by_cases next : index.val + 1 < (context.cdMoves hcode hseed).length
      · exact Tile.Construction.Return.CdRegistration.raw_cd_admitted raw T child atRank
          parent earlier parentRef context index next source
      · have last : index.val + 1 = (context.cdMoves hcode hseed).length := by
          have bound := index.isLt
          omega
        exact Tile.Construction.Select.CdSelectRawRegistration.raw_cd_select_admitted raw T child
            atRank
          parent earlier parentRef context index source last

/-- Every original SELECT-return parent admits the actual next birth.
The terminal body head starts the original dispatch; all other body and
extra cells use the unchanged return successor. -/
theorem raw_select_return_admitted
    {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    (raw : RawSkeleton history) {n : Nat} (T : Tile.Construction.Tower.BirthChain.Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (role : SelectReturnRole) (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (source : (Tile.Construction.Tower.BirthStep.prevOf T child atRank parent earlier).source =
      .selectReturn role choice) :
    Tile.Construction.Select.SeamLifts.Admitted raw child
        (Tile.Construction.Tower.BirthStep.prevOf T child atRank) := by
  by_cases terminal : role.extra = false ∧ role.index.val + 1 = role.moves.length
  · exact Tile.Construction.Select.ReturnDispatchRegistration.select_return_dispatch_admitted
      raw n T child atRank parent earlier parentRef role choice source terminal.1 terminal.2
  · exact Tile.Construction.Select.ReturnRegistration.raw_select_return_admitted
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

/-- Joint sender/material authentication, conditional only on the
remaining original source-registration producer. -/
theorem birthAuthentication_of_sourceRegistration
    (hsrc : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed) :
    BirthAuthentication code hcode hseed :=
  Tile.Construction.Passes.Cbp.MaterialStep.birthAuthentication_of hsrc
    (Tile.Construction.Return.EntryRecipeCover.entryRecipeCover code hcode hseed)
    (Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed)

/-- Frozen finite birth with the original clean/root parameter and only
source registration still supplied by the caller. -/
theorem frozenFiniteBirth_of_sourceRegistration
    (hsrc : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    FrozenFiniteBirth code hcode hseed clean :=
  Tile.Construction.Passes.Cbp.MaterialStep.frozenFiniteBirth_of' hsrc
    (Tile.Construction.Return.EntryRecipeCover.entryRecipeCover code hcode hseed)
    (Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed) clean

/-- Relative extension of the original records and unchanged simulator. -/
theorem relativeExtension_of_sourceRegistration
    (hsrc : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) : RelativeExtension code hcode hseed :=
  relativeExtension_of_frozenBirth clean (frozenFiniteBirth_of_sourceRegistration hsrc clean)

/-- Exact original joint_sender_material conclusion. The explicit
remaining hypothesis is the original SourceRegistration, for each code. -/
theorem joint_sender_material_of_sourceRegistration
    (hsrc : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (hseed : code.seed.length = 1), Tile.Construction.Tower.BirthStep.SourceRegistration code
          hcode hseed) :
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
  fun _ _ _ _ _ _ _ _ _ code hcode _ hseed =>
    birthAuthentication_of_sourceRegistration (hsrc code hcode hseed)

/-- Exact original relative_extension conclusion, preserving its existing
certificate, authentication, clean and attachability binders. -/
theorem relative_extension_of_sourceRegistration
    (hsrc : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (hseed : code.seed.length = 1), Tile.Construction.Tower.BirthStep.SourceRegistration code
          hcode hseed) :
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
  fun _ _ _ _ _ _ _ _ _ code hcode _ hseed _ clean _ =>
    relativeExtension_of_sourceRegistration (hsrc code hcode hseed) clean

end

#check raw_receiver_admitted
#print axioms raw_receiver_admitted
#check raw_select_return_admitted
#print axioms raw_select_return_admitted
#print axioms relativeExtension_of_frozenBirth
#check Tile.Construction.Return.EntryRecipeCover.entryRecipeCover
#check birthAuthentication_of_sourceRegistration
#check frozenFiniteBirth_of_sourceRegistration
#check relativeExtension_of_sourceRegistration
#check joint_sender_material_of_sourceRegistration
#check relative_extension_of_sourceRegistration
#print axioms birthAuthentication_of_sourceRegistration
#print axioms frozenFiniteBirth_of_sourceRegistration
#print axioms relativeExtension_of_sourceRegistration
#print axioms joint_sender_material_of_sourceRegistration
#print axioms relative_extension_of_sourceRegistration

end Tile.Construction.Return.RelativeExtension
