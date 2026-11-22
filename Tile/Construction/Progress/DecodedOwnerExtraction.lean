/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.CaseNoHead
import Tile.Construction.Tower.HseExtraction
import Tile.Simulation.RepresentationCommitSound

/-! # M4 §2.1: the decoded-owner extraction (`DecodedOwnerExtraction`)

`docs/r5-m4-proof.md` §2.1 line 101 and `docs/r5-m3-tower-limit-proof.md` §3
(HSE S6–S7). Fix an actual finite history of `X` with authenticated records and
materials. `CleanAndRootOwnership` gives it root ownership, so it is a source
certificate `cX` of `X`. Keep the occurrences whose record owner is decoded in
`X`; they form the kept history `H` (closed under raw parents), which carries
the strictly reindexed certificate of `cX` (`Tile.Construction.Tower.HseKeptAncestry`,
`Tile.Construction.Tower.HseKeptMaterials`). Every block decoded in `X` keeps its whole exact
witness in `H`, so `H` represents the image of `X`, and every `H` owner is
decoded: a lineage certificate over any target state `alpha` whose raw assembly
is that image.

Such an `alpha` exists and is producible: `CommitAttachable` gives the paper
one-step commit soundness of the representation, and with the decoded seed
(`Tile.Construction.Platform.Semantics.decodedSeed`) represented-image soundness for every
producible simulator state.

The four extraction clauses (`Tile.Construction.Progress.CaseNoHead.Extracts`) are then: `alpha` is
the image of `X`; `H ⊆ X`; the native seed lies in `H`; an occurrence of `X`
whose node is absent from `H` was not kept, so its owner is undecoded.

No `RelativeExtension` is used (contrast `Tile.Construction.Tower.HseExtraction.hse_of`): the
given finite history is itself the source certificate. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.DecodedOwnerExtraction
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.KeptHistory
open Tile.Construction.Tower.HseKeep
open Tile.Construction.Tower.HseKeptAncestry Tile.Construction.Tower.HseKeptMaterials
open Tile.Construction.Tower.HseExtraction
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

/-- The source certificate of an authenticated finite history; its decoder
roots come from `CleanAndRootOwnership`. -/
def finiteCertificate (clean : CleanAndRootOwnership code hcode hseed)
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry) :
    SourceCertificate code hcode hseed st where
  history := SourceHistory.finite placements run
  raw := raw
  ancestry := ancestry
  materials := materials
  roots := (clean st _ raw ancestry materials).1

/-- The represented image of a producible simulator state is the raw
assembly of a producible target state (decoded seed plus commit soundness). -/
theorem image_state (commit : RepresentationCommitSound.CommitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st) :
    ∃ alpha : (code.system hcode).State, (code.system hcode).Producible alpha ∧
      alpha.1 = (representation code hcode hseed).represented
          Tile.Construction.Encoding.GridLayout.slice st.1 :=
  Tile.Simulation.Simulation.representedImageSound_of_paperOneStepCommitSound
    (Tile.Construction.Platform.Semantics.decodedSeed code hcode hseed)
    (RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable _ _ _ _ commit)
    st hst

/-- **`DecodedOwnerExtraction`** from the field premises `CleanAndRootOwnership`
and `CommitAttachable`: the kept history of the decoded-owner occurrences. -/
theorem decodedOwnerExtraction_of (clean : CleanAndRootOwnership code hcode hseed)
    (commit : RepresentationCommitSound.CommitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode)) :
    Tile.Construction.Progress.CaseNoHead.DecodedOwnerExtraction code hcode hseed := by
  intro st placements run raw ancestry materials y _ _ _ _ e u _
  let cX := finiteCertificate clean ancestry materials
  let K := keptHistory cX.history cX.raw (Keep cX) (parentClosed cX)
  obtain ⟨alpha,-,halpha⟩ := image_state commit st (SourceHistory.finite placements run).producible
  refine ⟨K.state,alpha,lineageH cX K clean halpha.symm,halpha,K.state_le,
    fun p τ h => seed_sub K.hist.producible h,?_⟩
  intro o ho
  cases hown : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1
      (ancestry.registration o).source.owner with
  | none => rfl
  | some t =>
    exfalso
    have hk : Keep cX o := ⟨t,hown⟩
    apply ho
    have hn := K.hist.nodeAtFinal (K.occ o hk)
    have hp : K.hist.placement (K.occ o hk) = (SourceHistory.finite placements run).placement o :=
      K.occ_placement o hk
    rw [hp] at hn
    exact hn

#print axioms finiteCertificate
#print axioms image_state
#print axioms decodedOwnerExtraction_of

end
end Tile.Construction.Progress.DecodedOwnerExtraction
