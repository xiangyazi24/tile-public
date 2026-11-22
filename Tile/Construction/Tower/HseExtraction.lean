/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.HseKeptMaterials
import Tile.Construction.Platform.Semantics
import Tile.Construction.Platform.StaticContracts
import Tile.Construction.Passes.Cbp.RawCbp
import Tile.Construction.Passes.Lift.LftCodebook
import Tile.Construction.Travel.RouteOK
import Tile.Construction.Passes.Cbp.InstalledContracts

/-! Hereditary safe extraction (`docs/r5-m3-tower-limit-proof.md` §3, HSE).

Given a lineage certificate `c` of `G` over `alpha`, a target production
`alpha → beta`, and a physical production `G → X` with `X` representing
`beta`: extend `c` to a source certificate `cX` of `X` with an embedding
`e : c → cX` (`RelativeExtension`). Keep the occurrences of `cX` whose owner
is decoded in `X`. They form the kept history `H` (closed under raw parents),
which carries the strictly reindexed certificate of `cX`; its decoder roots
come from `CleanAndRootOwnership`. Every block decoded in `X` keeps its whole
exact witness in `H`, so `H` represents `beta` and every `H` owner is decoded.
`G ⊆ H ⊆ X`, so both productions hold. The embedding `c → cH` is the direct
composite: occurrences `o ↦ K.occ (e.occurrence o)`, rank map `rk ∘ f`, and
every transport relation composed from `e`'s and the strict-reindex relation.
No embedding `cX → cH` is used (that one is false in general). -/
set_option autoImplicit false
namespace Tile.Construction.Tower.HseExtraction
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex
open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex
open Tile.Construction.Tower.RecipeReindex Tile.Construction.Tower.HseKeep
open Tile.Construction.Tower.HseKeptAncestry Tile.Construction.Tower.HseKeptMaterials
open Tile.Construction.Tower.LineageTransport Tile.Construction.Platform.Semantics SourceMaterial
open Classical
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

/-- The native seed lies in every producible state. -/
theorem seed_sub {S : (simulator code hcode hseed).State}
    (h : (simulator code hcode hseed).Producible S) {p : Position 3}
    {t : TileType 3 (GluePort String)} (hs : (simulator code hcode hseed).seed p = some t) :
    S.1 p = some t := by
  have hseed0 : ((simulator code hcode hseed).seedState).1 p = some t := by
    rw [seedState_raw]
    exact hs
  exact System.Produces.isSubconfiguration _ h p t hseed0

section Kept
variable {X : (simulator code hcode hseed).State} (cX : SourceCertificate code hcode hseed X)
  (K : KeptHistory cX.history (Keep cX))

/-- Every block decoded in `X` is decoded identically in the kept state. -/
theorem represented_kept :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        K.state.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          X.1 := by
  funext q
  cases hq : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice X.1 q with
  | none =>
    cases hH : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice K.state.1 q with
    | none => rfl
    | some t =>
      have hX := Representation.represented_mono (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice K.state_le q t hH
      rw [hq] at hX
      cases hX
  | some t =>
    have hdec := hq
    rw [represented_eq_decode] at hdec
    obtain ⟨w⟩ := ExactDecoderWitness.nonempty_of_decode hdec
    have keep : ∀ cell ∈ w.cells, ∀ τ,
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) X.1
            (Tile.Construction.Encoding.GridLayout.slice.embed q) cell = some τ →
          Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) K.state.1
            (Tile.Construction.Encoding.GridLayout.slice.embed q) cell = some τ := by
      intro cell hcell τ hτ
      rw [Blocks.extract_apply] at hτ ⊢
      rcases seed_or_occurrence cX.history hτ with hs | ⟨o,hpos,htile⟩
      · exact seed_sub K.hist.producible hs
      · have ho : Keep cX o := by
          change Dec X (cX.ancestry.registration o).source.owner
          rw [(cX.roots q t w).2 o ⟨cell,hcell,hpos⟩]
          exact ⟨t,hq⟩
        have hn := K.hist.nodeAtFinal (K.occ o ho)
        rw [K.occ_placement,hpos,htile] at hn
        exact hn
    have hK := (Tile.Construction.Tower.WitnessTransfer.transfer w keep).decode
    rw [represented_eq_decode]
    exact hK

/-- The kept source certificate. -/
def certH (clean : CleanAndRootOwnership code hcode hseed) :
    SourceCertificate code hcode hseed K.state where
  history := K.hist
  raw := rawH cX K
  ancestry := ancH cX K
  materials := materialsH cX K
  roots := (clean K.state K.hist (rawH cX K) (ancH cX K) (materialsH cX K)).1

/-- The kept lineage certificate over `beta`. -/
def lineageH (clean : CleanAndRootOwnership code hcode hseed) {beta : (code.system hcode).State}
    (hrep : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice X.1 = beta.1) :
    LineageCertificate code hcode hseed K.state beta where
  toSourceCertificate := certH cX K clean
  decode_eq := by
    rw [represented_kept cX K,hrep]
  owner_decoded := by
    intro y
    obtain ⟨t,ht⟩ := K.src_keep y
    rw [hrep] at ht
    rw [← owner_reindex (rk cX) (cX.ancestry.registration (K.src y)).source] at ht
    exact ⟨t,ht⟩

end Kept

section Embedding
variable {G X : (simulator code hcode hseed).State} {alpha beta : (code.system hcode).State}
  (c : LineageCertificate code hcode hseed G alpha) (cX : SourceCertificate code hcode hseed X)
  (e : SourceEmbedding c.toSourceCertificate cX)
  (hαβ : (code.system hcode).Produces alpha beta)
  (hrep : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      X.1 = beta.1)
  (K : KeptHistory cX.history (Keep cX))

include hαβ hrep in
/-- The images of the old occurrences are kept: their owners are decoded
in `alpha`, hence in `beta`, which `X` represents. -/
theorem keepImg (o : c.history.NonseedOccurrence) : Keep cX (e.occurrence o) := by
  obtain ⟨t,ht⟩ := c.owner_decoded o
  refine ⟨t,?_⟩
  rw [Tile.Construction.Tower.OwnerTransport.source_owner _ (e.source o),hrep]
  exact System.Produces.isSubconfiguration _ hαβ _ _ ht

include hαβ hrep in
/-- The direct occurrence map `c → cH`. -/
def occE (o : c.history.NonseedOccurrence) : K.hist.NonseedOccurrence :=
  K.occ (e.occurrence o) (keepImg c cX e hαβ hrep o)

/-- A total extension of `K.occ`, defaulting to a given H occurrence. -/
def occT (d : K.hist.NonseedOccurrence) (x : cX.history.NonseedOccurrence) :
    K.hist.NonseedOccurrence :=
  if hx : Keep cX x then K.occ x hx else d

theorem occT_eq (d : K.hist.NonseedOccurrence) :
    ∀ x hx, occT cX K d x = K.occ x hx := by
  intro x hx
  unfold occT
  rw [dif_pos hx]

theorem occT_comp (d : K.hist.NonseedOccurrence) :
    occT cX K d ∘ e.occurrence = occE c cX e hαβ hrep K := by
  funext o
  exact occT_eq cX K d _ _

theorem src_occE (o : c.history.NonseedOccurrence) :
    K.src (occE c cX e hαβ hrep K o) = e.occurrence o :=
  K.src_occ _

include hαβ hrep in
/-- The direct embedding of the given certificate into the kept certificate. -/
def embH (clean : CleanAndRootOwnership code hcode hseed) :
    SourceEmbedding c.toSourceCertificate (certH cX K clean) where
  history := {
    rankMap := rk cX ∘ e.history.rankMap
    lookup_preserved := by
      intro n p t hn
      obtain ⟨z,hz,-,-⟩ := lookup_some c.history hn
      have hX := e.history.lookup_preserved n p t hn
      have hg : Good cX (e.history.rankMap n) :=
        ⟨e.occurrence z,by rw [e.rank_eq,hz],keepImg c cX e hαβ hrep z⟩
      change K.hist.lookup (rk cX (e.history.rankMap n)) = _
      rw [hlook cX K _ hg]
      exact hX }
  occurrence := occE c cX e hαβ hrep K
  rank_eq := by
    intro o
    change K.hist.rank (K.occ (e.occurrence o) _) = rk cX (e.history.rankMap (c.history.rank o))
    rw [K.occ_rank,e.rank_eq]
  node_eq := by
    intro o
    change K.hist.placement (K.occ (e.occurrence o) _) = c.history.placement o
    rw [K.occ_placement,e.node_eq]
  alias_eq := by
    intro o
    exact (alias_rel cX K _ _ (src_occE c cX e hαβ hrep K o)).trans (e.alias_eq o)
  source := by
    intro o
    exact source_comp e.history.rankMap (rk cX) _ _ _ (e.source o)
        (source_rel cX K _ _ (src_occE c cX e hαβ hrep K o))
  parent := by
    intro o
    exact atom_comp e.history.rankMap (rk cX) (e.parent o)
        (parent_rel cX K _ _ (src_occE c cX e hαβ hrep K o))
  direction := by
    intro o
    exact (direction_rel cX K _ _ (src_occE c cX e hαβ hrep K o)).trans (e.direction o)
  parent_occurrence := by
    intro o p hp
    have h1 := e.parent_occurrence o p hp
    change (cX.raw.parent (K.src (occE c cX e hαβ hrep K o))).atom.ref.reindex (rk cX) =
      .birth (K.hist.rank (K.occ (e.occurrence p) _))
    rw [src_occE,h1,K.occ_rank]
    rfl
  parent_decoration := by
    intro o p oldParent newParent
    have mid := e.parent_occurrence o p oldParent
    exact decoration_comp e.history.rankMap (rk cX) (e.parent_decoration o p oldParent mid)
      (parentDecoration_rel cX K _ _ _ _ (src_occE c cX e hαβ hrep K o)
        (src_occE c cX e hαβ hrep K p) mid newParent)
  material := by
    intro o T hst
    obtain ⟨T2,hst2,rel1⟩ := e.material o T hst
    have newStage : stage ((ancH cX K).registration (occE c cX e hαβ hrep K o)).source =
        some (Stage.reindex (rk cX) T2) := by
      rw [ancH_source,src_occE,stage_reindex,hst2]
      rfl
    refine ⟨Stage.reindex (rk cX) T2,newStage,?_⟩
    have rel2 := material_rel cX K (occT cX K (occE c cX e hαβ hrep K o))
      (occT_eq cX K _) (occE c cX e hαβ hrep K o) (e.occurrence o)
      (src_occE c cX e hαβ hrep K o) T2 hst2 _ newStage
    have rel := material_comp e.history.rankMap (rk cX) e.occurrence _ rel1 rel2
    rw [occT_comp] at rel
    exact rel

end Embedding

/-- HSE for the fixed lineage family, from relative extension and root ownership. -/
theorem hse_of (ext : RelativeExtension code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  intro G X alpha beta _ c hαβ hGX hrep
  obtain ⟨cX,⟨e⟩⟩ := ext c.toSourceCertificate hGX
  let K := keptHistory cX.history cX.raw (Keep cX) (parentClosed cX)
  have sub : Configuration.IsSubconfiguration G.1 K.state.1 := by
    intro p t h
    rcases seed_or_occurrence c.history h with hs | ⟨o,hpos,htile⟩
    · exact seed_sub K.hist.producible hs
    · have hn := K.hist.nodeAtFinal (occE c cX e hαβ hrep K o)
      change K.state.1 (K.hist.placement (K.occ (e.occurrence o) _)).position =
        some (K.hist.placement (K.occ (e.occurrence o) _)).tile at hn
      rw [K.occ_placement,e.node_eq,hpos,htile] at hn
      exact hn
  exact ⟨{
    core := K.state
    coreCertificate := lineageH cX K clean hrep
    before := (System.produces_iff_isSubconfiguration_of_producible _ c.history.producible
      K.hist.producible).mpr sub
    after := (System.produces_iff_isSubconfiguration_of_producible _ K.hist.producible
      cX.history.producible).mpr K.state_le
    preserves := embH c cX e hαβ hrep K clean }⟩

/-- The ledger field `hereditary_safe_extraction`, with its exact type. -/
theorem hereditary_safe_extraction :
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
      RelativeExtension code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ext clean _ => hse_of ext clean

end

#print axioms Tile.Construction.Tower.HseExtraction.represented_kept
#print axioms Tile.Construction.Tower.HseExtraction.embH
#print axioms Tile.Construction.Tower.HseExtraction.hse_of
#print axioms Tile.Construction.Tower.HseExtraction.hereditary_safe_extraction
#check @Tile.Construction.Tower.HseExtraction.hereditary_safe_extraction

end Tile.Construction.Tower.HseExtraction
