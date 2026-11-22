/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Adm0
import Tile.Construction.Platform.StaticContracts
import Tile.Construction.Passes.Cbp.RawCbp
import Tile.Construction.Passes.Cbp.InstalledContracts
import Tile.Construction.Passes.Lift.LftCodebook
import Tile.Construction.Travel.RouteOK
import Tile.Construction.Take.Last

/-! # Stage 5 of I2: decoder-root ownership and finite cleanliness

Field
`Tile.Construction.Platform.PointwiseUniversalReduction.I2Open.finite_clean_and_root_ownership`,
paper `docs/r5-m1m2-proof.md` §4 (M2) and `docs/r5-m3-proof.md` §1 clause 5, §4.1–4.2
(decoder roots, line 116). This module proves the field's exact type from three
named residual theorems and discharges all generic glue between them.

## Dependency plan

```
finite_clean_and_root_ownership                     (exact field type)
 ├─ (R) DecoderRootOwnership, EVERY history/raw/ancestry/materials
 │   ├─ witness_cell_deepIn ✓   every centre/station cell of an exact witness has
 │   │                           receiver depth ≥ 130 (Tile.Construction.Take.Last.station_deep, centre)
 │   ├─ placement_seed_vacant ✓ no nonseed occurrence sits on a seed cell
 │   ├─ final_seed_or_occurrence ✓  every final tile is seed or an occurrence
 │   ├─ RegistrationEnvelope   OPEN  (M1/M2 §4.2–4.3, M3 §4.1 L-B)
 │   │    E1 receiver roles (Q6/CHAIN/PROBE/RESET/APEX/claim/RET/CD) in own cube:
 │   │       static in ReceiverContext (DISTANCE-ONE §3 boxes)
 │   │    E2 SELECT station/return in own cube: frame/word constant from
 │   │       `receiverSelect` along SelectStationEdge/SelectReturnEdge
 │   │    E3 dispatch CBP/FUP/FAN in own cube: R5DispDeepEnv.DispEnv
 │   │    E4 outgoing: own cube, or horizontal neighbour at depth ≤ 122
 │   │       (Tile.Construction.Chain.CrossSplit.chain_split, Tile.Construction.Model.ServiceModel.transit_depth_le;
 │   │       repaired DELAY box with generation ≤ ⌈32(L-1)/17⌉, stage_stop)
 │   └─ NoFreshSeedCentre      OPEN  (M1/M2 §1 consequence 3, CP31 no-new-X)
 └─ (C) finite MapsCleanly
     ├─ seed_blockNear, mapsCleanly_of_finiteStep,
     │  occupied-block monotonicity ✓ (DISTANCE-ONE §1 first-opening reduction)
     └─ FirstOpeningSponsor     OPEN  (M1/M2 §4.3 sponsor table, §4.4)
          receiver/dispatch: own incoming source a0, represented before Q6 HEAD
          (ParentDecoration at TDN.12→Q6, or the seed block);
          outgoing: own sender, prime-decoded before its fork (§2.3, shared with
          the joint_sender_material / first_decode_legality lanes)
```

`(R)` uses no M2 statement and `(C)` uses no ownership statement; the three
OPEN leaves are independent theorems with the field's own premises. -/
set_option autoImplicit false
namespace Tile.Construction.Invariant.RootOwnership
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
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

/-! ## 1. Witness cells are deep -/

/-- Receiver depth at least 130 from each of the four horizontal faces of the
3D block `q`, in the block's centred frame (`Tile.Construction.Native.RetentionNotch.depthOf`). -/
def DeepIn (n : ℕ) (q p : Position 3) : Prop :=
  ∀ f : Fin 4, 130 ≤ Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) f (Tile.Construction.Model.ServiceModel.centred n q
      p)

/-- A bounded signed cell placed in block `q` has exactly its signed
coordinates as centred coordinates. -/
theorem centred_cellOf_blockOff (n : ℕ) (q w : Position 3)
    (hw : Tile.Construction.Select.Sites.Bounded n w) :
    Tile.Construction.Model.ServiceModel.centred n q (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale n) q (Tile.Construction.Model.Repr.blockOff n w)) =
      (w 0, w 1, w 2) := by
  simp only [Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 0,
      Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 1,
    Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 2]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The prime decoder centre is the race centre `(0,0,-14)`. -/
theorem centerOff_eq (n : ℕ) :
    Tile.Construction.Model.Repr.centerOff n = Tile.Construction.Model.Repr.blockOff n
        (Tile.Construction.Race.Generated.pos 0 0 (-14)) := rfl

/-- The decoder centre cell is at depth `halfScale ≥ 170` from every face. -/
theorem centre_deepIn (n : ℕ) (q : Position 3) :
    DeepIn n q (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.centerOff n)) := by
  have hH := Tile.Construction.Chain.RetentionCommit.half_ge n
  have hb : Tile.Construction.Select.Sites.Bounded n
      (Tile.Construction.Race.Generated.pos 0 0 (-14)) := by
    intro i
    fin_cases i <;> simp [Tile.Construction.Race.Generated.pos] <;> omega
  intro f
  rw [centerOff_eq, centred_cellOf_blockOff n q _ hb]
  fin_cases f <;> simp [Tile.Construction.Native.RetentionNotch.depthOf,
                      Tile.Construction.Race.Generated.pos] <;> omega

/-- Every in-range SELECT station cell is at depth at least 130. -/
theorem station_deepIn (n : ℕ) (q : Position 3) (d : Fin 4) (k : ℕ)
    (hk : k < Tile.Construction.Select.Sites.siteCount n) :
    DeepIn n q (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Select.Sites.station n d k)) := by
  intro f
  rw [Tile.Construction.Take.Last.station_centred n q d k hk]
  obtain ⟨h1,h2,h3,h4⟩ := Tile.Construction.Take.Last.station_deep n d k hk
  fin_cases f <;> simp only [Tile.Construction.Native.RetentionNotch.depthOf] <;> omega

section Layout
variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

theorem layout_center :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
        Tile.Construction.Model.Repr.centerOff code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

theorem layout_station :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station =
      Tile.Construction.Select.Sites.station code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

theorem layout_entryCount (side : Fin 4) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entryCount side =
      Tile.Construction.Select.Sites.siteCount code.tiles.length := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every cell of every exact prime witness (seed or Commit) is deep in its
own block: the centre, and the TAKE/PASS stations `0..index` with
`index < siteCount`. M3 §4.2, line 116. -/
theorem witness_cell_deepIn {source : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (witness : ExactDecoderWitness code hcode hseed source block targetTile)
    {cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)}
        (hcell : cell ∈ witness.cells) :
    DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed block)
      (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell) := by
  cases witness with
  | seed centerTile present seed_eq =>
    simp only [ExactDecoderWitness.cells, Finset.mem_singleton] at hcell
    subst hcell
    rw [layout_center]
    exact centre_deepIn _ _
  | commit centerTile present nonseed side index side_eq bound takeTile take_present take_class
      passTiles pass_present pass_class entry_eq =>
    simp only [ExactDecoderWitness.cells, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range] at hcell
    rcases hcell with rfl | ⟨j,hj,rfl⟩
    · rw [layout_center]
      exact centre_deepIn _ _
    · rw [layout_entryCount] at bound
      rw [layout_station]
      exact station_deepIn _ _ side j (by omega)

/-! ## 2. Chronological facts of an actual history -/

/-- No noninitial occurrence is placed on an initially occupied cell. -/
theorem placement_seed_vacant {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) (o : history.NonseedOccurrence) :
    (simulator code hcode hseed).seed (history.placement o).position = none := by
  cases history with
  | finite placements run =>
    change Fin placements.length at o
    change (simulator code hcode hseed).seed (placements.get o).position = none
    rcases hvalue : (simulator code hcode hseed).seed (placements.get o).position with _ | t
    · rfl
    · have hstart : (simulator code hcode hseed).seedState.1 (placements.get o).position =
        some t := by
        rw [seedState_raw]; exact hvalue
      exact absurd rfl (run.position_ne_of_start_value _ hstart (List.get_mem placements o))
  | omega src trace finish_eq =>
    change Nat at o
    have hmem : trace.placement o ∈ trace.prefixPlacements (o+1) := by
      unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
      exact List.mem_ofFn.mpr ⟨⟨o,Nat.lt_succ_self o⟩,rfl⟩
    change (simulator code hcode hseed).seed (trace.placement o).position = none
    rcases hvalue : (simulator code hcode hseed).seed (trace.placement o).position with _ | t
    · rfl
    · have hstart : (simulator code hcode hseed).seedState.1 (trace.placement o).position =
        some t := by
        rw [seedState_raw]; exact hvalue
      exact absurd rfl ((trace.prefixRun (o+1)).position_ne_of_start_value _ hstart hmem)

/-- Every tile of the final state of an actual history is an initial seed
tile or the tile of one of its noninitial occurrences, at that cell. -/
theorem final_seed_or_occurrence {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : source.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]; exact hpos
      · change (placements.get i).tile = t
        rw [hi]; exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-! ## 3. Residual theorems -/

/-- An outgoing (sender-owned OUT…TDN.12) registered source role. -/
def IsOutgoingSource : AuthSource code hcode hseed → Prop
  | .outgoing _ => True
  | _ => False

/-- The geometric class of a registered birth at `p` with owner `owner`:
inside the owner's 3D cube, or, for an outgoing role only, inside a
horizontal neighbour's cube at depth at most 122 from the crossed face. -/
def EnvelopeAt (n : ℕ) (owner : Position 2) (outgoing : Prop) (p : Position 3) : Prop :=
  Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
      Tile.Construction.Encoding.GridLayout.slice.embed owner ∨
    (outgoing ∧ ∃ f : Fin 4,
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
          Tile.Construction.Encoding.GridLayout.slice.embed owner +
              Tile.Construction.Chain.RetentionHome.vec
              (Tile.Construction.Chain.RetentionCommit.dirOf f) ∧
        Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
          (Tile.Construction.Model.ServiceModel.centred n (Blocks.blockIndex
              (Tile.Construction.Model.Repr.blockScale n) p) p) ≤ 122)

/-- OPEN (M1/M2 §§4.2–4.3, M3 §4.1 L-B): every authenticated registration of
every actual finite or omega history lies in its owner's envelope. Receiver,
SELECT and dispatch roles stay in the receiver cube; outgoing roles stay in the
sender cube or cross into a horizontal neighbour at depth ≤ 122. -/
def RegistrationEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ child : history.NonseedOccurrence,
      EnvelopeAt code.tiles.length (ancestry.registration child).source.owner
        (IsOutgoingSource (ancestry.registration child).source) (history.placement child).position

/-- OPEN (M1/M2 §1 consequence 3, CP31 no-new-X): no noninitial occurrence
puts a seed-classified tile on a block's decoder centre. -/
def NoFreshSeedCentre (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source)
    (o : history.NonseedOccurrence) (block : Position 2),
    (history.placement o).position =
        Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
            (Tile.Construction.Encoding.GridLayout.slice.embed block)
          (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center →
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
          (history.placement o).tile = none

/-- OPEN (M1/M2 §4.3 sponsor table, §4.4): at a finitely produced state that
satisfies the regular clause, the first tile of a previously empty block has a
regular sponsor already represented before its birth. -/
def FirstOpeningSponsor (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ before : (simulator code hcode hseed).State,
    (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState before →
    System.StatewiseHolds (simulator code hcode hseed)
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
            (simulator code hcode hseed)) before →
    ∀ (p : Position 3) (tile : TileType 3 (GluePort String)),
      (simulator code hcode hseed).CanAttach before p tile →
      (∀ q ∈ Blocks.cells (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p),
              before.1 q = none) →
      Blocks.NearRepresented Tile.Construction.Encoding.GridLayout.slice
        ((representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
            before.1)
        (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p)

/-! ## 4. The reductions -/

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

/-- `NativeSeed` for EVERY exact witness, from no-fresh-seed-centre. -/
theorem nativeSeed_of_fresh (fresh : NoFreshSeedCentre code hcode hseed)
    {source : (simulator code hcode hseed).State} (history : SourceHistory code hcode hseed source)
    {block : Position 2} {targetTile : TileType 2 (GluePort code.Label)}
    (witness : ExactDecoderWitness code hcode hseed source block targetTile) :
    witness.NativeSeed := by
  cases witness with
  | seed centerTile present seed_eq =>
    simp only [ExactDecoderWitness.NativeSeed]
    simp only [Blocks.extract_apply] at present
    rcases final_seed_or_occurrence history present with hseedCell | ⟨o,hpos,htile⟩
    · exact hseedCell
    · have := fresh source history o block hpos
      rw [htile, seed_eq] at this
      exact absurd this (Option.some_ne_none _)
  | commit => trivial

/-- M3 §1 clause 5 for EVERY actual history and authenticated ancestry. -/
theorem decoderRootOwnership_of (envelope : RegistrationEnvelope code hcode hseed)
    (fresh : NoFreshSeedCentre code hcode hseed)
    {source : (simulator code hcode hseed).State} (history : SourceHistory code hcode hseed source)
    (raw : RawSkeleton history) (ancestry : AuthenticatedAncestry raw)
    (materials : SourceMaterial.AuthenticatedMaterials ancestry) :
    DecoderRootOwnership history ancestry.registration := by
  intro block targetTile witness
  have native := nativeSeed_of_fresh fresh history witness
  refine ⟨native,?_⟩
  rintro child ⟨cell,hcell,hpos⟩
  have hdeep := witness_cell_deepIn witness hcell
  cases witness with
  | seed centerTile present seed_eq =>
    exfalso
    simp only [ExactDecoderWitness.cells, Finset.mem_singleton] at hcell
    subst hcell
    simp only [ExactDecoderWitness.NativeSeed] at native
    have hvacant := placement_seed_vacant history child
    rw [hpos,native] at hvacant
    exact Option.some_ne_none _ hvacant
  | commit =>
    rcases envelope source history raw ancestry materials child with hin | ⟨-,f,hblk,hdepth⟩
    · rw [hpos,Blocks.blockIndex_cellOf] at hin
      exact (embed_injective hin).symm
    · rw [hpos,Blocks.blockIndex_cellOf] at hdepth
      have := hdeep f
      omega

/-- M2 at every finite stage, from the first-opening sponsor: already occupied
blocks keep their sponsor by representation monotonicity (DISTANCE-ONE §1). -/
theorem finite_mapsCleanly_of_sponsor (sponsor : FirstOpeningSponsor code hcode hseed)
    {source : (simulator code hcode hseed).State}
    (hfinite : (simulator code hcode hseed).FiniteProduces (simulator code hcode hseed).seedState
        source) :
    (representation code hcode hseed).MapsCleanly Tile.Construction.Encoding.GridLayout.slice
        source.1 := by
  refine Tile.Construction.Model.Witness.mapsCleanly_of_finiteStep (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice
    (simulator code hcode hseed) (Tile.Construction.Platform.Construction.seed_blockNear code hcode
        hseed 0 []) ?_
    (Or.inl hfinite)
  intro before hbefore p tile hattach hstate
  unfold Tile.Blocks.DynamicalObligations.BlockNearRepresented
  intro P hP
  have hsub : Configuration.IsSubconfiguration before.1
      ((simulator code hcode hseed).attachState before p tile hattach).1 := by
    rw [(simulator code hcode hseed).attachState_val before p tile hattach]
    exact Configuration.isSubconfiguration_place hattach.2.1
  have hmono := fun {Q : Position 3} (h : Blocks.NearRepresented
      Tile.Construction.Encoding.GridLayout.slice
      ((representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          before.1) Q) =>
    Tile.Blocks.DynamicalObligations.nearRepresented_mono
        Tile.Construction.Encoding.GridLayout.slice
      ((representation code hcode hseed).represented_mono
          Tile.Construction.Encoding.GridLayout.slice hsub) h
  have hPeq : P = Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p :=
    ((Blocks.mem_cells_iff _ _ _).mp hP).symm
  subst hPeq
  by_cases hocc : ∃ q ∈ Blocks.cells (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p), ∃ t,
          before.1 q = some t
  · obtain ⟨q,hq,t,ht⟩ := hocc
    exact hmono (hstate q t ht _ hq)
  · apply hmono
    refine sponsor before hbefore hstate p tile hattach ?_
    intro q hq
    rcases hvalue : before.1 q with _ | t
    · rfl
    · exact (hocc ⟨q,hq,t,hvalue⟩).elim

/-- The field's endpoint for one installed code, from the three residuals. -/
theorem cleanAndRootOwnership_of (envelope : RegistrationEnvelope code hcode hseed)
    (fresh : NoFreshSeedCentre code hcode hseed) (sponsor : FirstOpeningSponsor code hcode hseed) :
    CleanAndRootOwnership code hcode hseed := by
  intro source history raw ancestry materials
  exact ⟨decoderRootOwnership_of envelope fresh history raw ancestry materials,
    fun hfinite => finite_mapsCleanly_of_sponsor sponsor hfinite⟩

/-- The three open residual theorems, under exactly the field's premises. -/
def CleanRootObligations : Prop :=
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
    BirthAuthentication code hcode hseed →
      RegistrationEnvelope code hcode hseed ∧ NoFreshSeedCentre code hcode hseed ∧
        FirstOpeningSponsor code hcode hseed

/-- The exact type of `I2Open.finite_clean_and_root_ownership`, from the
three residual theorems. This is a reduction, not a discharge. -/
theorem finite_clean_and_root_ownership_of (h : CleanRootObligations) :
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
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  obtain ⟨envelope,fresh,sponsor⟩ :=
    h certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth
  exact cleanAndRootOwnership_of envelope fresh sponsor

#print axioms centred_cellOf_blockOff
#print axioms centre_deepIn
#print axioms station_deepIn
#print axioms witness_cell_deepIn
#print axioms placement_seed_vacant
#print axioms final_seed_or_occurrence
#print axioms nativeSeed_of_fresh
#print axioms decoderRootOwnership_of
#print axioms finite_mapsCleanly_of_sponsor
#print axioms cleanAndRootOwnership_of
#print axioms finite_clean_and_root_ownership_of

end
end Tile.Construction.Invariant.RootOwnership
