/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5StarPlatform
public import Tile.Section4.U4.DelayDepositCatalogSources
public import Tile.Section4.U4.DelayDepositTdnBoundary
public import Tile.Section4.U4.DelayDepositSignature
public import Tile.Section4.U4.R5SeedAllFrameStockBridge
public import Tile.Section4.Round3.R5AllCodeSeedStockCentre

@[expose] public section


/-! Every actual native seed key survives the global deposit-prefix
replacement. Runtime side keys keep their source TDN role and the exact
served frame; new numeric ids decode to the unchanged physical manifest. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSeed
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open MacroSeedR5Valid MacroSeedR5Glue R5SeedInventory
open DelayDepositRepairStock DelayDepositCatalogForeign DelayDepositP5Boundary

attribute [local irreducible] Inventory.stock Family.stock
attribute [local irreducible] E N starInventory P5SeamRepair.r5InventorySeam
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-- Whole physical deletion is impossible for any family whose actual
face classifier excludes every framed excursion signature. -/
theorem foreign_not_E (F : Family String) (hF : Foreign F)
    (t : PhysicalTile 3 String) (ht : t ∈ F.stock) : t ∉ E := by
  intro hE
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := DelayDepositSignature.E_has_dlyx t hE
  have hm : t ∈ F.fibre e (some (framedQuery (.excursion μ p ph b f z n) j)) :=
    Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hF.1 (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

theorem seed_not_E (t : PhysicalTile 3 String)
    (ht : t ∈ FamilySeedV7g.seedFamily.stock) : t ∉ E := by
  apply foreign_not_E (R5Inventory.r5Inventory.family .seed)
    DelayDepositCatalogSources.seed_foreign t
  exact ht

/-- The source-image bridge pins both the source turn `qt k` and its label
frame `sideIdx k` to the actual standard framed TDN component. -/
theorem sourceImage_mem_tdn (k : Fin 4) (r : FamilySeedTdn12Runtime.SourceRole) :
    R5SeedOddRuntimeTransport.sourceImage k (FamilySeedTdn12Runtime.sourceTile r) ∈
      (DelayDepositTdnBoundary.tdnComponent (MacroSeedR5Lane.sideIdx k)).stock := by
  obtain ⟨i,hi⟩ := (Family.mem_stock (F := FamilyF0TdnStructural.componentFamily)).mp
    (FamilySeedTdn12Runtime.sourceTile_mem_component r)
  apply Family.mem_stock.mpr
  refine ⟨i,?_⟩
  change GlueLift.liftTile FamilyF0TaggedCore.render
    ((FrameAction.standard String).rotateTile (MacroSeedR5Lane.sideIdx k)
      (GlueLift.liftTile (FrameAction.tag0 String)
        (FamilyF0TdnStructural.componentFamily.gen i))) = _
  rw [hi,← FamilyF0Structural.seedRuntimeImage_eq_frame]
  exact R5SeedAllFrameStockBridge.seedRuntimeImage_eq_sourceImage k _

theorem sourceImage_not_E (k : Fin 4) (r : FamilySeedTdn12Runtime.SourceRole) :
    R5SeedOddRuntimeTransport.sourceImage k (FamilySeedTdn12Runtime.sourceTile r) ∉ E :=
  foreign_not_E _ (DelayDepositTdnBoundary.tdn_foreign (MacroSeedR5Lane.sideIdx k))
    _ (sourceImage_mem_tdn k r)

theorem sideKey_not_E (k : Fin 4) (t : SeedColumns.PTile) (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∉ E := by
  rcases R5SeedKeyClassification.side_source_roles_all k t ht with hs | ⟨hr,r,hrole⟩
  · exact seed_not_E _ hs
  · rw [R5SeedAllFrameStockBridge.runtime_tile_sourceImage k t hr,hrole]
    exact sourceImage_not_E k r

/-- Existing source centre membership in U5, retained as the physical
comparison reference for re-indexing. -/
theorem old_centre_stock (mask : Fin 4 → Bool) :
    ∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈ R5Platform.platform.tileSet :=
  (R5AllCodeSeedStockCentre.hstockC_input mask).mpr (R5AllCodeSeedStockCentre.hstockC mask)

/-- Every emitted centre key lies in U*, for every productive-side mask. -/
theorem centre_stock (mask : Fin 4 → Bool) :
    ∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈ R5StarPlatform.platform.tileSet := by
  intro t ht
  rw [R5StarPlatform.platform_stock]
  apply old_mem_star
  · have hm := old_centre_stock mask t ht
    change _ ∈ P5SeamRepair.r5InventorySeam.stock at hm
    exact hm
  · exact seed_not_E _ (R5AllCodeSeedStockCentre.centre_seed_stock mask t ht)

theorem sideKey_stock (k : Fin 4) (t : SeedColumns.PTile) (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      R5StarPlatform.platform.tileSet := by
  rw [R5StarPlatform.platform_stock]
  apply old_mem_star
  · have hm := R5SeedAllFrameStockBridge.sideKey_uses_platform k t ht
    change _ ∈ P5SeamRepair.r5InventorySeam.stock at hm
    exact hm
  · exact sideKey_not_E k t ht

/-- The exact productive-side stock hypothesis of the native seed builder. -/
theorem productive_side_stock (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : SeedColumns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        R5StarPlatform.platform.tileSet := by
  intro k _ t ht
  exact sideKey_stock k t ht

theorem runtime_glue_pos (a : Nat × Fin 4) :
    0 < R5StarPlatform.platform.glue.strength (runtimeLabel a) :=
  R5StarPlatform.glue_positive _

/-- Rebuild ids with U*'s own sorted index, keeping the emitted physical
seed construction, code length, origin, mask and words unchanged. -/
noncomputable def program (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) : ProgramData :=
  r5ValidProgram scalePred decoder R5StarPlatform.tileIndex runtimeLabel n y₀ mask words

theorem decodeSeed_eq_raw (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed R5StarPlatform.tileIndex =
      (fullM runtimeLabel n y₀ mask words).raw := by
  exact MacroSeedR5Valid.decodeSeed_eq_raw (platform := R5StarPlatform.platform)
    (index := R5StarPlatform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (centre_stock mask) (productive_side_stock mask)
    scalePred decoder

theorem seed_valid (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).SeedValid R5StarPlatform.tileIndex 1 := by
  exact MacroSeedR5Valid.r5Seed_valid (platform := R5StarPlatform.platform)
    (index := R5StarPlatform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (centre_stock mask) (productive_side_stock mask)
    scalePred decoder runtime_glue_pos

/-- Numeric ids may change; decoding the old and new emitted programs
still gives exactly the same physical seed at every lattice cell. -/
theorem decodeSeed_eq_old (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed R5StarPlatform.tileIndex =
      (r5ValidProgram scalePred decoder R5Platform.tileIndex runtimeLabel n y₀ mask words).decodeSeed
        R5Platform.tileIndex := by
  rw [decodeSeed_eq_raw scalePred decoder n y₀ mask words hlen]
  symm
  exact MacroSeedR5Valid.decodeSeed_eq_raw (platform := R5Platform.platform)
    (index := R5Platform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (old_centre_stock mask)
    (R5SeedAllFrameStockBridge.productiveSideKey_uses_platform mask) scalePred decoder

#print axioms foreign_not_E
#print axioms seed_not_E
#print axioms sourceImage_mem_tdn
#print axioms sourceImage_not_E
#print axioms sideKey_not_E
#print axioms old_centre_stock
#print axioms centre_stock
#print axioms sideKey_stock
#print axioms productive_side_stock
#print axioms runtime_glue_pos
#print axioms program
#print axioms decodeSeed_eq_raw
#print axioms seed_valid
#print axioms decodeSeed_eq_old
#check @centre_stock
#check @productive_side_stock
#check @runtime_glue_pos
#check @program
#check @decodeSeed_eq_raw
#check @seed_valid
#check @decodeSeed_eq_old
end Tile.Section4.Round3.R5StarSeed
