/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Platform.Platform
public import Tile.Construction.Passes.Delay.DepositCatalogSources
public import Tile.Construction.Passes.Delay.DepositTdnBoundary
public import Tile.Construction.Passes.Delay.DepositSignature
public import Tile.Construction.Seed.AllFrameStockTransport
public import Tile.Construction.Seed.AllCodeSeedStockCentre

@[expose] public section


/-! Every actual native seed key survives the global deposit-prefix
replacement. Runtime side keys keep their source TDN role and the exact
served frame; new numeric ids decode to the unchanged physical manifest. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.Seed
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue
open Tile.Construction.Seed.Inventory
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Whole physical deletion is impossible for any family whose actual
face classifier excludes every framed excursion signature. -/
theorem foreign_not_E (F : Tile.Construction.Family.Family String) (hF : Foreign F)
    (t : PhysicalTile 3 String) (ht : t ∈ F.stock) : t ∉ E := by
  intro hE
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      hE
  have hm : t ∈ F.fibre e (some (framedQuery (.excursion μ p ph b f z n) j)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hF.1 (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

theorem seed_not_E (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock) : t ∉ E := by
  apply foreign_not_E (Tile.Construction.Labels.Inventory.r5Inventory.family .seed)
    Tile.Construction.Passes.Delay.DepositCatalogSources.seed_foreign t
  exact ht

/-- The source-image bridge pins both the source turn `qt k` and its label
frame `sideIdx k` to the actual standard framed TDN component. -/
theorem sourceImage_mem_tdn (k : Fin 4) (r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    Tile.Construction.Seed.OddRuntimeTransport.sourceImage k
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∈
      (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent
          (Tile.Construction.Seed.MacroSeedLane.sideIdx k)).stock := by
  obtain ⟨i,hi⟩ := (Tile.Construction.Family.Family.mem_stock
      (F := Tile.Construction.Family.F0Tdn.componentFamily)).mp
    (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r)
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨i,?_⟩
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile
        (Tile.Construction.Seed.MacroSeedLane.sideIdx k)
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
        (Tile.Construction.Family.F0Tdn.componentFamily.gen i))) = _
  rw [hi,← Tile.Construction.Family.F0.seedRuntimeImage_eq_frame]
  exact Tile.Construction.Seed.AllFrameStockTransport.seedRuntimeImage_eq_sourceImage k _

theorem sourceImage_not_E (k : Fin 4) (r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    Tile.Construction.Seed.OddRuntimeTransport.sourceImage k
        (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∉ E :=
  foreign_not_E _ (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdn_foreign
      (Tile.Construction.Seed.MacroSeedLane.sideIdx k))
    _ (sourceImage_mem_tdn k r)

theorem sideKey_not_E (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∉ E := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
      hs | ⟨hr,r,hrole⟩
  · exact seed_not_E _ hs
  · rw [Tile.Construction.Seed.AllFrameStockTransport.runtime_tile_sourceImage k t hr,hrole]
    exact sourceImage_not_E k r

/-- Existing source centre membership in U5, retained as the physical
comparison reference for re-indexing. -/
theorem old_centre_stock (mask : Fin 4 → Bool) :
    ∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet :=
  (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input mask).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC mask)

/-- Every emitted centre key lies in U*, for every productive-side mask. -/
theorem centre_stock (mask : Fin 4 → Bool) :
    ∀ t ∈ centreTiles mask,
      mapTile (runtimeLabel ∘ sideLabel 0) t ∈
          Tile.Construction.Platform.Platform.platform.tileSet := by
  intro t ht
  rw [Tile.Construction.Platform.Platform.platform_stock]
  apply old_mem_star
  · have hm := old_centre_stock mask t ht
    change _ ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock at hm
    exact hm
  · exact seed_not_E _ (Tile.Construction.Seed.AllCodeSeedStockCentre.centre_seed_stock mask t ht)

theorem sideKey_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Platform.Platform.platform.tileSet := by
  rw [Tile.Construction.Platform.Platform.platform_stock]
  apply old_mem_star
  · have hm := Tile.Construction.Seed.AllFrameStockTransport.sideKey_uses_platform k t ht
    change _ ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock at hm
    exact hm
  · exact sideKey_not_E k t ht

/-- The exact productive-side stock hypothesis of the native seed builder. -/
theorem productive_side_stock (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Platform.Platform.platform.tileSet := by
  intro k _ t ht
  exact sideKey_stock k t ht

theorem runtime_glue_pos (a : Nat × Fin 4) :
    0 < Tile.Construction.Platform.Platform.platform.glue.strength (runtimeLabel a) :=
  Tile.Construction.Platform.Platform.glue_positive _

/-- Rebuild ids with U*'s own sorted index, keeping the emitted physical
seed construction, code length, origin, mask and words unchanged. -/
noncomputable def program (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) : ProgramData :=
  r5ValidProgram scalePred decoder Tile.Construction.Platform.Platform.tileIndex runtimeLabel n y₀
      mask words

theorem decodeSeed_eq_raw (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (fullM runtimeLabel n y₀ mask words).raw := by
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.Platform.platform)
    (index := Tile.Construction.Platform.Platform.tileIndex) (ι := runtimeLabel) (n := n) (y₀ := y₀)
    (mask := mask) (words := words) hlen (centre_stock mask) (productive_side_stock mask)
    scalePred decoder

/-- Numeric ids may change; decoding the old and new emitted programs
still gives exactly the same physical seed at every lattice cell. -/
theorem decodeSeed_eq_old (scalePred : Nat) (decoder : List (Option Nat)) (n : Nat)
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (program scalePred decoder n y₀ mask words).decodeSeed
        Tile.Construction.Platform.Platform.tileIndex =
      (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
          runtimeLabel n y₀ mask words).decodeSeed
        Tile.Construction.Platform.TileNumbering.tileIndex := by
  rw [decodeSeed_eq_raw scalePred decoder n y₀ mask words hlen]
  symm
  exact Tile.Construction.Seed.MacroSeedValid.decodeSeed_eq_raw
      (platform := Tile.Construction.Platform.TileNumbering.platform)
    (index := Tile.Construction.Platform.TileNumbering.tileIndex) (ι := runtimeLabel) (n := n)
        (y₀ := y₀)
    (mask := mask) (words := words) hlen (old_centre_stock mask)
    (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_uses_platform mask) scalePred
        decoder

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
#print axioms decodeSeed_eq_old
#check @centre_stock
#check @productive_side_stock
#check @runtime_glue_pos
#check @program
#check @decodeSeed_eq_raw
#check @decodeSeed_eq_old
end Tile.Construction.Seed.Seed
