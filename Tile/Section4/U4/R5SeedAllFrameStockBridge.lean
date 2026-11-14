/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5SeedKeyClassification
public import Tile.Section4.U4.R5SeedOddRuntimeTransport
public import Tile.Section4.U4.P5SeamSeedPreservation

@[expose] public section


/-! All-frame stock bridge for numeric seed side keys.

The only glue between the catalog and importer is the equality of their source
transforms, proved below by the four frame constructors. The numeric runtime
transport is facewise and carries the served side's tag `sideIdx k`. The final SideKey theorem
then splits into SEED, even native runtime, and odd source-role runtime.
This consumes the existing generated-row dependencies documented by
R5SeedKeyClassification; it does not claim a source-only numeric importer. -/
set_option autoImplicit false
namespace Tile.Section4.U4.R5SeedAllFrameStockBridge
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3 MacroSeedR5Valid MacroSeedR5Glue
open R5SeedInventory R5Inventory FamilyF0TaggedCore
open FamilySeedTdn12Runtime (SourceRole sourceTile)
open R5SeedOddRuntimeTransport (sourceImage)

-- Keep installed stock abstract during structural membership transport.
attribute [local irreducible] Inventory.stock

/-- The catalog/importer compatibility equation: branch `k`'s source image is the
standard frame image of the side `sideIdx k` it serves. -/
theorem seedRuntimeImage_eq_sourceImage (k : Fin 4) (u : PhysicalTile 3 String) :
    FamilyF0Structural.seedRuntimeImage (MacroSeedR5Lane.sideIdx k) u = sourceImage k u := by
  fin_cases k <;> rfl

/-- Runtime-only numeric labels acquire tag k without entering the private
SEED relabelling branch. The equality holds on all four frames. -/
theorem runtime_tile_sourceImage (k : Fin 4) (t : SeedColumns.PTile)
    (hr : RuntimeOnly t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) =
      sourceImage k (mapTile labelName t) := by
  funext d
  simp only [sourceImage, mapTile, rotateTile, GlueLift.liftTile_apply,
    Option.map_map]
  cases he : t ((qt k).inverse.rotateDirection d) with
  | none => rfl
  | some a =>
    have ha := hr _ a he
    simp [runtimeLabel, sideLabel, Nat.not_lt.mpr ha]

/-- Every transformed source role has its installed F owner, frame `sideIdx k`, on
every side.  This consumes the explicit source-role index inclusion, not a carried stock
premise. -/
theorem odd_sourceImage_mem_inventory (k : Fin 4)
    (r : SourceRole) : sourceImage k (sourceTile r) ∈ r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.f (MacroSeedR5Lane.sideIdx k), ?_⟩
  change sourceImage k (sourceTile r) ∈
    (FamilyF0Structural.family (MacroSeedR5Lane.sideIdx k)).stock
  rw [← seedRuntimeImage_eq_sourceImage]
  exact FamilyF0Structural.seedRuntimeImage_mem_base _ r

/-- The exact native source witness supplies all-frame runtime stock. -/
theorem runtime_sourceRole_stock (k : Fin 4) (t : SeedColumns.PTile)
    (hr : RuntimeOnly t) (r : SourceRole)
    (hrole : mapTile labelName t = sourceTile r) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rw [runtime_tile_sourceImage k t hr, hrole]
  exact odd_sourceImage_mem_inventory k r

/-- The original source classification gives old-catalog membership on every
side. Keep this witness independent of the repaired platform. -/
theorem sideKey_mem_old_stock (k : Fin 4) (t : SeedColumns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rcases R5SeedKeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact seed_mem_inventory hs
  · exact runtime_sourceRole_stock k t hr r hrole

/-- Actual seed and runtime source roles exclude all six removed P5 keys,
without restricting the productive mask or the macroseed frame. -/
theorem sideKey_not_delete6 (k : Fin 4) (t : SeedColumns.PTile)
    (ht : SideKey t) :
    ¬ P5ForkReplacementDesign.Delete6
      (mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) := by
  rcases R5SeedKeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact P5SeamSeedPreservation.seed_not_delete6 _ hs
  · rw [runtime_tile_sourceImage k t hr, hrole]
    exact P5SeamSeedPreservation.sourceImage_not_delete6 k r

/-- All SideKeys remain installed after the physical six-key replacement.
Their old source witness and unconditional key exclusion supply the transfer. -/
theorem sideKey_uses_platform (k : Fin 4) (t : SeedColumns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      R5Platform.platform.tileSet := by
  exact R5Platform.mem_platform_of_mem_old_stock _
    (sideKey_mem_old_stock k t ht) (sideKey_not_delete6 k t ht)

/-- The exact hstockS interface of codeDataOfSeed at the installed runtime
label map; instantiate mask with the actual input.mask hcode. -/
theorem productiveSideKey_uses_platform (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : SeedColumns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        R5Platform.platform.tileSet := by
  intro k _ t ht
  exact sideKey_uses_platform k t ht

-- Preserve the catalog as an abstract index family in the witness interface.
attribute [local irreducible] R5Inventory.r5Inventory

/-- Every side key has an original-catalog generator on every frame.
The repaired-platform inclusion is proved separately using key preservation. -/
theorem sideKey_generator (k : Fin 4) (t : SeedColumns.PTile) (ht : SideKey t) :
    ∃ f, ∃ i : (r5Inventory.family f).Index,
      (r5Inventory.family f).gen i =
        mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) := by
  exact Inventory.mem_stock_iff_gen.mp (sideKey_mem_old_stock k t ht)

/-- Productive sides retain original-catalog generator witnesses for any input mask. -/
theorem productiveSideKey_generator (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : SeedColumns.PTile, SideKey t →
      ∃ f, ∃ i : (r5Inventory.family f).Index,
        (r5Inventory.family f).gen i =
          mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) := by
  intro k _ t ht
  exact sideKey_generator k t ht

/-- Exact conversion between the generator interface and codeDataOfSeed's
hstockS. This preserves the platform, labels, frames, and productive mask. -/
theorem productiveSideKey_stock_iff_generator (mask : Fin 4 → Bool) :
    (∀ k, mask k = true → ∀ t : SeedColumns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        R5Platform.platform.tileSet) ↔
    (∀ k, mask k = true → ∀ t : SeedColumns.PTile, SideKey t →
      ∃ f, ∃ i : (r5Inventory.family f).Index,
        (r5Inventory.family f).gen i =
          mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) := by
  constructor
  · intro _ k _ t ht
    exact sideKey_generator k t ht
  · intro h k hk t ht
    exact R5Platform.mem_platform_of_mem_old_stock _
      (Inventory.mem_stock_iff_gen.mpr (h k hk t ht)) (sideKey_not_delete6 k t ht)

#print axioms sideKey_generator
#print axioms productiveSideKey_generator
#print axioms productiveSideKey_stock_iff_generator
#print axioms seedRuntimeImage_eq_sourceImage
#print axioms runtime_tile_sourceImage
#print axioms odd_sourceImage_mem_inventory
#print axioms runtime_sourceRole_stock
#print axioms sideKey_uses_platform
#print axioms productiveSideKey_uses_platform
end Tile.Section4.U4.R5SeedAllFrameStockBridge
