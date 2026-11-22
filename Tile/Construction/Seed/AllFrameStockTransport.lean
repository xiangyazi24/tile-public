/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.KeyClassification
public import Tile.Construction.Seed.OddRuntimeTransport
public import Tile.Construction.Seed.ApexSeamSeedPreservation

@[expose] public section


/-! All-frame stock bridge for numeric seed side keys.

The only glue between the catalog and importer is the equality of their source
transforms, proved below by the four frame constructors. The numeric runtime
transport is facewise and carries the served side's tag `sideIdx k`. The final SideKey theorem
then splits into SEED, even native runtime, and odd source-role runtime.
This consumes the existing generated-row dependencies documented by
Tile.Construction.Seed.KeyClassification; it does not claim a source-only numeric importer. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.AllFrameStockTransport
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue
open Tile.Construction.Seed.Inventory Tile.Construction.Labels.Inventory
open Tile.Construction.Family.F0TaggedCore
open Tile.Construction.Family.SeedTdn12Runtime (SourceRole sourceTile)
open Tile.Construction.Seed.OddRuntimeTransport (sourceImage)

-- Keep installed stock abstract during structural membership transport.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The catalog/importer compatibility equation: branch `k`'s source image is the
standard frame image of the side `sideIdx k` it serves. -/
theorem seedRuntimeImage_eq_sourceImage (k : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Family.F0.seedRuntimeImage (Tile.Construction.Seed.MacroSeedLane.sideIdx k)
        u = sourceImage k u := by
  fin_cases k <;> rfl

/-- Runtime-only numeric labels acquire tag k without entering the private
SEED relabelling branch. The equality holds on all four frames. -/
theorem runtime_tile_sourceImage (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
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
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.f (Tile.Construction.Seed.MacroSeedLane.sideIdx k), ?_⟩
  change sourceImage k (sourceTile r) ∈
    (Tile.Construction.Family.F0.family (Tile.Construction.Seed.MacroSeedLane.sideIdx k)).stock
  rw [← seedRuntimeImage_eq_sourceImage]
  exact Tile.Construction.Family.F0.seedRuntimeImage_mem_base _ r

/-- The exact native source witness supplies all-frame runtime stock. -/
theorem runtime_sourceRole_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (hr : RuntimeOnly t) (r : SourceRole)
    (hrole : mapTile labelName t = sourceTile r) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rw [runtime_tile_sourceImage k t hr, hrole]
  exact odd_sourceImage_mem_inventory k r

/-- The original source classification gives old-catalog membership on every
side. Keep this witness independent of the repaired platform. -/
theorem sideKey_mem_old_stock (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      r5Inventory.stock := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact seed_mem_inventory hs
  · exact runtime_sourceRole_stock k t hr r hrole

/-- Actual seed and runtime source roles exclude all six removed P5 keys,
without restricting the productive mask or the macroseed frame. -/
theorem sideKey_not_delete6 (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
      (mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
    hs | ⟨hr, r, hrole⟩
  · exact Tile.Construction.Seed.ApexSeamSeedPreservation.seed_not_delete6 _ hs
  · rw [runtime_tile_sourceImage k t hr, hrole]
    exact Tile.Construction.Seed.ApexSeamSeedPreservation.sourceImage_not_delete6 k r

/-- All SideKeys remain installed after the physical six-key replacement.
Their old source witness and unconditional key exclusion supply the transfer. -/
theorem sideKey_uses_platform (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile)
    (ht : SideKey t) :
    mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
      Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _
    (sideKey_mem_old_stock k t ht) (sideKey_not_delete6 k t ht)

/-- The exact hstockS interface of codeDataOfSeed at the installed runtime
label map; instantiate mask with the actual input.mask hcode. -/
theorem productiveSideKey_uses_platform (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  intro k _ t ht
  exact sideKey_uses_platform k t ht

-- Preserve the catalog as an abstract index family in the witness interface.
attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory

/-- Every side key has an original-catalog generator on every frame.
The repaired-platform inclusion is proved separately using key preservation. -/
theorem sideKey_generator (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) (ht : SideKey t) :
    ∃ f, ∃ i : (r5Inventory.family f).Index,
      (r5Inventory.family f).gen i =
        mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) := by
  exact Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp (sideKey_mem_old_stock k t ht)

/-- Productive sides retain original-catalog generator witnesses for any input mask. -/
theorem productiveSideKey_generator (mask : Fin 4 → Bool) :
    ∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      ∃ f, ∃ i : (r5Inventory.family f).Index,
        (r5Inventory.family f).gen i =
          mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) := by
  intro k _ t ht
  exact sideKey_generator k t ht

/-- Exact conversion between the generator interface and codeDataOfSeed's
hstockS. This preserves the platform, labels, frames, and productive mask. -/
theorem productiveSideKey_stock_iff_generator (mask : Fin 4 → Bool) :
    (∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t) ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet) ↔
    (∀ k, mask k = true → ∀ t : Tile.Construction.Seed.Columns.PTile, SideKey t →
      ∃ f, ∃ i : (r5Inventory.family f).Index,
        (r5Inventory.family f).gen i =
          mapTile (runtimeLabel ∘ sideLabel k) (rotateTile (qt k) t)) := by
  constructor
  · intro _ k _ t ht
    exact sideKey_generator k t ht
  · intro h k hk t ht
    exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _
      (Tile.Construction.Family.Inventory.mem_stock_iff_gen.mpr (h k hk t ht))
          (sideKey_not_delete6 k t ht)

#print axioms sideKey_generator
#print axioms productiveSideKey_generator
#print axioms productiveSideKey_stock_iff_generator
#print axioms seedRuntimeImage_eq_sourceImage
#print axioms runtime_tile_sourceImage
#print axioms odd_sourceImage_mem_inventory
#print axioms runtime_sourceRole_stock
#print axioms sideKey_uses_platform
#print axioms productiveSideKey_uses_platform
end Tile.Construction.Seed.AllFrameStockTransport
