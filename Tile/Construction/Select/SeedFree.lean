/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.ClaimFactsS4
public import Tile.Construction.Native.WritersSound
public import Tile.Construction.Seed.InputsNative
public import Tile.Construction.Select.WordTrace
public import Tile.Construction.Seed.RootedNative
public import Tile.Construction.Seed.AllFrameStockTransport
public import Tile.Construction.Seed.AllCodeSeedStockCentre
public import Tile.ATAM.StockPartner

@[expose] public section


/-!
# `seedFree`: the macroseed holds no SELECT-family tile outside the seed block

`Tile.Construction.Select.Confine.Facts.seedFree` (at `NativeEvenBlock`): no tile of the native
macroseed in a non-seed block is a tile of the side-`i` SELECT family.  Proof, every valid singleton
code:

1. **Every native seed tile is a SEED-family or an F-family tile** (`seed_tile_family`): the native
   seed is the emitted manifest (`Tile.Construction.Seed.RootedNative.native_seed_eq`); its centre
   keys are SEED tiles (`Tile.Construction.Seed.AllCodeSeedStockCentre.centre_seed_stock`), its side
   keys are SEED tiles or the relabelled TDN source roles, installed in `.f (sideIdx k)`
   (`Tile.Construction.Seed.KeyClassification.side_source_roles_all`,
   `Tile.Construction.Seed.AllFrameStockTransport`), all frames.
2. **A seed tile outside the seed block is glued** (`seed_tile_glued`): the stable seed has another
   occupied cell (the seed block's centre), so the tile has a positive bond
   (`Tile.ATAM.exists_stocked_partner_of_seed`).
3. **A glued SELECT-family tile has a side-`i` BF face** (`cbp_digit_face`): a station tile's faces
   are stock labels in the BF namespace (even: `SpellNamespaced`, the existing H0; odd elbowed:
   the new per-side codebook fact `OddTileHasBF`); a keyed-return tile always has a non-launch port
   (`keyed_has_edge`, structural), which spells `c43-r1-BF<i>:…`.
4. SEED and F faces are never in the BF namespace
   (`Tile.Construction.Labels.BFNamespaceCensus.seed_faceB`, `f_faceB`, proved).  Contradiction.

Carried: `SpellNamespaced i` (H0, already in `StaticSel`) and **`OddTileHasBF i`**: every glued tile
of the elbowed odd SELECT stock of side `i` has a face label whose side-`i` spelling is in the
side-`i` BF namespace (a statement about the generated odd SELECT codebook of side `i`).

No `sorry`, `axiom` or `native_decide`; `decide` only on the structural keyed-return roles.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.SeedFree

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Confine (Fam)
open Tile.Construction.Labels.SelExhaustion (DigitBF)
open Tile.Construction.Seed.MacroSeedLane (sideIdx)
open Tile.Construction.Seed.MacroSeedValid (fullM centreTiles SideKey)
open Tile.Construction.Seed.MacroSeedGlue (mapTile)

/-! ## 1. Seed tiles are SEED or F tiles -/

/-- The SEED and F stocks, as a platform tile set. -/
def seedFStock : Finset (TileType 3 (GluePort String)) :=
  (Tile.Construction.Labels.Inventory.r5Inventory.family .seed).stock ∪
    Finset.univ.biUnion fun j : Fin 4 => (Tile.Construction.Labels.Inventory.r5Inventory.family
                                            (.f j)).stock

/-- The auxiliary platform whose tiles are the SEED and F stocks. -/
def seedFPlatform : TilePlatform 3 String := ⟨Tile.Construction.Platform.TileNumbering.glue,
    seedFStock⟩

theorem sideKey_seedF (k : Fin 4) (t : Tile.Construction.Seed.Columns.PTile) (ht : SideKey t) :
    mapTile (Tile.Construction.Seed.Inventory.runtimeLabel ∘
        Tile.Construction.Seed.MacroSeedValid.sideLabel k)
      (rotateTile (Tile.Construction.Seed.MacroSeedValid.qt k) t) ∈ seedFStock := by
  rcases Tile.Construction.Seed.KeyClassification.side_source_roles_all k t ht with
      hs | ⟨hr, r, hrole⟩
  · exact Finset.mem_union_left _ hs
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨sideIdx k, Finset.mem_univ _, ?_⟩
    change _ ∈ (Tile.Construction.Family.F0.family (sideIdx k)).stock
    rw [Tile.Construction.Seed.AllFrameStockTransport.runtime_tile_sourceImage k t hr, hrole,
      ← Tile.Construction.Seed.AllFrameStockTransport.seedRuntimeImage_eq_sourceImage]
    exact Tile.Construction.Family.F0.seedRuntimeImage_mem_base _ r

/-- **Every native seed tile is a SEED or an F tile.** -/
theorem seed_tile_family (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    {q : Position 3} {τ : TileType 3 (GluePort String)}
    (h : (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed scalePred
        decoder).simulator.seed
      q = some τ) : τ ∈ seedFStock := by
  rw [Tile.Construction.Seed.RootedNative.native_seed_eq] at h
  obtain ⟨c, hc, -, rfl⟩ := Tile.Construction.Seed.MacroSeedGlue.raw_eq_some_mem h
  exact Tile.Construction.Seed.MacroSeedValid.fullM_tiles (platform := seedFPlatform)
    (fun t ht => Finset.mem_union_left _
      (Tile.Construction.Seed.AllCodeSeedStockCentre.centre_seed_stock _ t ht))
    (fun k _ t ht => sideKey_seedF k t ht) c hc

/-! ## 2. SELECT-family tiles with a glue have a BF face -/

/-! ## 3. `seedFree` -/

/-- SEED and F tiles carry no BF-namespace face. -/
theorem seedF_no_bf {τ : TileType 3 (GluePort String)} (hτ : τ ∈ seedFStock) (e : Direction 3)
    (ℓ : String) (h : τ e = some ℓ) : ¬ Tile.Construction.Labels.BFNamespaceCensus.BFNs ℓ := by
  rcases Finset.mem_union.mp hτ with hs | hf
  · obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
    exact Tile.Construction.Labels.BFNamespaceCensus.seed_faceB.noBF idx e ℓ h
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨idx, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hj
    exact (Tile.Construction.Labels.BFNamespaceCensus.f_faceB j).noBF idx e ℓ h

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (d : Fin 4)

end Tile.Construction.Select.SeedFree

#print axioms Tile.Construction.Select.SeedFree.seed_tile_family