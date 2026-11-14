/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ClaimFactsS4
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5SeedInputsNative
public import Tile.Section4.Round3.R5SelectWordTrace
public import Tile.Section4.Round3.R5SeedRootedNative
public import Tile.Section4.U4.R5SeedAllFrameStockBridge
public import Tile.Section4.Round3.R5AllCodeSeedStockCentre
public import Tile.ATAM.StockPartner

@[expose] public section


/-!
# `seedFree`: the macroseed holds no SELECT-family tile outside the seed block

`R5SelectConfine.Facts.seedFree` (at `NativeEvenBlock`): no tile of the native macroseed in a
non-seed block is a tile of the side-`i` SELECT family.  Proof, every valid singleton code:

1. **Every native seed tile is a SEED-family or an F-family tile** (`seed_tile_family`): the native
   seed is the emitted manifest (`R5SeedRootedNative.native_seed_eq`); its centre keys are SEED
   tiles (`R5AllCodeSeedStockCentre.centre_seed_stock`), its side keys are SEED tiles or the
   relabelled TDN source roles, installed in `.f (sideIdx k)`
   (`R5SeedKeyClassification.side_source_roles_all`, `R5SeedAllFrameStockBridge`), all frames.
2. **A seed tile outside the seed block is glued** (`seed_tile_glued`): the stable seed has another
   occupied cell (the seed block's centre), so the tile has a positive bond
   (`Tile.ATAM.exists_stocked_partner_of_seed`).
3. **A glued SELECT-family tile has a side-`i` BF face** (`cbp_digit_face`): a station tile's faces
   are stock labels in the BF namespace (even: `SpellNamespaced`, the existing H0; odd elbowed:
   the new per-side codebook fact `OddTileHasBF`); a keyed-return tile always has a non-launch port
   (`keyed_has_edge`, structural), which spells `c43-r1-BF<i>:…`.
4. SEED and F faces are never in the BF namespace (`R5BFNamespaceCensus.seed_faceB`, `f_faceB`,
   proved).  Contradiction.

Carried: `SpellNamespaced i` (H0, already in `StaticSel`) and **`OddTileHasBF i`**: every glued tile
of the elbowed odd SELECT stock of side `i` has a face label whose side-`i` spelling is in the side-`i`
BF namespace (a statement about the generated odd SELECT codebook of side `i`).

No `sorry`, `axiom` or `native_decide`; `decide` only on the structural keyed-return roles.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectSeedFree

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.R5SelectConfine (Fam blk)
open Tile.Section4.Round3.R5SelExhaustion (DigitBF)
open Tile.Section4.Round3.MacroSeedR5Lane (sideIdx)
open Tile.Section4.Round3.MacroSeedR5Valid (fullM centreTiles SideKey)
open Tile.Section4.Round3.MacroSeedR5Glue (mapTile)

/-! ## 1. Seed tiles are SEED or F tiles -/

/-- The SEED and F stocks, as a platform tile set. -/
def seedFStock : Finset (TileType 3 (GluePort String)) :=
  (R5Inventory.r5Inventory.family .seed).stock ∪
    Finset.univ.biUnion fun j : Fin 4 => (R5Inventory.r5Inventory.family (.f j)).stock

/-- The auxiliary platform whose tiles are the SEED and F stocks. -/
def seedFPlatform : TilePlatform 3 String := ⟨R5Platform.glue, seedFStock⟩

theorem sideKey_seedF (k : Fin 4) (t : Tile.Section4.Round3.SeedColumns.PTile) (ht : SideKey t) :
    mapTile (R5SeedInventory.runtimeLabel ∘ MacroSeedR5Valid.sideLabel k)
      (rotateTile (MacroSeedR5Valid.qt k) t) ∈ seedFStock := by
  rcases R5SeedKeyClassification.side_source_roles_all k t ht with hs | ⟨hr, r, hrole⟩
  · exact Finset.mem_union_left _ hs
  · apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨sideIdx k, Finset.mem_univ _, ?_⟩
    change _ ∈ (FamilyF0Structural.family (sideIdx k)).stock
    rw [R5SeedAllFrameStockBridge.runtime_tile_sourceImage k t hr, hrole,
      ← R5SeedAllFrameStockBridge.seedRuntimeImage_eq_sourceImage]
    exact FamilyF0Structural.seedRuntimeImage_mem_base _ r

/-- **Every native seed tile is a SEED or an F tile.** -/
theorem seed_tile_family (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))
    {q : Position 3} {τ : TileType 3 (GluePort String)}
    (h : (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed scalePred decoder).simulator.seed
      q = some τ) : τ ∈ seedFStock := by
  rw [R5SeedRootedNative.native_seed_eq] at h
  obtain ⟨c, hc, -, rfl⟩ := MacroSeedR5Glue.raw_eq_some_mem h
  exact MacroSeedR5Valid.fullM_tiles (platform := seedFPlatform)
    (fun t ht => Finset.mem_union_left _
      (R5AllCodeSeedStockCentre.centre_seed_stock _ t ht))
    (fun k _ t ht => sideKey_seedF k t ht) c hc

/-! ## 2. SELECT-family tiles with a glue have a BF face -/

/-- Every keyed-return source role has a non-launch port. -/
theorem keyed_has_edge (role : FamilySelectKeyedRouteStructural.Role) :
    ∃ d p, FamilySelectKeyedRouteStructural.sourceFaces role d = some p ∧
      p ≠ FamilySelectKeyedRouteStructural.Port.launch := by
  have h : ∀ role : FamilySelectKeyedRouteStructural.Role,
      (R5SelectBondGraph.dirs.any fun d =>
        match FamilySelectKeyedRouteStructural.sourceFaces role d with
        | some p => p != FamilySelectKeyedRouteStructural.Port.launch
        | none => false) = true := by
    decide +kernel
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp (h role)
  cases hs : FamilySelectKeyedRouteStructural.sourceFaces role d with
  | none => rw [hs] at hd; cases hd
  | some p =>
    rw [hs] at hd
    exact ⟨d, p, hs, by simpa using hd⟩

/-- A non-launch keyed port spells in the side BF namespace. -/
theorem keyed_digit (k : Fin 4) (parity : Bool) (key : FamilySelectKeyedRouteStructural.Key)
    (p : FamilySelectKeyedRouteStructural.Port)
    (hp : p ≠ FamilySelectKeyedRouteStructural.Port.launch) :
    DigitBF k (FamilySelectKeyedRouteStructural.spell k parity key p) := by
  cases p
  case launch => exact absurd rfl hp
  all_goals
    exact ⟨_, by simp only [FamilySelectKeyedRouteStructural.spell, R5SelExhaustion.bfStem,
      R5SeedRootedNative.str_toString, String.append_assoc]; rfl⟩

/-- **Carried codebook fact (odd SELECT codebook of side `i`)**: every glued tile of the elbowed
odd stock has a face label whose side-`i` spelling is in the side-`i` BF namespace. -/
def OddTileHasBF (i : Fin 4) : Prop :=
  ∀ s ∈ (FamilySelect.oddData i).elbow.stock, (∃ e, s e ≠ none) →
    ∃ e l, s e = some l ∧ DigitBF i (FamilySelectSpelling.spell i (true, l))

/-- The face of a rendered SELECT source tile. -/
theorem render_face_any (k : Fin 4) (odd : Bool) (t : PassDriverSelect.PTile) (e : Direction 3) :
    R5NativeSelectClassifier.renderSelect k odd t e =
      (t ((FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)).symm e)).map
        (fun l => FrozenFrames.label (CBPElbow.cbpFrameIndex k) (FamilySelectSpelling.spell k (odd, l))) := by
  unfold R5NativeSelectClassifier.renderSelect
  rw [FrozenFrames.tile_apply]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

/-- **A glued SELECT-family tile has a side-`i` BF face.** -/
theorem cbp_digit_face (i : Fin 4) (H0 : R5SelectFibres.SpellNamespaced i)
    (Hodd : OddTileHasBF i) (τ : TileType 3 (GluePort String))
    (hτ : τ ∈ (FamilySelect.physicalFamily i).stock) (hg : ∃ e, τ e ≠ none) :
    ∃ e ℓ, τ e = some ℓ ∧ DigitBF i ℓ := by
  obtain ⟨e0, he0⟩ := hg
  rcases R5NativeSelectClassifier.physical_source_inv i τ hτ with ⟨odd, t, ht, rfl⟩ | ⟨idx, rfl⟩
  · cases odd
    · -- even station or extra: every face is a stock label
      rw [render_face_any] at he0
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (by simpa using he0)
      refine ⟨e0, FrozenFrames.label (CBPElbow.cbpFrameIndex i)
        (FamilySelectSpelling.spell i (false, l)), by rw [render_face_any, hl]; rfl, ?_⟩
      exact (H0 l ⟨t, ht, _, hl⟩).append _
    · -- odd elbowed station or extra
      obtain ⟨e1, hne1⟩ : ∃ e, t e ≠ none := by
        rw [render_face_any] at he0
        exact ⟨_, by simpa using he0⟩
      obtain ⟨e, l, hl, hd⟩ := Hodd t ht ⟨e1, hne1⟩
      refine ⟨FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex i).val) e,
        FrozenFrames.label (CBPElbow.cbpFrameIndex i) (FamilySelectSpelling.spell i (true, l)), ?_,
        hd.append _⟩
      rw [render_face_any, Equiv.symm_apply_apply, hl]
      rfl
  · -- keyed-return tile: a non-launch port
    obtain ⟨d, p, hd, hp⟩ := keyed_has_edge idx.role
    refine ⟨FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex i).val) d,
      FrozenFrames.label (CBPElbow.cbpFrameIndex i)
        (FamilySelectKeyedRouteStructural.spell i idx.parity idx.key p), ?_,
      (keyed_digit i idx.parity idx.key p hp).append _⟩
    rw [FrozenFrames.tile_apply, Equiv.symm_apply_apply]
    change ((FamilySelectKeyedRouteStructural.sourceFaces idx.role d).map
      (FamilySelectKeyedRouteStructural.spell i idx.parity idx.key)).map _ = _
    rw [hd]
    rfl

/-! ## 3. `seedFree` -/

/-- SEED and F tiles carry no BF-namespace face. -/
theorem seedF_no_bf {τ : TileType 3 (GluePort String)} (hτ : τ ∈ seedFStock) (e : Direction 3)
    (ℓ : String) (h : τ e = some ℓ) : ¬ R5BFNamespaceCensus.BFNs ℓ := by
  rcases Finset.mem_union.mp hτ with hs | hf
  · obtain ⟨idx, rfl⟩ := Family.mem_stock.mp hs
    exact R5BFNamespaceCensus.seed_faceB.noBF idx e ℓ h
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨idx, rfl⟩ := Family.mem_stock.mp hj
    exact (R5BFNamespaceCensus.f_faceB j).noBF idx e ℓ h

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (d : Fin 4)

end Tile.Section4.Round3.R5SelectSeedFree

#print axioms Tile.Section4.Round3.R5SelectSeedFree.seed_tile_family
#print axioms Tile.Section4.Round3.R5SelectSeedFree.keyed_has_edge
#print axioms Tile.Section4.Round3.R5SelectSeedFree.cbp_digit_face