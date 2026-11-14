/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AllCodeSeedStockCentre
public import Tile.Section4.Round3.R5CodeBuilderSeedDecoder
public import Tile.Section4.U4.FamilySeed

@[expose] public section


/-!
# Dictionary-free common-String SEED centre decoder

The common String decoder recognizes the semantic source SEED centre directly.
It does not depend on a generated label dictionary or an installed-stock scan.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CommonSeedSourceDecoder

open Tile.ATAM Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Round3.R5CodeBuilderSeedDecoder

/-- The semantic source SEED centre emitted by the macroseed centre column. -/
def sourceCentre : TileType 3 (GluePort String) :=
  GlueLift.liftTile FamilySeed.normalize (FamilySeed.centre 15)

/-- Decode exactly the semantic source SEED centre as the target seed tile. -/
noncomputable def sourceSeedOf (code : CanonicalTargetCode 2)
    (hseed : code.seed.length = 1)
    (τ : TileType 3 (GluePort String)) :
    Option (TileType 2 (GluePort code.Label)) :=
  if τ = sourceCentre then
    some (code.tileOfId ((code.seed[0]'(by omega)).2))
  else none

/-- The source centre decodes to the unique target seed tile. -/
theorem sourceSeedOf_centre (code : CanonicalTargetCode 2)
    (hseed : code.seed.length = 1) :
    sourceSeedOf code hseed sourceCentre =
      some (code.tileOfId ((code.seed[0]'(by omega)).2)) := by
  simp [sourceSeedOf]

/-- Every tile named by the semantic source-centre decoder belongs to the
actual target-code inventory. -/
theorem sourceSeedOf_names (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1)
    (τ : TileType 3 (GluePort String))
    (t : TileType 2 (GluePort code.Label))
    (h : sourceSeedOf code hseed τ = some t) :
    t ∈ (code.system hcode).tileSet := by
  unfold sourceSeedOf at h
  split at h
  · have ht : t = code.tileOfId ((code.seed[0]'(by omega)).2) := by
      exact (Option.some.inj h).symm
    subst t
    rw [code.system_tileSet hcode]
    exact code.tileOfId_mem_tileFinset
      (hcode.tileId_lt (code.seed[0]'(by omega)) (List.getElem_mem (by omega)))
  · cases h

/-- The emitted runtime-labelled centre is the semantic source centre. -/
theorem seedCTile_runtimeLabel_eq_sourceCentre :
    seedCTile R5SeedInventory.runtimeLabel = sourceCentre := by
  simpa only [seedCTile, sourceCentre] using
    R5AllCodeSeedStockCentre.seedc_source

/-- The dictionary-free source decoder is extensionally the emitted-centre
decoder at the installed runtime label map. -/
theorem sourceSeedOf_eq_seedOfSeedC (code : CanonicalTargetCode 2)
    (hseed : code.seed.length = 1) :
    sourceSeedOf code hseed =
      seedOfSeedC code hseed R5SeedInventory.runtimeLabel := by
  funext τ
  unfold sourceSeedOf seedOfSeedC
  rw [seedCTile_runtimeLabel_eq_sourceCentre]

#print axioms sourceSeedOf_centre
#print axioms sourceSeedOf_names
#print axioms seedCTile_runtimeLabel_eq_sourceCentre
#print axioms sourceSeedOf_eq_seedOfSeedC

end Tile.Section4.Round3.R5CommonSeedSourceDecoder
