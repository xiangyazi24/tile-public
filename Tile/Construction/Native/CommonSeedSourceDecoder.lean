/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.AllCodeSeedStockCentre
public import Tile.Construction.Seed.CodeBuilderSeedDecoder
public import Tile.Construction.Family.Seed

@[expose] public section


/-!
# Dictionary-free common-String SEED centre decoder

The common String decoder recognizes the semantic source SEED centre directly.
It does not depend on a generated label dictionary or an installed-stock scan.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.CommonSeedSourceDecoder

open Tile.ATAM Tile.Simulation
open Tile.Construction.Seed.CodeBuilderSeedDecoder

/-- The semantic source SEED centre emitted by the macroseed centre column. -/
def sourceCentre : TileType 3 (GluePort String) :=
  GlueLift.liftTile Tile.Construction.Family.Seed.normalize
      (Tile.Construction.Family.Seed.centre 15)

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
    seedCTile Tile.Construction.Seed.Inventory.runtimeLabel = sourceCentre := by
  simpa only [seedCTile, sourceCentre] using
    Tile.Construction.Seed.AllCodeSeedStockCentre.seedc_source

#print axioms sourceSeedOf_centre
#print axioms sourceSeedOf_names
#print axioms seedCTile_runtimeLabel_eq_sourceCentre

end Tile.Construction.Native.CommonSeedSourceDecoder
