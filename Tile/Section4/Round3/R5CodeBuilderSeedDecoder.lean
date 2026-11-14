/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.MacroSeedR5Valid
public import Tile.Simulation.CanonicalTarget

@[expose] public section


/-!
# Builder Step 2: seed-centre decoder from the emitted SEEDC tile

For a one-tile target seed, the emitted native `SEEDC` tile decodes to that
seed tile. The source tile is exactly the one mapped into the Step 3 emitted
macroseed. The common platform label map remains an explicit input.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CodeBuilderSeedDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.MacroSeedR5Valid
open Tile.Section4.Round3.MacroSeedR5Glue (mapTile)

variable {L : Type} [DecidableEq L]

/-- The exact emitted `SEEDC` tile after the source-side label map. -/
def seedCTile (ι : ℕ × Fin 4 → L) : TileType 3 (GluePort L) :=
  mapTile (ι ∘ sideLabel 0) seedcE.tile

/-- The emitted centre's program id decodes to the native `SEEDC` tile for
every scale and word family of the prescribed length. Manifest uniqueness
identifies the centre tile, and the platform index round trip recovers it.
This supplies the physical-id equation needed by `MacroSeedR5Program.census_r5`;
only centre stock membership is used. -/
theorem decodeTileId_r5Tid_centre {platform : TilePlatform 3 L}
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 n)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet) :
    index.decodeTileId (r5Tid index ι n y₀ mask words MacroSeedR5Program.centreRel) =
      seedCTile ι := by
  have hraw : (fullM ι n y₀ mask words).raw
      (MacroSeedR5Decode.placeR5 n y₀ MacroSeedR5Program.centreRel) =
        some (seedCTile ι) := by
    simpa only [move_zero_eq, rotateTile_zero, seedCTile] using
      (raw_fullM_moved (ι := ι) (n := n) (y₀ := y₀) (mask := mask) (words := words)
        hlen (c := ⟨MacroSeedR5Program.centreRel, seedcE.tile⟩)
        (mem_fullM_centre (by simp [centreM])))
  have hstock : seedCTile ι ∈ platform.tileSet :=
    hstockC seedcE.tile (by simp [centreTiles])
  rw [r5Tid, hraw, tidOf_some index hstock,
    index.decodeTileId_of_lt (index.idOf (seedCTile ι) hstock).isLt]
  exact index.tileOf_idOf hstock

/-- Decode precisely the emitted `SEEDC` as the unique target seed tile. -/
noncomputable def seedOfSeedC (code : CanonicalTargetCode 2)
    (hseed : code.seed.length = 1) (ι : ℕ × Fin 4 → L)
    (τ : TileType 3 (GluePort L)) :
    Option (TileType 2 (GluePort code.Label)) :=
  if τ = seedCTile ι then some (code.tileOfId ((code.seed[0]'(by omega)).2)) else none

/-- The actual emitted centre tile decodes to the target seed's tile ID. -/
theorem seedOfSeedC_centre (code : CanonicalTargetCode 2)
    (hseed : code.seed.length = 1) (ι : ℕ × Fin 4 → L) :
    seedOfSeedC code hseed ι (seedCTile ι) =
      some (code.tileOfId ((code.seed[0]'(by omega)).2)) := by
  simp [seedOfSeedC]

/-- Every named seed tile belongs to the actual target-code inventory. -/
theorem seedOfSeedC_names (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (ι : ℕ × Fin 4 → L)
    (τ : TileType 3 (GluePort L)) (t : TileType 2 (GluePort code.Label))
    (h : seedOfSeedC code hseed ι τ = some t) :
    t ∈ (code.system hcode).tileSet := by
  unfold seedOfSeedC at h
  split at h
  · have ht : t = code.tileOfId ((code.seed[0]'(by omega)).2) := by
      exact (Option.some.inj h).symm
    subst t
    rw [code.system_tileSet hcode]
    exact code.tileOfId_mem_tileFinset
      (hcode.tileId_lt (code.seed[0]'(by omega)) (List.getElem_mem (by omega)))
  · cases h

#print axioms seedOfSeedC_centre
#print axioms seedOfSeedC_names
#print axioms decodeTileId_r5Tid_centre

end Tile.Section4.Round3.R5CodeBuilderSeedDecoder
