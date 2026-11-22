/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.MacroSeedValid
public import Tile.Simulation.CanonicalTarget

@[expose] public section


/-!
# Builder Step 2: seed-centre decoder from the emitted SEEDC tile

For a one-tile target seed, the emitted native `SEEDC` tile decodes to that
seed tile. The source tile is exactly the one mapped into the Step 3 emitted
macroseed. The common platform label map remains an explicit input.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedDecoder

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Seed.MacroSeedValid
open Tile.Construction.Seed.MacroSeedGlue (mapTile)

variable {L : Type} [DecidableEq L]

/-- The exact emitted `SEEDC` tile after the source-side label map. -/
def seedCTile (ι : ℕ × Fin 4 → L) : TileType 3 (GluePort L) :=
  mapTile (ι ∘ sideLabel 0) seedcE.tile

/-- The emitted centre's program id decodes to the native `SEEDC` tile for
every scale and word family of the prescribed length. Manifest uniqueness
identifies the centre tile, and the platform index round trip recovers it.
This supplies the physical-id equation needed by
`Tile.Construction.Seed.MacroSeedProgram.census_r5`; only centre stock membership is used. -/
theorem decodeTileId_r5Tid_centre {platform : TilePlatform 3 L}
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (n : ℕ) (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = Tile.Construction.Model.Scale.wordLengthR5 n)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet) :
    index.decodeTileId
        (r5Tid index ι n y₀ mask words Tile.Construction.Seed.MacroSeedProgram.centreRel) =
      seedCTile ι := by
  have hraw : (fullM ι n y₀ mask words).raw
      (Tile.Construction.Seed.MacroSeedDecode.placeR5 n y₀
          Tile.Construction.Seed.MacroSeedProgram.centreRel) =
        some (seedCTile ι) := by
    simpa only [move_zero_eq, Tile.Construction.Native.rotateTile_zero, seedCTile] using
      (raw_fullM_moved (ι := ι) (n := n) (y₀ := y₀) (mask := mask) (words := words)
        hlen (c := ⟨Tile.Construction.Seed.MacroSeedProgram.centreRel, seedcE.tile⟩)
        (mem_fullM_centre (by simp [centreM])))
  have hstock : seedCTile ι ∈ platform.tileSet :=
    hstockC seedcE.tile (by simp [centreTiles])
  rw [r5Tid, hraw, tidOf_some index hstock,
    index.decodeTileId_of_lt (index.idOf (seedCTile ι) hstock).isLt]
  exact index.tileOf_idOf hstock

#print axioms decodeTileId_r5Tid_centre

end Tile.Construction.Seed.CodeBuilderSeedDecoder
