/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5DecodeTables
public import Tile.Section4.Round3.MacroSeedR5Valid

@[expose] public section


/-!
# Code-indexed R5 macroseed producer

This specializes the existing emitted program and its validity theorem to the
actual target code length. The decoder, mask, words, platform stock, label map,
and positive glues are explicit construction inputs; the final platform does
not yet supply them from the code alone.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CodeBuilderSeed

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.MacroSeedR5Valid
open Tile.Section4.Round3.MacroSeedR5Glue (mapTile)
open Tile.Section4.Round3.R5CodeBuilderTables

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}

/-- The existing emitted macroseed, indexed by the actual code length. -/
noncomputable def codeSeedProgram (code : CanonicalTargetCode 2)
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (scalePred : ℕ) (decoder : List (Option ℕ)) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool) : ProgramData :=
  r5ValidProgram scalePred decoder index ι code.tiles.length y₀ mask words

/-- Reuse the native seed certificate; no new seed stability proof is needed. -/
theorem codeSeedProgram_valid (code : CanonicalTargetCode 2)
    (index : PlatformTileIndex platform) (ι : ℕ × Fin 4 → L)
    (scalePred : ℕ) (decoder : List (Option ℕ)) (y₀ : Position 2)
    (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 code.tiles.length)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)
    (hglue : ∀ a, 0 < platform.glue.strength (ι a)) :
    (codeSeedProgram code index ι scalePred decoder y₀ mask words).SeedValid index 1 := by
  exact r5Seed_valid (platform := platform) (index := index) (ι := ι)
    (n := code.tiles.length) (y₀ := y₀) (mask := mask) (words := words)
    hlen hstockC hstockS scalePred decoder hglue

/-- Combine the code-sized emitted seed with supplied native decoder tables. -/
noncomputable def codeDataOfSeed (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (index : PlatformTileIndex platform) (D : R5DecodeTables (L := L) code hcode)
    (ι : ℕ × Fin 4 → L) (scalePred : ℕ) (decoder : List (Option ℕ))
    (y₀ : Position 2) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 code.tiles.length)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hstockS : ∀ k, mask k = true → ∀ t, SideKey t →
      mapTile (ι ∘ sideLabel k) (rotateTile (qt k) t) ∈ platform.tileSet)
    (hglue : ∀ a, 0 < platform.glue.strength (ι a)) :
    Tile.Section4.Round3.R5Witness.R5CodeData platform index code hcode :=
  D.toCodeData index (codeSeedProgram code index ι scalePred decoder y₀ mask words)
    (codeSeedProgram_valid code index ι scalePred decoder y₀ mask words
      hlen hstockC hstockS hglue)

#print axioms codeSeedProgram_valid
#print axioms codeDataOfSeed

end Tile.Section4.Round3.R5CodeBuilderSeed
