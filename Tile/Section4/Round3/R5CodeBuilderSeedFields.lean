/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CodeBuilderSeedDecoder
public import Tile.Section4.Round3.MacroSeedR5Support

@[expose] public section


/-!
# Seed residual fields from the emitted R5 program

This is a consumer of installed code data, uniformly in the target code and
its size. The centre id round trip, centre census, and geometric support
discharge the three seed residual fields. It does not construct the common
platform's decoder tables: the emitted SEEDC naming equation remains an
explicit installation obligation.

All-code producer STOP: `R5CodeBuilderTables.R5DecodeTables` has no concrete
common-platform constructor. `R5DecodeTables.toCodeData` and
`R5CodeBuilderSeed.codeDataOfSeed` consume that record; neither supplies it
or its SEEDC naming equation. This theorem therefore changes no count of
unconditionally produced `R5Residuals` fields.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5CodeBuilderSeedFields

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.MacroSeedR5Valid
open Tile.Section4.Round3.MacroSeedR5Glue (mapTile)
open Tile.Section4.Round3.R5CodeBuilderSeedDecoder (seedCTile decodeTileId_r5Tid_centre)

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- For any singleton target seed, an emitted R5 seed whose installed decoder
names SEEDC has all three seed residual fields. The centre's physical tile id
is recovered from the manifest; the remaining cells are handled by the
uniform census and support theorems. No SELECT or race table is synthesized
by this conditional consumer. -/
theorem seedFields_of_emitted (D : R5CodeData platform index code hcode)
    {e : PositionCode × ℕ} (hseed : code.seed = [e])
    (ι : ℕ × Fin 4 → L) (mask : Fin 4 → Bool) (words : Fin 4 → List Bool)
    (hlen : ∀ k, (words k).length = ScaleR5.wordLengthR5 D.n)
    (hstockC : ∀ t ∈ centreTiles mask,
      mapTile (ι ∘ sideLabel 0) t ∈ platform.tileSet)
    (hcenter : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
      ((ReprR5.centerOff D.n i : Fin _) : ℕ))
    (hprog : D.program.seed = MacroSeedR5Program.r5SeedList D.n (e.1.decode 2) mask words
      (r5Tid index ι D.n (e.1.decode 2) mask words MacroSeedR5Program.centreRel)
      (r5Tid index ι D.n (e.1.decode 2) mask words))
    (hseedC : D.seedOf (seedCTile ι) = some (code.tileOfId e.2)) :
    D.representation.represented Paper.GridLayout.slice D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Paper.GridLayout.slice D.anchor D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented D.representation Paper.GridLayout.slice
          D.simulator)
        D.simulator.seedState := by
  apply MacroSeedR5Decode.seedFields_of_census hseed
  · apply MacroSeedR5Program.census_r5 D hcenter hprog
    rw [decodeTileId_r5Tid_centre index ι D.n (e.1.decode 2) mask words hlen hstockC]
    exact hseedC
  · exact MacroSeedR5Support.seedSupport_r5 D hprog hlen

#print axioms seedFields_of_emitted
#check @seedFields_of_emitted

end Tile.Section4.Round3.R5CodeBuilderSeedFields
