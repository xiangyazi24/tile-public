/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.StringDecodeTables
public import Tile.Construction.Seed.CodeBuilderSeedInput
public import Tile.Construction.Seed.CodeBuilderSeedFields
public import Tile.Construction.Seed.CodeBuilderSeed
public import Tile.Construction.Platform.TileNumbering
public import Tile.Construction.Seed.Inventory

@[expose] public section


/-!
# Native code-indexed seed inputs

The unique target seed entry determines the origin, productive-side mask, and
compiled words. The source centre decoder names that entry on the native
platform. Completing the emitted code-data constructor additionally requires
productive-side stock membership for all four frames.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.SeedFields

open Tile.ATAM Tile.Geometry Tile.Simulation

/-- The semantic source-centre decoder names the same entry extracted by the
canonical singleton input. This is the naming premise of the emitted-seed
census, with no independent decoder-installation assumption. -/
theorem seed_names_input (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode hseed).seedOf
        (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
            Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code
          hseed).entry.2) := by
  simp only [Tile.Construction.Native.StringDecodeTables.nativeDecodeTables]
  rw [Tile.Construction.Native.CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre,
    Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf_centre]
  have hs := (Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed).seed_eq
  congr 2
  simp [hs]

/-- Build seed data from an explicit canonical singleton input. -/
noncomputable def nativeSeedDataOfInput (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (input : Tile.Construction.Seed.CodeBuilderSeedInput.Input code)
    (hseed : code.seed = [input.entry]) (scalePred : ℕ)
    (decoder : List (Option ℕ))
    (hstockC : ∀ t ∈ Tile.Construction.Seed.MacroSeedValid.centreTiles (input.mask hcode),
      Tile.Construction.Seed.MacroSeedGlue.mapTile
          (Tile.Construction.Seed.Inventory.runtimeLabel ∘
              Tile.Construction.Seed.MacroSeedValid.sideLabel 0) t ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet)
    (hstockS : ∀ k, input.mask hcode k = true →
      ∀ t, Tile.Construction.Seed.MacroSeedValid.SideKey t →
        Tile.Construction.Seed.MacroSeedGlue.mapTile
            (Tile.Construction.Seed.Inventory.runtimeLabel ∘
                Tile.Construction.Seed.MacroSeedValid.sideLabel k)
            (Tile.ATAM.rotateTile (Tile.Construction.Seed.MacroSeedValid.qt k) t) ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet) :
    Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
        Tile.Construction.Platform.TileNumbering.tileIndex code hcode := by
  have hseedLen : code.seed.length = 1 := by rw [hseed]; rfl
  refine Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed
    (platform := Tile.Construction.Platform.TileNumbering.platform) code hcode
        Tile.Construction.Platform.TileNumbering.tileIndex
    (Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode hseedLen)
    Tile.Construction.Seed.Inventory.runtimeLabel scalePred decoder input.origin
    (input.mask hcode) (input.words hcode)
    ?_ ?_ ?_ ?_
  · exact input.words_length hcode
  · assumption
  · assumption
  · intro a
    change 0 < 1
    exact Nat.zero_lt_one

/-- A native code data value together with the three emitted-seed fields. -/
structure NativeSeedCertified (code : CanonicalTargetCode 2) (hcode : code.Valid) where
  data :
      Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode
  represented : data.representation.represented Tile.Construction.Encoding.GridLayout.slice
      data.simulator.seed = (code.system hcode).seed
  quiescent : data.representation.AnchorDecoded Tile.Construction.Encoding.GridLayout.slice
      data.anchor data.simulator.seed
  blockNear : System.StatewiseHolds data.simulator
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        data.representation Tile.Construction.Encoding.GridLayout.slice data.simulator)
      data.simulator.seedState

/-- The emitted native data is certified at any scale predecessor and decoder. -/
noncomputable def nativeSeedCertifiedOfInput (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (input : Tile.Construction.Seed.CodeBuilderSeedInput.Input code)
    (hseed : code.seed = [input.entry]) (scalePred : ℕ)
    (decoder : List (Option ℕ))
    (hstockC : ∀ t ∈ Tile.Construction.Seed.MacroSeedValid.centreTiles (input.mask hcode),
      Tile.Construction.Seed.MacroSeedGlue.mapTile
          (Tile.Construction.Seed.Inventory.runtimeLabel ∘
              Tile.Construction.Seed.MacroSeedValid.sideLabel 0) t ∈
        Tile.Construction.Platform.TileNumbering.platform.tileSet)
    (hstockS : ∀ k, input.mask hcode k = true →
      ∀ t, Tile.Construction.Seed.MacroSeedValid.SideKey t →
        Tile.Construction.Seed.MacroSeedGlue.mapTile
            (Tile.Construction.Seed.Inventory.runtimeLabel ∘
                Tile.Construction.Seed.MacroSeedValid.sideLabel k)
            (Tile.ATAM.rotateTile (Tile.Construction.Seed.MacroSeedValid.qt k) t) ∈
          Tile.Construction.Platform.TileNumbering.platform.tileSet) :
              NativeSeedCertified code hcode := by
  let D : Tile.Construction.Model.Witness.R5CodeData
      Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode := by
    refine nativeSeedDataOfInput code hcode input hseed scalePred decoder ?_ ?_
    · assumption
    · assumption
  have hDn : D.n = code.tiles.length := by rfl
  have hlenD : ∀ k, (input.words hcode k).length = Tile.Construction.Model.Scale.wordLengthR5
      D.n := by
    intro k
    rw [hDn]
    exact input.words_length hcode k
  have hcenterD : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
      ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : ℕ) := by
    intro i
    rfl
  have hprogD : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n
      (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)
      (Tile.Construction.Seed.MacroSeedValid.r5Tid
          Tile.Construction.Platform.TileNumbering.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n
        (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)
        Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (Tile.Construction.Seed.MacroSeedValid.r5Tid
          Tile.Construction.Platform.TileNumbering.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n
        (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)) := by
    rfl
  have hseedCD : D.seedOf (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
      Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId input.entry.2) := by
    have hseedLen : code.seed.length = 1 := by rw [hseed]; rfl
    change (Tile.Construction.Native.StringDecodeTables.nativeDecodeTables code hcode
        hseedLen).seedOf
      (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
          Tile.Construction.Seed.Inventory.runtimeLabel) =
        some (code.tileOfId input.entry.2)
    rw [Tile.Construction.Native.StringDecodeTables.nativeDecodeTables]
    rw [Tile.Construction.Native.CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre]
    change Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf code hseedLen
      Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre =
          some (code.tileOfId input.entry.2)
    rw [Tile.Construction.Native.CommonSeedSourceDecoder.sourceSeedOf_centre]
    congr 2
    simp [hseed]
  have h : D.representation.represented Tile.Construction.Encoding.GridLayout.slice
      D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Tile.Construction.Encoding.GridLayout.slice D.anchor
          D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (Tile.Blocks.DynamicalObligations.BlockNearRepresented
          D.representation Tile.Construction.Encoding.GridLayout.slice D.simulator)
        D.simulator.seedState := by
    refine Tile.Construction.Seed.CodeBuilderSeedFields.seedFields_of_emitted (D := D)
      (e := input.entry) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hseed
    · exact Tile.Construction.Seed.Inventory.runtimeLabel
    · exact input.mask hcode
    · exact input.words hcode
    · exact hlenD
    · assumption
    · exact hcenterD
    · exact hprogD
    · exact hseedCD
  exact ⟨D, h.1, h.2.1, h.2.2⟩

#print axioms seed_names_input
#print axioms nativeSeedCertifiedOfInput

end Tile.Construction.Native.SeedFields
