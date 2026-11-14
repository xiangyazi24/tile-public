/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeDecodeTables
public import Tile.Section4.Round3.R5CodeBuilderSeedInput
public import Tile.Section4.Round3.R5CodeBuilderSeedFields
public import Tile.Section4.Round3.R5CodeBuilderSeed
public import Tile.Section4.U4.R5Platform
public import Tile.Section4.U4.R5SeedInventory

@[expose] public section


/-!
# Native code-indexed seed inputs

The unique target seed entry determines the origin, productive-side mask, and
compiled words. The source centre decoder names that entry on the native
platform. Completing the emitted code-data constructor additionally requires
productive-side stock membership for all four frames.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeSeedFields

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4

/-- The semantic source-centre decoder names the same entry extracted by the
canonical singleton input. This is the naming premise of the emitted-seed
census, with no independent decoder-installation assumption. -/
theorem seed_names_input (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    (R5NativeDecodeTables.nativeDecodeTables code hcode hseed).seedOf
        (R5CodeBuilderSeedDecoder.seedCTile R5SeedInventory.runtimeLabel) =
      some (code.tileOfId (R5CodeBuilderSeedInput.ofSingleton code hseed).entry.2) := by
  simp only [R5NativeDecodeTables.nativeDecodeTables]
  rw [R5CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre,
    R5CommonSeedSourceDecoder.sourceSeedOf_centre]
  have hs := (R5CodeBuilderSeedInput.ofSingleton code hseed).seed_eq
  congr 2
  simp [hs]

/-- Build seed data from an explicit canonical singleton input. -/
noncomputable def nativeSeedDataOfInput (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (input : R5CodeBuilderSeedInput.Input code)
    (hseed : code.seed = [input.entry]) (scalePred : ℕ)
    (decoder : List (Option ℕ))
    (hstockC : ∀ t ∈ MacroSeedR5Valid.centreTiles (input.mask hcode),
      MacroSeedR5Glue.mapTile
          (R5SeedInventory.runtimeLabel ∘ MacroSeedR5Valid.sideLabel 0) t ∈
        R5Platform.platform.tileSet)
    (hstockS : ∀ k, input.mask hcode k = true →
      ∀ t, MacroSeedR5Valid.SideKey t →
        MacroSeedR5Glue.mapTile
            (R5SeedInventory.runtimeLabel ∘ MacroSeedR5Valid.sideLabel k)
            (Tile.ATAM.rotateTile (MacroSeedR5Valid.qt k) t) ∈
          R5Platform.platform.tileSet) :
    R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode := by
  have hseedLen : code.seed.length = 1 := by rw [hseed]; rfl
  refine R5CodeBuilderSeed.codeDataOfSeed
    (platform := R5Platform.platform) code hcode R5Platform.tileIndex
    (R5NativeDecodeTables.nativeDecodeTables code hcode hseedLen)
    R5SeedInventory.runtimeLabel scalePred decoder input.origin
    (input.mask hcode) (input.words hcode)
    ?_ ?_ ?_ ?_
  · exact input.words_length hcode
  · assumption
  · assumption
  · intro a
    change 0 < 1
    exact Nat.zero_lt_one

/-- Native code data for the emitted all-code seed, uniformly in scale and decoder. -/
noncomputable def nativeSeedData (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ))
    (hstockC : ∀ t ∈ MacroSeedR5Valid.centreTiles
        ((R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode),
      MacroSeedR5Glue.mapTile
          (R5SeedInventory.runtimeLabel ∘ MacroSeedR5Valid.sideLabel 0) t ∈
        R5Platform.platform.tileSet)
    (hstockS : ∀ k,
      (R5CodeBuilderSeedInput.ofSingleton code hseed).mask hcode k = true →
      ∀ t, MacroSeedR5Valid.SideKey t →
        MacroSeedR5Glue.mapTile
            (R5SeedInventory.runtimeLabel ∘ MacroSeedR5Valid.sideLabel k)
            (Tile.ATAM.rotateTile (MacroSeedR5Valid.qt k) t) ∈
          R5Platform.platform.tileSet) :
    R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode := by
  refine nativeSeedDataOfInput code hcode
    (R5CodeBuilderSeedInput.ofSingleton code hseed)
    (R5CodeBuilderSeedInput.ofSingleton code hseed).seed_eq
    scalePred decoder ?_ ?_
  · assumption
  · assumption

/-- A native code data value together with the three emitted-seed fields. -/
structure NativeSeedCertified (code : CanonicalTargetCode 2) (hcode : code.Valid) where
  data : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode
  represented : data.representation.represented Paper.GridLayout.slice
      data.simulator.seed = (code.system hcode).seed
  quiescent : data.representation.AnchorDecoded Paper.GridLayout.slice
      data.anchor data.simulator.seed
  blockNear : System.StatewiseHolds data.simulator
      (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented
        data.representation Paper.GridLayout.slice data.simulator)
      data.simulator.seedState

/-- The emitted native data is certified at any scale predecessor and decoder. -/
noncomputable def nativeSeedCertifiedOfInput (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (input : R5CodeBuilderSeedInput.Input code)
    (hseed : code.seed = [input.entry]) (scalePred : ℕ)
    (decoder : List (Option ℕ))
    (hstockC : ∀ t ∈ MacroSeedR5Valid.centreTiles (input.mask hcode),
      MacroSeedR5Glue.mapTile
          (R5SeedInventory.runtimeLabel ∘ MacroSeedR5Valid.sideLabel 0) t ∈
        R5Platform.platform.tileSet)
    (hstockS : ∀ k, input.mask hcode k = true →
      ∀ t, MacroSeedR5Valid.SideKey t →
        MacroSeedR5Glue.mapTile
            (R5SeedInventory.runtimeLabel ∘ MacroSeedR5Valid.sideLabel k)
            (Tile.ATAM.rotateTile (MacroSeedR5Valid.qt k) t) ∈
          R5Platform.platform.tileSet) : NativeSeedCertified code hcode := by
  let D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode := by
    refine nativeSeedDataOfInput code hcode input hseed scalePred decoder ?_ ?_
    · assumption
    · assumption
  have hDn : D.n = code.tiles.length := by rfl
  have hlenD : ∀ k, (input.words hcode k).length = ScaleR5.wordLengthR5 D.n := by
    intro k
    rw [hDn]
    exact input.words_length hcode k
  have hcenterD : ∀ i, ((D.center i : Fin D.scale) : ℕ) =
      ((ReprR5.centerOff D.n i : Fin _) : ℕ) := by
    intro i
    rfl
  have hprogD : D.program.seed = MacroSeedR5Program.r5SeedList D.n
      (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)
      (MacroSeedR5Valid.r5Tid R5Platform.tileIndex R5SeedInventory.runtimeLabel D.n
        (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)
        MacroSeedR5Program.centreRel)
      (MacroSeedR5Valid.r5Tid R5Platform.tileIndex R5SeedInventory.runtimeLabel D.n
        (input.entry.1.decode 2) (input.mask hcode) (input.words hcode)) := by
    rfl
  have hseedCD : D.seedOf (R5CodeBuilderSeedDecoder.seedCTile R5SeedInventory.runtimeLabel) =
      some (code.tileOfId input.entry.2) := by
    have hseedLen : code.seed.length = 1 := by rw [hseed]; rfl
    change (R5NativeDecodeTables.nativeDecodeTables code hcode hseedLen).seedOf
      (R5CodeBuilderSeedDecoder.seedCTile R5SeedInventory.runtimeLabel) =
        some (code.tileOfId input.entry.2)
    rw [R5NativeDecodeTables.nativeDecodeTables]
    rw [R5CommonSeedSourceDecoder.seedCTile_runtimeLabel_eq_sourceCentre]
    change R5CommonSeedSourceDecoder.sourceSeedOf code hseedLen
      R5CommonSeedSourceDecoder.sourceCentre = some (code.tileOfId input.entry.2)
    rw [R5CommonSeedSourceDecoder.sourceSeedOf_centre]
    congr 2
    simp [hseed]
  have h : D.representation.represented Paper.GridLayout.slice D.simulator.seed =
        (code.system hcode).seed ∧
      D.representation.AnchorDecoded Paper.GridLayout.slice D.anchor D.simulator.seed ∧
      System.StatewiseHolds D.simulator
        (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented
          D.representation Paper.GridLayout.slice D.simulator)
        D.simulator.seedState := by
    refine R5CodeBuilderSeedFields.seedFields_of_emitted (D := D)
      (e := input.entry) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hseed
    · exact R5SeedInventory.runtimeLabel
    · exact input.mask hcode
    · exact input.words hcode
    · exact hlenD
    · assumption
    · exact hcenterD
    · exact hprogD
    · exact hseedCD
  exact ⟨D, h.1, h.2.1, h.2.2⟩

/-- The certified native seed represents the target seed. -/
theorem nativeSeedRepresented (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (P : NativeSeedCertified code hcode) :
    P.data.representation.represented Paper.GridLayout.slice P.data.simulator.seed =
      (code.system hcode).seed := P.represented

/-- The certified native seed decodes at its anchor. -/
theorem nativeSeedQuiescent (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (P : NativeSeedCertified code hcode) :
    P.data.representation.AnchorDecoded Paper.GridLayout.slice P.data.anchor
      P.data.simulator.seed := P.quiescent

/-- The certified native seed satisfies the represented block condition. -/
theorem nativeSeedBlockNear (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (P : NativeSeedCertified code hcode) :
    System.StatewiseHolds P.data.simulator
      (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented
        P.data.representation Paper.GridLayout.slice P.data.simulator)
      P.data.simulator.seedState := P.blockNear

#print axioms seed_names_input
#print axioms nativeSeedData
#print axioms nativeSeedCertifiedOfInput
#print axioms nativeSeedRepresented
#print axioms nativeSeedQuiescent
#print axioms nativeSeedBlockNear

end Tile.Section4.Round3.R5NativeSeedFields
