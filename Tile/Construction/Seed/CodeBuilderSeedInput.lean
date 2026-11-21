/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.Input

@[expose] public section


/-!
# Canonical inputs of a code-indexed R5 seed

The singleton target seed fixes its location and tile identifier. The existing
word compiler then fixes the four productive-side flags and carried words at
the actual code length. This layer needs no installed-family assumptions.
It does not supply platform stock membership or common-alphabet classifiers.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderSeedInput

open Tile.Geometry Tile.Simulation

/-- The unique entry of the target seed, with its equality to the entire seed.
No independent origin, tile identifier, or branch mask is supplied. -/
structure Input (code : CanonicalTargetCode 2) where
  entry : PositionCode × ℕ
  seed_eq : code.seed = [entry]

/-- Extract the unique entry from the headline's singleton-seed hypothesis.
The number of target tile types is unrestricted. -/
def ofSingleton (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) :
    Input code := by
  cases hs : code.seed with
  | nil => simp [hs] at hseed
  | cons e rest =>
    cases rest with
    | nil => exact ⟨e, hs⟩
    | cons e' rest => simp [hs] at hseed

namespace Input

variable {code : CanonicalTargetCode 2}

/-- The target seed's macroblock origin, with no fixed-origin restriction. -/
def origin (input : Input code) : Position 2 := input.entry.1.decode 2

/-- The target tile identifier carried by the sole seed entry. -/
def tileId (input : Input code) : ℕ := input.entry.2

/-- The productive-side mask compiled from the seed tile's binding table. -/
def mask (input : Input code) (hcode : code.Valid) : Fin 4 → Bool :=
  Tile.Construction.Seed.Input.r5Mask code hcode input.tileId

/-- The branch words use the actual number of target tile types. -/
def words (input : Input code) (hcode : code.Valid) : Fin 4 → List Bool :=
  Tile.Construction.Seed.Input.r5SeedWords code hcode code.tiles.length input.tileId

/-- Validity of the target code bounds the extracted identifier. -/
theorem tileId_lt (input : Input code) (hcode : code.Valid) :
    input.tileId < code.tiles.length := by
  apply hcode.tileId_lt input.entry
  rw [input.seed_eq]
  exact List.mem_cons_self

/-- Every compiled branch word has the length required by `codeDataOfSeed`.
This is the existing generic word-length theorem, specialized only by the
defining equality between the size parameter and the code length. -/
theorem words_length (input : Input code) (hcode : code.Valid) (k : Fin 4) :
    (input.words hcode k).length = Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length :=
  Tile.Construction.Seed.Input.r5SeedWords_length code hcode code.tiles.length input.tileId rfl k

end Input

#print axioms ofSingleton
#print axioms Input.tileId_lt
#print axioms Input.words_length

end Tile.Construction.Seed.CodeBuilderSeedInput
