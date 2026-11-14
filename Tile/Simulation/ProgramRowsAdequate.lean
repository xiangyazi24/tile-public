/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.PlatformSymbolTable
import Tile.Simulation.CanonicalProgram

/-!
# Adequacy of a program whose decoder table is generated from a rank decoder

A table compiler emits the complete decoder table `rowsOf index s row`
generated from a rank decoder `row`.  This module reduces `ProgramAdequate` for
such a program to three facts about the rank decoder and one semantic
simulation:

* `hout`: every output of `row` is an in-range target tile id;
* `hagree`: on every block content that uses only the platform,
  `decodeOutput code (row (blockRank B))` equals a given valid representation
  `R` (the semantic decoder of the construction);
* `hsim`: `R` simulates the target from the program's initialized system.

Decoder validity (complete length, output bounds, monotonicity under arbitrary
raw extension) follows from normalization (`ProgramNormalization`): the table
decode of any content is `R.decode` of its normalization, and normalization is
monotone.  Full simulation transfers to the table representation because every
legal simulator state uses only the platform, where normalization is the
identity.  The scale is passed as `program.scale = s`, so a construction whose
semantic scale is not syntactically `scalePred + 1` applies directly.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

namespace ProgramData

variable {d targetDim : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- The table decode of any content is the semantic decode of its
normalization. -/
theorem decodeBlock_eq_of_rows (program : ProgramData)
    (index : PlatformTileIndex platform) (code : CanonicalTargetCode targetDim)
    (row : ℕ → Option ℕ)
    (hdecoder : program.decoder = rowsOf index program.scale row)
    (R : Blocks.Representation d targetDim program.scale
      (TileType d (GluePort Label)) (TileType targetDim (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content d program.scale (TileType d (GluePort Label)),
      UsesOnly platform.tileSet B →
        decodeOutput code (row (index.blockRank program.scale B)) = R.decode B)
    (B : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    program.decodeBlock index code B = R.decode (normalize index program.scale B) := by
  rw [← decodeBlock_normalize program index code B,
    decodeBlock_of_rowsOf program index code row hdecoder]
  exact hagree _ (normalize_usesOnly index program.scale B)

/-- Decoder validity of a generated table. -/
theorem decoderValid_of_rows (program : ProgramData)
    (index : PlatformTileIndex platform) (code : CanonicalTargetCode targetDim)
    (row : ℕ → Option ℕ)
    (hdecoder : program.decoder = rowsOf index program.scale row)
    (hout : ∀ rank targetId, row rank = some targetId →
      targetId < code.tiles.length)
    (R : Blocks.Representation d targetDim program.scale
      (TileType d (GluePort Label)) (TileType targetDim (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content d program.scale (TileType d (GluePort Label)),
      UsesOnly platform.tileSet B →
        decodeOutput code (row (index.blockRank program.scale B)) = R.decode B) :
    program.DecoderValid index code where
  length_eq := by rw [hdecoder, rowsOf_length]
  output_lt := by
    intro output houtput targetId heq
    rw [hdecoder] at houtput
    obtain ⟨rank, _, hrow⟩ := mem_rowsOf index program.scale row houtput
    exact hout rank targetId (hrow.trans heq)
  mono := by
    intro small large hsub tile hsmall
    rw [decodeBlock_eq_of_rows program index code row hdecoder R hagree] at hsmall ⊢
    exact R.valid (normalize_mono index program.scale hsub) hsmall

/-- **Adequacy of a generated table program.** -/
theorem programAdequate_of_rows (program : ProgramData)
    (index : PlatformTileIndex platform) (temperature : ℕ)
    (htemperature : 0 < temperature) (slice : Blocks.SliceEmbedding targetDim d)
    (code : CanonicalTargetCode targetDim) (hcode : code.Valid)
    (row : ℕ → Option ℕ) {s : ℕ+} (hs : program.scale = s)
    (hdecoder : program.decoder = rowsOf index s row)
    (hout : ∀ rank targetId, row rank = some targetId →
      targetId < code.tiles.length)
    (R : Blocks.Representation d targetDim s
      (TileType d (GluePort Label)) (TileType targetDim (GluePort code.Label)))
    (hagree : ∀ B : Blocks.Content d s (TileType d (GluePort Label)),
      UsesOnly platform.tileSet B →
        decodeOutput code (row (index.blockRank s B)) = R.decode B)
    (hseedValid : program.SeedValid index temperature)
    (hsim : Simulates R slice
      (program.system index temperature htemperature hseedValid) (code.system hcode)) :
    ProgramAdequate platform index temperature htemperature slice code hcode program := by
  subst hs
  have hvalid := decoderValid_of_rows program index code row hdecoder hout R hagree
  refine ⟨hseedValid, hvalid, ?_⟩
  apply simulates_congr_on_usesOnly _ hsim
  intro B hB
  change program.decodeBlock index code B = R.decode B
  rw [decodeBlock_eq_of_rows program index code row hdecoder R hagree B,
    normalize_eq index program.scale B hB]

end ProgramData

#print axioms ProgramData.decodeBlock_eq_of_rows
#print axioms ProgramData.decoderValid_of_rows
#print axioms ProgramData.programAdequate_of_rows

end Simulation
end Tile
