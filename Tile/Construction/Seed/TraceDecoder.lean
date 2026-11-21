/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.ProgramDecoderCertificate

/-!
# The paper's trace decoder as a runtime decoder table

The paper's §4.2.8 macroblock decoder is a *trace* reader: a supertile decodes
to a target tile exactly when some side's probe owns the block centre and that
side's selection row has completed on a target tile id.  This module compiles
that two-reader semantics into the literal `ProgramData.decoder` table indexed
by the platform's mixed-radix block rank, proves the reflected `DecoderValid`
contract, and identifies `ProgramData.decodeBlock` with the trace window
function on *every* raw block content — including blocks holding foreign
tiles.

The consequence is hypothesis H1 of `Tile.Section4.Paper.C7Assembly`'s
`SupertileSemantics` bundle, discharged generically: `decode_iff_semantics`
has literally the shape of the `decode_iff` field, with the bundle's
`selectionComplete` instantiated as `selectionTile`, the target-tile view of
the trace reader.  No gadget geometry appears here; a concrete gadget supplies
a `TraceReaders` and gets its decoder, its validity certificate and H1 back.

The two `_symbols` clauses of `TraceReaders` are what make the compilation
exact.  The canonical rank realization `ProgramData.contentOfRank` rebuilds a
content only up to the platform symbol vector — foreign occupants collapse to
vacancy — so a reader may be compiled faithfully iff it factors through
`PlatformTileIndex.symbolOf`.  This is the abstract form of the precedent's
`decode_contentOfRank_blockRankFin` in
`Tile.Simulation.CommitPatternProgramDecoder`, where the same invariance is
instead *derived* from the commit pattern reading three fixed inventory roles.

This layer contains no assembly dynamics and no gadget: it is the decoder
compiler for trace readers and nothing else.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.TraceDecoder

open Tile.ATAM
open Tile.Simulation

universe v

variable {d targetDim : ℕ}
variable {Label : Type v} [DecidableEq Label]
variable {platform : TilePlatform d Label}

/-- The simulator-side tile type of the fixed platform. -/
abbrev SimTile (d : ℕ) (Label : Type v) := TileType d (GluePort Label)

/-- The target tile named by a canonical target code id. -/
def decodedTile (code : CanonicalTargetCode targetDim)
    (i : Fin code.tiles.length) : TileType targetDim (GluePort code.Label) :=
  code.decodeTile (code.tiles[(i : ℕ)]'i.isLt)

/-! ## 1. Trace readers -/

/-- The paper's block-level trace readers, abstract in the side alphabet.

`centerOwner` reads the centre cell, `selectionComplete` reads one side's
selection row.  The two monotonicity clauses say a completed reading is
permanent under content extension — the physical content of "cells are never
overwritten once written".  The two `_symbols` clauses say both readers see
only the platform symbol vector of a block, which is exactly the resolution
of `PlatformTileIndex.blockRank`: readers must be blind to foreign occupants
and read inventory occupants only through the platform numbering. -/
structure TraceReaders (index : PlatformTileIndex platform) (scale : ℕ+)
    (code : CanonicalTargetCode targetDim) (Side : Type) where
  /-- Which side's probe currently owns the block centre. -/
  centerOwner : Blocks.Content d scale (SimTile d Label) → Option Side
  /-- The completed selection row of one side and the target tile id it
  selects; `none` while that row is incomplete. -/
  selectionComplete : Blocks.Content d scale (SimTile d Label) → Side →
    Option (Fin code.tiles.length)
  /-- A settled centre owner survives every content extension. -/
  centerOwner_mono :
    ∀ {small large : Blocks.Content d scale (SimTile d Label)},
      Configuration.IsSubconfiguration small large →
        ∀ s, centerOwner small = some s → centerOwner large = some s
  /-- A completed selection row survives every content extension. -/
  selectionComplete_mono :
    ∀ {small large : Blocks.Content d scale (SimTile d Label)},
      Configuration.IsSubconfiguration small large →
        ∀ s i, selectionComplete small s = some i →
          selectionComplete large s = some i
  /-- The centre reader factors through the platform symbol vector. -/
  centerOwner_symbols :
    ∀ c₁ c₂ : Blocks.Content d scale (SimTile d Label),
      (∀ cell, index.symbolOf (c₁ cell) = index.symbolOf (c₂ cell)) →
        centerOwner c₁ = centerOwner c₂
  /-- The selection reader factors through the platform symbol vector. -/
  selectionComplete_symbols :
    ∀ c₁ c₂ : Blocks.Content d scale (SimTile d Label),
      (∀ cell, index.symbolOf (c₁ cell) = index.symbolOf (c₂ cell)) →
        selectionComplete c₁ = selectionComplete c₂

variable {index : PlatformTileIndex platform} {scale : ℕ+}
variable {code : CanonicalTargetCode targetDim} {Side : Type}

/-- The trace window function: the block decodes to the tile id selected by
the row of whichever side owns the centre. -/
def traceDecode (R : TraceReaders index scale code Side)
    (content : Blocks.Content d scale (SimTile d Label)) :
    Option (Fin code.tiles.length) :=
  (R.centerOwner content).bind fun s => R.selectionComplete content s

/-- The target-tile view of the selection reader.  This is the field the
`SupertileSemantics` bundle calls `selectionComplete`. -/
def selectionTile (R : TraceReaders index scale code Side)
    (content : Blocks.Content d scale (SimTile d Label)) (s : Side) :
    Option (TileType targetDim (GluePort code.Label)) :=
  (R.selectionComplete content s).map (decodedTile code)

/-- The complete runtime decoder table compiled from a pair of trace
readers: one entry per block rank, holding the trace window's tile id at that
rank's canonical realization. -/
def traceRows (index : PlatformTileIndex platform) (scale : ℕ+)
    (R : TraceReaders index scale code Side) : List (Option ℕ) :=
  List.ofFn fun rank : Fin (index.tableLength scale) =>
    (traceDecode R (ProgramData.contentOfRank index scale rank)).map Fin.val

@[simp]
theorem traceRows_length (index : PlatformTileIndex platform) (scale : ℕ+)
    (R : TraceReaders index scale code Side) :
    (traceRows index scale R).length = index.tableLength scale := by
  simp [traceRows]

@[simp]
theorem traceRows_getD (index : PlatformTileIndex platform) (scale : ℕ+)
    (R : TraceReaders index scale code Side)
    (rank : Fin (index.tableLength scale)) :
    (traceRows index scale R).getD rank.1 none =
      (traceDecode R (ProgramData.contentOfRank index scale rank)).map
        Fin.val := by
  simp [traceRows, rank.isLt]

/-! ## 2. The canonical rank round trip -/

/-- The canonical realization of a content's own rank has that content's
symbol vector.  This is the precedent's `symbol_eq` step inside
`Tile.Simulation.CommitPatternProgramDecoder.contentOfRank_blockRankFin_eq_some_iff`,
isolated because trace readers consume it directly. -/
theorem symbolOf_contentOfRank_blockRankFin
    (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (SimTile d Label))
    (offset : Blocks.Offset d scale) :
    index.symbolOf (ProgramData.contentOfRank index scale
        (ProgramData.blockRankFin index scale content) offset) =
      index.symbolOf (content offset) := by
  rw [ProgramData.symbolOf_contentOfRank,
    ProgramData.symbolsAtRank_blockRankFin]
  simp

/-- Trace readers survive the canonical rank round trip, so the compiled
table has the intended semantics on raw contents holding foreign tiles. -/
theorem traceDecode_contentOfRank_blockRankFin
    (R : TraceReaders index scale code Side)
    (content : Blocks.Content d scale (SimTile d Label)) :
    traceDecode R (ProgramData.contentOfRank index scale
        (ProgramData.blockRankFin index scale content)) =
      traceDecode R content := by
  unfold traceDecode
  rw [R.centerOwner_symbols _ content
      (symbolOf_contentOfRank_blockRankFin index scale content),
    R.selectionComplete_symbols _ content
      (symbolOf_contentOfRank_blockRankFin index scale content)]

/-! ## 3. The compiled table computes the trace window -/

variable {program : ProgramData}

/-- Reading the compiled table at a finite rank returns the trace window of
that rank's canonical realization. -/
theorem decodeAtRank_trace (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    (rank : Fin (index.tableLength program.scale)) :
    ProgramData.decodeAtRank program index code rank =
      (traceDecode R
        (ProgramData.contentOfRank index program.scale rank)).map
          (decodedTile code) := by
  unfold ProgramData.decodeAtRank
  rw [hrows, traceRows_getD index program.scale R rank]
  cases hfind : traceDecode R
      (ProgramData.contentOfRank index program.scale rank) with
  | none => simp [ProgramData.decodeOutput]
  | some i => simp [ProgramData.decodeOutput, decodedTile, i.isLt]

/-- The compiled table has exactly the trace window's semantics on every raw
macroblock, including blocks containing foreign tiles. -/
theorem decodeBlock_trace (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    (content : Blocks.Content d program.scale (SimTile d Label)) :
    program.decodeBlock index code content =
      (traceDecode R content).map (decodedTile code) := by
  calc
    program.decodeBlock index code content =
        ProgramData.decodeAtRank program index code
          (ProgramData.blockRankFin index program.scale content) :=
      (ProgramData.decodeAtRank_blockRankFin program index code content).symm
    _ = (traceDecode R (ProgramData.contentOfRank index program.scale
          (ProgramData.blockRankFin index program.scale content))).map
            (decodedTile code) :=
      decodeAtRank_trace R hrows _
    _ = (traceDecode R content).map (decodedTile code) := by
      rw [traceDecode_contentOfRank_blockRankFin R content]

/-! ## 4. Validity of the compiled table -/

/-- The trace window is monotone under content extension: both readers are. -/
theorem traceDecode_mono (R : TraceReaders index scale code Side)
    {small large : Blocks.Content d scale (SimTile d Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    {i : Fin code.tiles.length} (hsmall : traceDecode R small = some i) :
    traceDecode R large = some i := by
  unfold traceDecode at hsmall ⊢
  cases hcenter : R.centerOwner small with
  | none => rw [hcenter] at hsmall; exact absurd hsmall (by simp)
  | some s =>
      rw [hcenter] at hsmall
      rw [R.centerOwner_mono hsub s hcenter]
      exact R.selectionComplete_mono hsub s i hsmall

/-- Semantic monotonicity of the compiled block decoder. -/
theorem decodeBlock_mono (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    {small large : Blocks.Content d program.scale (SimTile d Label)}
    (hsub : Configuration.IsSubconfiguration small large)
    {tile : TileType targetDim (GluePort code.Label)}
    (hsmall : program.decodeBlock index code small = some tile) :
    program.decodeBlock index code large = some tile := by
  rw [decodeBlock_trace R hrows] at hsmall ⊢
  cases hfind : traceDecode R small with
  | none => rw [hfind] at hsmall; exact absurd hsmall (by simp)
  | some i =>
      rw [hfind] at hsmall
      rw [traceDecode_mono R hsub hfind]
      exact hsmall

/-- The reflected finite rank-monotonicity check passes for a compiled trace
table, so `ProgramData.decoderCheckB` is available as an alternative route to
validity. -/
theorem traceRankMonotone (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R) :
    ProgramData.RankMonotone program index code := by
  refine (ProgramData.rankMonotone_iff_mono program index code).mpr ?_
  intro small large hsub tile hdecode
  exact decodeBlock_mono R hrows hsub hdecode

/-- A compiled trace table is a valid runtime decoder table. -/
theorem traceDecoderValid (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R) :
    program.DecoderValid index code := by
  refine { length_eq := ?_, output_lt := ?_, mono := ?_ }
  · rw [hrows]
    exact traceRows_length index program.scale R
  · intro output houtput targetId houtputEq
    subst houtputEq
    rw [hrows, traceRows, List.mem_ofFn] at houtput
    rcases houtput with ⟨rank, hentry⟩
    cases hfind : traceDecode R
        (ProgramData.contentOfRank index program.scale rank) with
    | none => rw [hfind] at hentry; exact absurd hentry (by simp)
    | some i =>
        rw [hfind] at hentry
        simp only [Option.map_some, Option.some.injEq] at hentry
        rw [← hentry]
        exact i.isLt
  · exact (ProgramData.rankMonotone_iff_mono program index code).mp
      (traceRankMonotone R hrows)

/-! ## 5. H1: the representation decodes exactly on a completed trace -/

/-- The block representation of a compiled trace table fires exactly on a
centre owner together with that side's completed selection row.  This is
hypothesis H1 of the C7 assembly, in reader-level form. -/
theorem decode_iff_trace (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    (hvalid : program.DecoderValid index code)
    (content : Blocks.Content d program.scale (SimTile d Label))
    (t : TileType targetDim (GluePort code.Label)) :
    (program.representation index code hvalid).decode content = some t ↔
      ∃ s, R.centerOwner content = some s ∧
        ∃ i, R.selectionComplete content s = some i ∧ t = decodedTile code i := by
  rw [ProgramData.representation_decode, decodeBlock_trace R hrows content]
  unfold traceDecode
  cases hcenter : R.centerOwner content with
  | none => simp
  | some s =>
      cases hselect : R.selectionComplete content s with
      | none => simp [hselect]
      | some i => simp [hselect, eq_comm]

/-- H1 in exactly the shape of the `decode_iff` field of
`Tile.Section4.Paper.C7Assembly.SupertileSemantics`, with the bundle's
`selectionComplete` instantiated as `selectionTile R`. -/
theorem decode_iff_semantics (R : TraceReaders index program.scale code Side)
    (hrows : program.decoder = traceRows index program.scale R)
    (hvalid : program.DecoderValid index code) :
    ∀ (content : Blocks.Content d program.scale (SimTile d Label))
      (t : TileType targetDim (GluePort code.Label)),
      (program.representation index code hvalid).decode content = some t ↔
        ∃ s, R.centerOwner content = some s ∧
          selectionTile R content s = some t := by
  intro content t
  rw [decode_iff_trace R hrows hvalid content t]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  unfold selectionTile
  cases hselect : R.selectionComplete content s with
  | none => simp
  | some i => simp [eq_comm]

/-! ## 6. Packaging a program around compiled trace rows -/

/-- Package compiled trace rows with arbitrary already-serialized seed
placements, following `Tile.Simulation.CommitPatternProgramDecoder.program`. -/
def traceProgram (index : PlatformTileIndex platform) (scalePred : ℕ)
    (R : TraceReaders index ⟨scalePred + 1, Nat.succ_pos scalePred⟩ code Side)
    (seed : List SeedPlacementCode) : ProgramData where
  scalePred := scalePred
  seed := seed
  decoder := traceRows index ⟨scalePred + 1, Nat.succ_pos scalePred⟩ R

@[simp]
theorem traceProgram_scale (index : PlatformTileIndex platform) (scalePred : ℕ)
    (R : TraceReaders index ⟨scalePred + 1, Nat.succ_pos scalePred⟩ code Side)
    (seed : List SeedPlacementCode) :
    (traceProgram index scalePred R seed).scale =
      (⟨scalePred + 1, Nat.succ_pos scalePred⟩ : ℕ+) := rfl

@[simp]
theorem traceProgram_decoder (index : PlatformTileIndex platform) (scalePred : ℕ)
    (R : TraceReaders index ⟨scalePred + 1, Nat.succ_pos scalePred⟩ code Side)
    (seed : List SeedPlacementCode) :
    (traceProgram index scalePred R seed).decoder =
      traceRows index (traceProgram index scalePred R seed).scale R := rfl

/-- The packaged program is valid, with no side condition. -/
theorem traceProgram_decoderValid (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    (R : TraceReaders index ⟨scalePred + 1, Nat.succ_pos scalePred⟩ code Side)
    (seed : List SeedPlacementCode) :
    (traceProgram index scalePred R seed).DecoderValid index code :=
  traceDecoderValid (program := traceProgram index scalePred R seed) R rfl

#print axioms traceDecode_contentOfRank_blockRankFin
#print axioms decodeBlock_trace
#print axioms traceDecoderValid
#print axioms decode_iff_trace
#print axioms decode_iff_semantics
#print axioms traceProgram_decoderValid

end Tile.Construction.Seed.TraceDecoder
