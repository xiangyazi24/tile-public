/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitFamily
import Tile.Simulation.CommitPatternProgramDecoder
import Tile.Simulation.ProgramDecoderCertificate

/-!
# Compiling finite commit families into program decoder tables

A `CommitFamily` supplies one monotone semantic decoder across finitely many
physical seal layouts.  Runtime `ProgramData`, however, stores a complete list
indexed by the platform's mixed-radix content rank.  This module compiles the
family search into that table and proves exact agreement on arbitrary raw
contents, including contents containing foreign tiles.

Canonical rank realization preserves every positive bit or accepted-seal
certificate whose tile belongs to the platform.  The proof therefore needs
inventory membership for both Boolean roles and every accepted seal role, but
no reachability or chronology premise.
-/

set_option autoImplicit false

namespace Tile.Simulation.CommitFamilyProgramDecoder

open Tile.ATAM

universe u v

variable {Layout : Type u} [Fintype Layout] [DecidableEq Layout]
variable {d targetDim : ℕ}
variable {Label : Type v} [DecidableEq Label]
variable {platform : TilePlatform d Label}

abbrev runtimeScale (scalePred : ℕ) : ℕ+ :=
  CommitPatternProgramDecoder.runtimeScale scalePred

/-- Compile a finite-family semantic decoder into the complete rank table
expected by `ProgramData`. -/
def decoderRows
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length) :
    List (Option ℕ) :=
  List.ofFn fun rank : Fin (index.tableLength (runtimeScale scalePred)) =>
    (family.committedPair?
      (ProgramData.contentOfRank index (runtimeScale scalePred) rank)).map
        fun pair => (targetIdOf pair.2 : ℕ)

/-- Package family decoder rows with an already serialized physical seed. -/
def program
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (seed : List SeedPlacementCode) : ProgramData where
  scalePred := scalePred
  seed := seed
  decoder := decoderRows index family targetIdOf

@[simp]
theorem program_scale
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (seed : List SeedPlacementCode) :
    (program index scalePred family targetIdOf seed).scale =
      runtimeScale scalePred := rfl

@[simp]
theorem decoderRows_length
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length) :
    (decoderRows index family targetIdOf).length =
      index.tableLength (runtimeScale scalePred) := by
  simp [decoderRows]

@[simp]
theorem decoderRows_getD
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (rank : Fin (index.tableLength (runtimeScale scalePred))) :
    (decoderRows index family targetIdOf).getD rank.1 none =
      (family.committedPair?
        (ProgramData.contentOfRank index (runtimeScale scalePred) rank)).map
          fun pair => (targetIdOf pair.2 : ℕ) := by
  simp [decoderRows, rank.isLt]

/-! ## Canonical-rank preservation -/

/-- Canonical rank realization preserves and reflects an accepted seal for one
layout when every accepted seal role belongs to the platform. -/
theorem sealPresent_contentOfRank_blockRankFin_iff
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (hseal : ∀ layout sealValue,
      sealValue ∈ (family.layout layout).sealTiles →
        sealValue ∈ platform.tileSet)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label)))
    (layout : Layout) :
    family.SealPresent
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content))
        layout ↔
      family.SealPresent content layout := by
  constructor <;> rintro ⟨sealValue, haccepted, hvalue⟩
  · exact ⟨sealValue, haccepted,
      (CommitPatternProgramDecoder.contentOfRank_blockRankFin_eq_some_iff
        index (runtimeScale scalePred) content
        (family.layout layout).sealCell
        (hseal layout sealValue haccepted)).mp hvalue⟩
  · exact ⟨sealValue, haccepted,
      (CommitPatternProgramDecoder.contentOfRank_blockRankFin_eq_some_iff
        index (runtimeScale scalePred) content
        (family.layout layout).sealCell
        (hseal layout sealValue haccepted)).mpr hvalue⟩

/-- Canonical rank realization preserves and reflects every required part of
the layout-specific code word when both Boolean roles belong to the platform. -/
theorem codePresent_contentOfRank_blockRankFin_iff
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (hbit : ∀ layout bit,
      (family.layout layout).bitTile bit ∈ platform.tileSet)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label)))
    (layout : Layout) (id : Fin family.targetCount) :
    family.CodePresent
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content))
        layout id ↔
      family.CodePresent content layout id := by
  constructor <;> intro hcode
  · refine ⟨hcode.1, ?_⟩
    intro position bit hrequired
    exact (CommitPatternProgramDecoder.contentOfRank_blockRankFin_eq_some_iff
      index (runtimeScale scalePred) content
      ((family.layout layout).bitCell position)
      (hbit layout bit)).mp (hcode.2 position bit hrequired)
  · refine ⟨hcode.1, ?_⟩
    intro position bit hrequired
    exact (CommitPatternProgramDecoder.contentOfRank_blockRankFin_eq_some_iff
      index (runtimeScale scalePred) content
      ((family.layout layout).bitCell position)
      (hbit layout bit)).mpr (hcode.2 position bit hrequired)

/-- Every layout/id commitment has the same positive certificate in raw
content and in its canonical rank realization. -/
theorem committedId_contentOfRank_blockRankFin_iff
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (hbit : ∀ layout bit,
      (family.layout layout).bitTile bit ∈ platform.tileSet)
    (hseal : ∀ layout sealValue,
      sealValue ∈ (family.layout layout).sealTiles →
        sealValue ∈ platform.tileSet)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label)))
    (layout : Layout) (id : Fin family.targetCount) :
    family.CommittedId
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content))
        layout id ↔
      family.CommittedId content layout id := by
  constructor <;> rintro ⟨hsealPresent, hcodePresent⟩
  · exact ⟨(sealPresent_contentOfRank_blockRankFin_iff index family hseal
        content layout).mp hsealPresent,
      (codePresent_contentOfRank_blockRankFin_iff index family hbit
        content layout id).mp hcodePresent⟩
  · exact ⟨(sealPresent_contentOfRank_blockRankFin_iff index family hseal
        content layout).mpr hsealPresent,
      (codePresent_contentOfRank_blockRankFin_iff index family hbit
        content layout id).mpr hcodePresent⟩

/-- Canonical rank realization leaves the finite-family decoder unchanged. -/
theorem decode_contentOfRank_blockRankFin
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (hbit : ∀ layout bit,
      (family.layout layout).bitTile bit ∈ platform.tileSet)
    (hseal : ∀ layout sealValue,
      sealValue ∈ (family.layout layout).sealTiles →
        sealValue ∈ platform.tileSet)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label))) :
    family.decode
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content)) =
      family.decode content := by
  apply Option.ext
  intro target
  simp only [Blocks.CommitFamily.decode_eq_some_iff]
  constructor <;> rintro ⟨layout, id, hid, htarget⟩
  · exact ⟨layout, id,
      (committedId_contentOfRank_blockRankFin_iff index family hbit hseal
        content layout id).mp hid,
      htarget⟩
  · exact ⟨layout, id,
      (committedId_contentOfRank_blockRankFin_iff index family hbit hseal
        content layout id).mpr hid,
      htarget⟩

/-! ## Exact program semantics and validity -/

/-- Decoding one rank through the generated program agrees with family search
on the canonical content represented by that rank. -/
theorem decodeAtRank_eq_family
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        family.targetOf id)
    (seed : List SeedPlacementCode)
    (rank : Fin (index.tableLength
      (program index scalePred family targetIdOf seed).scale)) :
    ProgramData.decodeAtRank
        (program index scalePred family targetIdOf seed) index code rank =
      family.decode
        (ProgramData.contentOfRank index (runtimeScale scalePred) rank) := by
  unfold ProgramData.decodeAtRank
  change ProgramData.decodeOutput code
      ((decoderRows index family targetIdOf).getD rank.1 none) =
    family.decode
      (ProgramData.contentOfRank index (runtimeScale scalePred) rank)
  rw [decoderRows_getD index family targetIdOf rank]
  cases hfind : family.committedPair?
      (ProgramData.contentOfRank index (runtimeScale scalePred) rank) with
  | none =>
      simp [ProgramData.decodeOutput, Blocks.CommitFamily.decode, hfind]
  | some pair =>
      simp [ProgramData.decodeOutput, Blocks.CommitFamily.decode, hfind,
        (targetIdOf pair.2).isLt, target_eq pair.2]

/-- The generated program decoder agrees with finite-family semantics on every
raw block. -/
theorem decodeBlock_eq_family
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        family.targetOf id)
    (hbit : ∀ layout bit,
      (family.layout layout).bitTile bit ∈ platform.tileSet)
    (hseal : ∀ layout sealValue,
      sealValue ∈ (family.layout layout).sealTiles →
        sealValue ∈ platform.tileSet)
    (seed : List SeedPlacementCode)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label))) :
    (program index scalePred family targetIdOf seed).decodeBlock index code
        content = family.decode content := by
  calc
    (program index scalePred family targetIdOf seed).decodeBlock index code
        content =
        ProgramData.decodeAtRank
          (program index scalePred family targetIdOf seed) index code
          (ProgramData.blockRankFin index (runtimeScale scalePred) content) :=
      (ProgramData.decodeAtRank_blockRankFin
        (program index scalePred family targetIdOf seed) index code content).symm
    _ = family.decode
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content)) :=
      decodeAtRank_eq_family index scalePred family targetIdOf target_eq seed _
    _ = family.decode content :=
      decode_contentOfRank_blockRankFin index family hbit hseal content

/-- Rank extension preserves every defined family decoder output. -/
theorem rankMonotone
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        family.targetOf id)
    (seed : List SeedPlacementCode) :
    ProgramData.RankMonotone
      (program index scalePred family targetIdOf seed) index code := by
  intro small large hextends
  rw [decodeAtRank_eq_family index scalePred family targetIdOf target_eq seed]
  rw [decodeAtRank_eq_family index scalePred family targetIdOf target_eq seed]
  cases hsmall : family.decode
      (ProgramData.contentOfRank index (runtimeScale scalePred) small) with
  | none => exact Or.inl rfl
  | some tile =>
      right
      exact family.decode_mono
        (ProgramData.contentOfRank_mono index
          (runtimeScale scalePred) hextends) hsmall

/-- Generated family rows satisfy the exact `ProgramData.DecoderValid`
contract without evaluating the huge reflected Boolean checker. -/
theorem decoderValid
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        family.targetOf id)
    (seed : List SeedPlacementCode) :
    (program index scalePred family targetIdOf seed).DecoderValid index code := by
  refine
    { length_eq := decoderRows_length index family targetIdOf
      output_lt := ?_
      mono := ?_ }
  · intro output houtput targetId hsame
    subst output
    change some targetId ∈ decoderRows index family targetIdOf at houtput
    rw [decoderRows, List.mem_ofFn] at houtput
    rcases houtput with ⟨rank, hentry⟩
    cases hfind : family.committedPair?
        (ProgramData.contentOfRank index (runtimeScale scalePred) rank) with
    | none => simp [hfind] at hentry
    | some pair =>
        simp only [hfind, Option.map_some, Option.some.injEq] at hentry
        rw [← hentry]
        exact (targetIdOf pair.2).isLt
  · exact (ProgramData.rankMonotone_iff_mono
      (program index scalePred family targetIdOf seed) index code).mp
        (rankMonotone index scalePred family targetIdOf target_eq seed)

/-- The executable reflected checker accepts every generated family table. -/
theorem decoderCheckB_eq_true
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (family : Blocks.CommitFamily Layout d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin family.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        family.targetOf id)
    (seed : List SeedPlacementCode) :
    ProgramData.decoderCheckB
      (program index scalePred family targetIdOf seed) index code = true :=
  (ProgramData.decoderCheckB_eq_true_iff
    (program index scalePred family targetIdOf seed) index code).2
      (decoderValid index scalePred family targetIdOf target_eq seed)

end Tile.Simulation.CommitFamilyProgramDecoder
