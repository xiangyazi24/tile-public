/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.LateCommit
import Tile.Simulation.ProgramDecoderCertificate

/-!
# Compiling positive commit patterns into finite decoder tables

`CommitPattern.decode` is already a permanent, monotone block semantics, but
runtime programs store a complete finite list indexed by the platform's
mixed-radix block rank.  This module compiles the semantic decoder into that
literal table and proves the reflected `DecoderValid` contract without
evaluating the potentially enormous Boolean checker.

The canonical rank realization replaces foreign occupants by vacancy.  Since
a commit observes only three inventory-owned roles, this collapse preserves
and reflects every positive bit and seal certificate.  Thus the compiled
`ProgramData.decodeBlock` agrees with the commit-pattern decoder even on raw
contents containing foreign tiles.

This layer contains no assembly dynamics, reachability, frontier, or
simulation theorem.  Construction modules must still provide a concrete
pattern, inventory membership for its roles, and physical writer chronology.
-/

set_option autoImplicit false

namespace Tile.Simulation.CommitPatternProgramDecoder

open Tile.ATAM

universe v

variable {d targetDim : ℕ}
variable {Label : Type v} [DecidableEq Label]
variable {platform : TilePlatform d Label}

/-- The positive runtime scale represented by a program scale predecessor. -/
def runtimeScale (scalePred : ℕ) : ℕ+ :=
  ⟨scalePred + 1, Nat.succ_pos scalePred⟩

/-- Compile a positive commit-pattern decoder into the complete rank table
expected by `ProgramData`. -/
def decoderRows
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length) :
    List (Option ℕ) :=
  List.ofFn fun rank : Fin (index.tableLength (runtimeScale scalePred)) =>
    (pattern.committedId?
      (ProgramData.contentOfRank index (runtimeScale scalePred) rank)).map
        fun id => (targetIdOf id : ℕ)

/-- Package a compiled decoder together with arbitrary already-serialized seed
placements. -/
def program
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (seed : List SeedPlacementCode) : ProgramData where
  scalePred := scalePred
  seed := seed
  decoder := decoderRows index pattern targetIdOf

@[simp]
theorem program_scale
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (seed : List SeedPlacementCode) :
    (program index scalePred pattern targetIdOf seed).scale =
      runtimeScale scalePred := rfl

@[simp]
theorem decoderRows_length
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length) :
    (decoderRows index pattern targetIdOf).length =
      index.tableLength (runtimeScale scalePred) := by
  simp [decoderRows]

@[simp]
theorem decoderRows_getD
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (rank : Fin (index.tableLength (runtimeScale scalePred))) :
    (decoderRows index pattern targetIdOf).getD rank.1 none =
      (pattern.committedId?
        (ProgramData.contentOfRank index (runtimeScale scalePred) rank)).map
          fun id => (targetIdOf id : ℕ) := by
  simp [decoderRows, rank.isLt]

/-- Equality of a cell symbol with the nonzero symbol of an inventory tile
recovers the exact occupied tile. -/
theorem symbolOf_eq_symbolOf_some_iff
    (index : PlatformTileIndex platform)
    (cell : Option (TileType d (GluePort Label)))
    {tile : TileType d (GluePort Label)}
    (htile : tile ∈ platform.tileSet) :
    index.symbolOf cell = index.symbolOf (some tile) ↔
      cell = some tile := by
  constructor
  · intro equality
    cases cell with
    | none =>
        rw [index.symbolOf_none, index.symbolOf_some_of_mem htile] at equality
        have value_eq := congrArg Fin.val equality
        simp at value_eq
    | some occupant =>
        by_cases hoccupant : occupant ∈ platform.tileSet
        · rw [index.symbolOf_some_of_mem hoccupant,
            index.symbolOf_some_of_mem htile] at equality
          have hid : index.idOf occupant hoccupant = index.idOf tile htile :=
            Fin.succ_injective _ equality
          have hoccupant_eq : occupant = tile := by
            calc
              occupant = index.tileOf (index.idOf occupant hoccupant) :=
                (index.tileOf_idOf hoccupant).symm
              _ = index.tileOf (index.idOf tile htile) :=
                congrArg index.tileOf hid
              _ = tile := index.tileOf_idOf htile
          exact congrArg some hoccupant_eq
        · rw [index.symbolOf_some_of_notMem hoccupant,
            index.symbolOf_some_of_mem htile] at equality
          have value_eq := congrArg Fin.val equality
          simp at value_eq
  · rintro rfl
    rfl

/-- Canonical rank realization preserves and reflects occupancy by every
inventory tile, while continuing to collapse foreign occupants to vacancy. -/
theorem contentOfRank_blockRankFin_eq_some_iff
    (index : PlatformTileIndex platform)
    (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    (offset : Blocks.Offset d scale)
    {tile : TileType d (GluePort Label)}
    (htile : tile ∈ platform.tileSet) :
    ProgramData.contentOfRank index scale
          (ProgramData.blockRankFin index scale content) offset = some tile ↔
      content offset = some tile := by
  have symbol_eq :
      index.symbolOf
          (ProgramData.contentOfRank index scale
            (ProgramData.blockRankFin index scale content) offset) =
        index.symbolOf (content offset) := by
    rw [ProgramData.symbolOf_contentOfRank,
      ProgramData.symbolsAtRank_blockRankFin]
    simp
  constructor
  · intro hcanonical
    apply (symbolOf_eq_symbolOf_some_iff index (content offset) htile).mp
    rw [← symbol_eq, hcanonical]
  · intro hcontent
    apply (symbolOf_eq_symbolOf_some_iff index
      (ProgramData.contentOfRank index scale
        (ProgramData.blockRankFin index scale content) offset) htile).mp
    rw [symbol_eq, hcontent]

/-- Every commit identifier has the same positive occupancy certificate in a
raw content and in its canonical rank realization, provided the three fixed
commit roles belong to the platform inventory. -/
theorem committedId_contentOfRank_blockRankFin_iff
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (hbit0 : pattern.bit0 ∈ platform.tileSet)
    (hbit1 : pattern.bit1 ∈ platform.tileSet)
    (hseal : pattern.sealTile ∈ platform.tileSet)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label)))
    (id : Fin pattern.targetCount) :
    pattern.CommittedId
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content)) id ↔
      pattern.CommittedId content id := by
  constructor <;> rintro ⟨hsealPresent, hcodePresent⟩
  · constructor
    · exact (contentOfRank_blockRankFin_eq_some_iff index
        (runtimeScale scalePred) content pattern.sealCell hseal).mp
          hsealPresent
    · intro bit
      have hbitTile : pattern.bitTile (pattern.code id bit) ∈ platform.tileSet := by
        cases pattern.code id bit <;>
          simp [Blocks.CommitPattern.bitTile, hbit0, hbit1]
      exact (contentOfRank_blockRankFin_eq_some_iff index
        (runtimeScale scalePred) content (pattern.bitCell bit) hbitTile).mp
          (hcodePresent bit)
  · constructor
    · exact (contentOfRank_blockRankFin_eq_some_iff index
        (runtimeScale scalePred) content pattern.sealCell hseal).mpr
          hsealPresent
    · intro bit
      have hbitTile : pattern.bitTile (pattern.code id bit) ∈ platform.tileSet := by
        cases pattern.code id bit <;>
          simp [Blocks.CommitPattern.bitTile, hbit0, hbit1]
      exact (contentOfRank_blockRankFin_eq_some_iff index
        (runtimeScale scalePred) content (pattern.bitCell bit) hbitTile).mpr
          (hcodePresent bit)

/-- Canonical rank realization leaves the commit-pattern decoder unchanged
when all three observed simulator roles are owned by the platform. -/
theorem decode_contentOfRank_blockRankFin
    (index : PlatformTileIndex platform)
    {scalePred : ℕ}
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (hbit0 : pattern.bit0 ∈ platform.tileSet)
    (hbit1 : pattern.bit1 ∈ platform.tileSet)
    (hseal : pattern.sealTile ∈ platform.tileSet)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label))) :
    pattern.decode
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content)) =
      pattern.decode content := by
  apply Option.ext
  intro target
  simp only [Blocks.CommitPattern.decode_eq_some_iff]
  constructor <;> rintro ⟨id, hid, htarget⟩
  · exact ⟨id,
      (committedId_contentOfRank_blockRankFin_iff index pattern
        hbit0 hbit1 hseal content id).mp hid,
      htarget⟩
  · exact ⟨id,
      (committedId_contentOfRank_blockRankFin_iff index pattern
        hbit0 hbit1 hseal content id).mpr hid,
      htarget⟩

theorem decodeAtRank_eq_pattern
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        pattern.targetOf id)
    (seed : List SeedPlacementCode)
    (rank : Fin (index.tableLength
      (program index scalePred pattern targetIdOf seed).scale)) :
    ProgramData.decodeAtRank
        (program index scalePred pattern targetIdOf seed) index code rank =
      pattern.decode
        (ProgramData.contentOfRank index (runtimeScale scalePred) rank) := by
  unfold ProgramData.decodeAtRank
  change ProgramData.decodeOutput code
      ((decoderRows index pattern targetIdOf).getD rank.1 none) =
    pattern.decode
      (ProgramData.contentOfRank index (runtimeScale scalePred) rank)
  rw [decoderRows_getD index pattern targetIdOf rank]
  cases hfind : pattern.committedId?
      (ProgramData.contentOfRank index (runtimeScale scalePred) rank) with
  | none =>
      simp [ProgramData.decodeOutput, Blocks.CommitPattern.decode, hfind]
  | some id =>
      simp [ProgramData.decodeOutput, Blocks.CommitPattern.decode, hfind,
        (targetIdOf id).isLt, target_eq id]

/-- The compiled runtime table has exactly the intended commit-pattern
semantics on every raw block, including blocks containing foreign tiles. -/
theorem decodeBlock_eq_pattern
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        pattern.targetOf id)
    (hbit0 : pattern.bit0 ∈ platform.tileSet)
    (hbit1 : pattern.bit1 ∈ platform.tileSet)
    (hseal : pattern.sealTile ∈ platform.tileSet)
    (seed : List SeedPlacementCode)
    (content : Blocks.Content d (runtimeScale scalePred)
      (TileType d (GluePort Label))) :
    (program index scalePred pattern targetIdOf seed).decodeBlock index code
        content = pattern.decode content := by
  calc
    (program index scalePred pattern targetIdOf seed).decodeBlock index code
        content =
        ProgramData.decodeAtRank
          (program index scalePred pattern targetIdOf seed) index code
          (ProgramData.blockRankFin index (runtimeScale scalePred) content) :=
      (ProgramData.decodeAtRank_blockRankFin
        (program index scalePred pattern targetIdOf seed) index code content).symm
    _ = pattern.decode
        (ProgramData.contentOfRank index (runtimeScale scalePred)
          (ProgramData.blockRankFin index (runtimeScale scalePred) content)) :=
      decodeAtRank_eq_pattern index scalePred pattern targetIdOf target_eq seed _
    _ = pattern.decode content :=
      decode_contentOfRank_blockRankFin index pattern hbit0 hbit1 hseal content

theorem rankMonotone
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        pattern.targetOf id)
    (seed : List SeedPlacementCode) :
    ProgramData.RankMonotone
      (program index scalePred pattern targetIdOf seed) index code := by
  intro small large hextends
  rw [decodeAtRank_eq_pattern index scalePred pattern targetIdOf target_eq seed]
  rw [decodeAtRank_eq_pattern index scalePred pattern targetIdOf target_eq seed]
  cases hsmall : pattern.decode
      (ProgramData.contentOfRank index (runtimeScale scalePred) small) with
  | none => exact Or.inl rfl
  | some tile =>
      right
      exact pattern.decode_mono
        (ProgramData.contentOfRank_mono index
          (runtimeScale scalePred) hextends) hsmall

theorem decoderValid
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        pattern.targetOf id)
    (seed : List SeedPlacementCode) :
    (program index scalePred pattern targetIdOf seed).DecoderValid index code := by
  refine
    { length_eq := ?_
      output_lt := ?_
      mono := ?_ }
  · exact decoderRows_length index pattern targetIdOf
  · intro output houtput targetId hsame
    subst output
    change some targetId ∈ decoderRows index pattern targetIdOf at houtput
    rw [decoderRows, List.mem_ofFn] at houtput
    rcases houtput with ⟨rank, hentry⟩
    cases hfind : pattern.committedId?
        (ProgramData.contentOfRank index (runtimeScale scalePred) rank) with
    | none => simp [hfind] at hentry
    | some id =>
        simp only [hfind, Option.map_some, Option.some.injEq] at hentry
        rw [← hentry]
        exact (targetIdOf id).isLt
  · exact (ProgramData.rankMonotone_iff_mono
      (program index scalePred pattern targetIdOf seed) index code).mp
        (rankMonotone index scalePred pattern targetIdOf target_eq seed)

theorem decoderCheckB_eq_true
    (index : PlatformTileIndex platform)
    (scalePred : ℕ)
    {code : CanonicalTargetCode targetDim}
    (pattern : Blocks.CommitPattern d (runtimeScale scalePred)
      (TileType d (GluePort Label))
      (TileType targetDim (GluePort code.Label)))
    (targetIdOf : Fin pattern.targetCount → Fin code.tiles.length)
    (target_eq : ∀ id,
      code.decodeTile (code.tiles[(targetIdOf id : ℕ)]'(targetIdOf id).isLt) =
        pattern.targetOf id)
    (seed : List SeedPlacementCode) :
    ProgramData.decoderCheckB
      (program index scalePred pattern targetIdOf seed) index code = true :=
  (ProgramData.decoderCheckB_eq_true_iff
    (program index scalePred pattern targetIdOf seed) index code).2
      (decoderValid index scalePred pattern targetIdOf target_eq seed)

#check decoderRows_length
#check contentOfRank_blockRankFin_eq_some_iff
#check decodeBlock_eq_pattern
#check decoderValid
#check decoderCheckB_eq_true

#print axioms contentOfRank_blockRankFin_eq_some_iff
#print axioms decodeBlock_eq_pattern
#print axioms decoderValid
#print axioms decoderCheckB_eq_true

end Tile.Simulation.CommitPatternProgramDecoder
