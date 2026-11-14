/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.IntrinsicUniversality
public import Mathlib.Data.Fintype.Inv
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section


/-!
# Runtime numbering of the fixed simulator platform

Runtime program data must refer to simulator tiles by first-order `Nat` ids,
never by simulator glue labels or by function-valued tile types.  This module
supplies the bridge: a `PlatformTileIndex` is a finite bijective numbering of
the fixed platform inventory `platform.tileSet`.  The numbering is *data about
the fixed platform*, chosen once; every program of the eventual compiler is
interpreted through the same numbering, so program semantics is a fixed
function of its first-order numerals and finite lists.

Beyond the numbering itself, this module defines the two total deterministic
decoding maps used by program data:

* `decodeTileId` sends a runtime id to its platform tile, with the all-blank
  tile as the fixed default for out-of-range ids (excluded by seed validity);
* `symbolOf` sends one macroblock cell to its runtime symbol in
  `Fin (tileCount + 1)`: symbol `0` means *empty or occupied by a tile outside
  the fixed platform*, and symbol `i + 1` means platform tile id `i`.

Mapping foreign tiles to symbol `0` is deliberate.  The block-decoder
monotonicity demanded by `Blocks.Representation.valid` quantifies over all
content extensions, including extensions that add tiles the platform does not
own; by making such payloads invisible to the symbol map, arbitrary foreign
additions can never change a macroblock's rank, hence can never destroy an
already-defined decode.  The lemma `symbolOf_extends` records the resulting
one-sided compatibility with content extension.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

/-- A finite bijective numbering of the fixed platform inventory: a count, a
tile for every id below the count, and proofs that the enumeration is
injective, lands in the inventory, and covers it.  Runtime program data
stores ids into this numbering instead of simulator tiles or glue labels. -/
structure PlatformTileIndex (platform : TilePlatform d Label) where
  tileCount : ℕ
  tileOf : Fin tileCount → TileType d (GluePort Label)
  tileOf_mem : ∀ i, tileOf i ∈ platform.tileSet
  tileOf_injective : Function.Injective tileOf
  tileOf_surjective : ∀ tile ∈ platform.tileSet, ∃ i, tileOf i = tile

namespace PlatformTileIndex

variable {platform : TilePlatform d Label}

/-- Every fixed platform admits a numbering.  The witness enumerates the
finite inventory through `Finset.equivFin`; the classical choice inside that
equivalence is confined to this existence statement, and a concrete platform
is expected to ship its own explicit index. -/
theorem nonempty (platform : TilePlatform d Label) :
    Nonempty (PlatformTileIndex platform) := by
  refine ⟨{
    tileCount := platform.tileSet.card
    tileOf := fun i => (platform.tileSet.equivFin.symm i).1
    tileOf_mem := fun i => (platform.tileSet.equivFin.symm i).2
    tileOf_injective := ?_
    tileOf_surjective := ?_ }⟩
  · intro i j hij
    exact platform.tileSet.equivFin.symm.injective (Subtype.ext hij)
  · intro tile htile
    refine ⟨platform.tileSet.equivFin ⟨tile, htile⟩, ?_⟩
    rw [Equiv.symm_apply_apply]

/-- Each inventory tile has exactly one runtime id: existence is coverage,
uniqueness is injectivity of the numbering. -/
theorem existsUnique_tileOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    ∃! i, index.tileOf i = tile := by
  rcases index.tileOf_surjective tile htile with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj => index.tileOf_injective (hj.trans hi.symm)⟩

/-- The runtime id of an inventory tile, computed by finite search through
the numbering.  This is the encode direction of the bijection; it is
deterministic because the id is unique. -/
def idOf (index : PlatformTileIndex platform)
    (tile : TileType d (GluePort Label)) (htile : tile ∈ platform.tileSet) :
    Fin index.tileCount :=
  Fintype.choose (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

@[simp]
theorem tileOf_idOf (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.tileOf (index.idOf tile htile) = tile :=
  Fintype.choose_spec (fun i => index.tileOf i = tile)
    (index.existsUnique_tileOf htile)

@[simp]
theorem idOf_tileOf (index : PlatformTileIndex platform)
    (i : Fin index.tileCount) :
    index.idOf (index.tileOf i) (index.tileOf_mem i) = i :=
  index.tileOf_injective (index.tileOf_idOf (index.tileOf_mem i))

/-- The encode direction is proof-irrelevant in the membership witness. -/
theorem idOf_proofIrrel (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)}
    (htile htile' : tile ∈ platform.tileSet) :
    index.idOf tile htile = index.idOf tile htile' := rfl

/-- A bijective numbering has exactly the inventory's cardinality, so the
count field is determined by the platform. -/
theorem tileCount_eq_card (index : PlatformTileIndex platform) :
    index.tileCount = platform.tileSet.card := by
  have hbij : Function.Bijective (fun i : Fin index.tileCount =>
      (⟨index.tileOf i, index.tileOf_mem i⟩ : platform.tileSet)) := by
    constructor
    · intro i j hij
      exact index.tileOf_injective (congrArg Subtype.val hij)
    · rintro ⟨tile, htile⟩
      rcases index.tileOf_surjective tile htile with ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  calc
    index.tileCount = Fintype.card (Fin index.tileCount) :=
      (Fintype.card_fin _).symm
    _ = Fintype.card platform.tileSet := Fintype.card_of_bijective hbij
    _ = platform.tileSet.card := Fintype.card_coe _

/-! ## 1. Decoding runtime tile ids

Program seeds name tiles by `Nat` id.  Decoding is total: in-range ids read
the numbering, out-of-range ids decode to the all-blank simulator tile.  Seed
validity separately excludes the default, so packaged systems only ever
contain platform tiles.
-/

/-- Total deterministic decoding of a runtime platform tile id.  Out-of-range
ids decode to the all-blank simulator tile — a fixed default, not a platform
member in general. -/
def decodeTileId (index : PlatformTileIndex platform) (tileId : ℕ) :
    TileType d (GluePort Label) :=
  if h : tileId < index.tileCount then index.tileOf ⟨tileId, h⟩
  else fun _ => none

theorem decodeTileId_of_lt (index : PlatformTileIndex platform) {tileId : ℕ}
    (h : tileId < index.tileCount) :
    index.decodeTileId tileId = index.tileOf ⟨tileId, h⟩ := dif_pos h

theorem decodeTileId_of_le (index : PlatformTileIndex platform) {tileId : ℕ}
    (h : index.tileCount ≤ tileId) :
    index.decodeTileId tileId = fun _ => none :=
  dif_neg (Nat.not_lt.mpr h)

/-- In-range ids decode into the fixed platform inventory. -/
theorem decodeTileId_mem (index : PlatformTileIndex platform) {tileId : ℕ}
    (h : tileId < index.tileCount) :
    index.decodeTileId tileId ∈ platform.tileSet := by
  rw [index.decodeTileId_of_lt h]
  exact index.tileOf_mem _

/-! ## 2. Cell symbols

The block-decoder table reads one macroblock as a vector of cell symbols in
`Fin (tileCount + 1)`.  Symbol `0` means the cell is empty *or occupied by a
tile outside the fixed platform*; symbol `i + 1` means platform tile id `i`.
Collapsing foreign occupancy into the empty symbol makes decoder inputs
insensitive to foreign payloads, which is exactly what representation
monotonicity under arbitrary content extension requires.
-/

/-- The runtime symbol of one macroblock cell: `0` for empty or foreign,
`i + 1` for platform tile id `i`. -/
def symbolOf (index : PlatformTileIndex platform)
    (cell : Option (TileType d (GluePort Label))) :
    Fin (index.tileCount + 1) :=
  match cell with
  | none => 0
  | some tile =>
      if htile : tile ∈ platform.tileSet then (index.idOf tile htile).succ
      else 0

@[simp]
theorem symbolOf_none (index : PlatformTileIndex platform) :
    index.symbolOf none = 0 := rfl

theorem symbolOf_some_of_mem (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.symbolOf (some tile) = (index.idOf tile htile).succ := dif_pos htile

theorem symbolOf_some_of_notMem (index : PlatformTileIndex platform)
    {tile : TileType d (GluePort Label)} (htile : tile ∉ platform.tileSet) :
    index.symbolOf (some tile) = 0 := dif_neg htile

/-- Exact meaning of the zero symbol: the cell is empty or carries a foreign
tile.  This is the formal statement of the deliberate foreign-tile collapse. -/
theorem symbolOf_eq_zero_iff (index : PlatformTileIndex platform)
    (cell : Option (TileType d (GluePort Label))) :
    index.symbolOf cell = 0 ↔
      cell = none ∨
        ∃ tile, cell = some tile ∧ tile ∉ platform.tileSet := by
  cases cell with
  | none => simp
  | some tile =>
      by_cases htile : tile ∈ platform.tileSet
      · rw [index.symbolOf_some_of_mem htile]
        simp [Fin.succ_ne_zero, htile]
      · rw [index.symbolOf_some_of_notMem htile]
        simp [htile]

/-- One-sided compatibility of cell symbols with content extension: an
extended cell either had symbol `0` before, or keeps its symbol exactly.
Occupied cells are immutable under extension, and foreign or empty cells
start at symbol `0`, so no extension can change a nonzero symbol. -/
theorem symbolOf_extends (index : PlatformTileIndex platform)
    {before after : Option (TileType d (GluePort Label))}
    (h : ∀ tile, before = some tile → after = some tile) :
    index.symbolOf before = 0 ∨
      index.symbolOf after = index.symbolOf before := by
  cases before with
  | none => exact Or.inl rfl
  | some tile =>
      right
      rw [h tile rfl]

end PlatformTileIndex

end Simulation
end Tile
