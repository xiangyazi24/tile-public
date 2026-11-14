/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.ProgramNormalization
import Mathlib.Computability.Primrec.List

/-!
# Runtime reading of platform symbols and table rows

A runtime decoder table is indexed by the mixed-radix rank of a macroblock's
symbol vector (`ProgramData.decodeBlock`).  This module supplies the generic
runtime pieces that every table generator needs.

* `readSymbol`: a per-tile datum of the fixed platform read off a runtime
  symbol (`0` = empty or foreign, `i + 1` = platform tile `i`).  The platform is
  one fixed finite inventory, so the datum is a fixed finite list read by
  `List.getD`; it is primitive recursive for every datum (`Primrec.const`
  composed with `Primrec.list_getD`).  Correctness is one `List.getElem_ofFn`
  step: no enumeration of the inventory occurs in any proof.
* `symbolAt`: the symbol of one cell recovered from a table rank by base
  `tileCount + 1` digit extraction, with its exact agreement with the cell's
  `symbolOf`.
* `rowsOf`: the complete table generated from a rank decoder, its exact
  length and lookup, and the resulting description of `decodeBlock`.
-/

namespace Tile
namespace Simulation

open ATAM

universe v

namespace PlatformTileIndex

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- The per-id list of one per-tile datum of the fixed platform. -/
def symbolTable {β : Type*} (index : PlatformTileIndex platform)
    (f : TileType d (GluePort Label) → β) : List β :=
  List.ofFn fun i : Fin index.tileCount => f (index.tileOf i)

/-- Read a per-tile datum off a runtime symbol; symbol `0` (empty or foreign)
reads the default. -/
def readSymbol {β : Type*} (index : PlatformTileIndex platform) (default : β)
    (f : TileType d (GluePort Label) → β) (symbol : ℕ) : β :=
  Nat.casesOn symbol default fun i => (index.symbolTable f).getD i default

@[simp]
theorem readSymbol_zero {β : Type*} (index : PlatformTileIndex platform)
    (default : β) (f : TileType d (GluePort Label) → β) :
    index.readSymbol default f 0 = default := rfl

/-- Symbol `i + 1` reads the datum of platform tile `i`. -/
theorem readSymbol_succ {β : Type*} (index : PlatformTileIndex platform)
    (default : β) (f : TileType d (GluePort Label) → β)
    (i : Fin index.tileCount) :
    index.readSymbol default f (i.val + 1) = f (index.tileOf i) := by
  show (index.symbolTable f).getD i.val default = _
  simp [symbolTable, List.getD_eq_getElem?_getD]

/-- The symbol of an inventory tile reads that tile's datum. -/
theorem readSymbol_symbolOf_of_mem {β : Type*}
    (index : PlatformTileIndex platform) (default : β)
    (f : TileType d (GluePort Label) → β)
    {tile : TileType d (GluePort Label)} (htile : tile ∈ platform.tileSet) :
    index.readSymbol default f (index.symbolOf (some tile)).val = f tile := by
  rw [index.symbolOf_some_of_mem htile, Fin.val_succ, index.readSymbol_succ,
    index.tileOf_idOf]

/-- An empty cell reads the default. -/
@[simp]
theorem readSymbol_symbolOf_none {β : Type*}
    (index : PlatformTileIndex platform) (default : β)
    (f : TileType d (GluePort Label) → β) :
    index.readSymbol default f (index.symbolOf none).val = default := rfl

/-- Reading a datum is primitive recursive, for every datum of the fixed
finite platform. -/
theorem readSymbol_primrec {β : Type*} [Primcodable β]
    (index : PlatformTileIndex platform) (default : β)
    (f : TileType d (GluePort Label) → β) :
    Primrec (index.readSymbol default f) :=
  Primrec.nat_casesOn₁ default
    ((Primrec.list_getD default).comp (Primrec.const _) Primrec.id)

/-- Natural exponentiation is primitive recursive. -/
theorem nat_pow_primrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- The base-`tileCount + 1` digit of a rank at one cell. -/
def symbolAt (index : PlatformTileIndex platform) (rank cell : ℕ) : ℕ :=
  rank / (index.tileCount + 1) ^ cell % (index.tileCount + 1)

theorem symbolAt_primrec (index : PlatformTileIndex platform) :
    Primrec₂ index.symbolAt := by
  unfold symbolAt
  exact (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst
      (nat_pow_primrec.comp (Primrec.const _) Primrec.snd))
    (Primrec.const _)).to₂

/-- The digit at a cell of a block rank is that cell's runtime symbol. -/
theorem symbolAt_blockRank (index : PlatformTileIndex platform) (scale : ℕ+)
    (content : Blocks.Content d scale (TileType d (GluePort Label)))
    (offset : Blocks.Offset d scale) :
    index.symbolAt (index.blockRank scale content)
        (finFunctionFinEquiv offset) =
      (index.symbolOf (content offset)).val := by
  have h := finFunctionFinEquiv_symm_apply_val
    (finFunctionFinEquiv fun cell : Fin ((scale : ℕ) ^ d) =>
      index.symbolOf (content (finFunctionFinEquiv.symm cell)))
    (finFunctionFinEquiv offset)
  simp only [Equiv.symm_apply_apply] at h
  exact h.symm

end PlatformTileIndex

namespace ProgramData

variable {d : ℕ} {Label : Type v} [DecidableEq Label]
  {platform : TilePlatform d Label}

/-- The complete decoder table generated by a rank decoder. -/
def rowsOf (index : PlatformTileIndex platform) (scale : ℕ+)
    (row : ℕ → Option ℕ) : List (Option ℕ) :=
  (List.range (index.tableLength scale)).map row

@[simp]
theorem rowsOf_length (index : PlatformTileIndex platform) (scale : ℕ+)
    (row : ℕ → Option ℕ) :
    (rowsOf index scale row).length = index.tableLength scale := by
  simp [rowsOf]

theorem rowsOf_getD (index : PlatformTileIndex platform) (scale : ℕ+)
    (row : ℕ → Option ℕ) {rank : ℕ} (hrank : rank < index.tableLength scale) :
    (rowsOf index scale row).getD rank none = row rank := by
  simp [rowsOf, List.getD_eq_getElem?_getD, hrank]

/-- Every output of a generated table is an output of its rank decoder. -/
theorem mem_rowsOf (index : PlatformTileIndex platform) (scale : ℕ+)
    (row : ℕ → Option ℕ) {output : Option ℕ}
    (h : output ∈ rowsOf index scale row) :
    ∃ rank < index.tableLength scale, row rank = output := by
  simp only [rowsOf, List.mem_map, List.mem_range] at h
  exact h

/-- A program whose decoder is a generated table decodes a block by its rank
decoder at the block's rank. -/
theorem decodeBlock_of_rowsOf (program : ProgramData)
    (index : PlatformTileIndex platform) {targetDim : ℕ}
    (code : CanonicalTargetCode targetDim) (row : ℕ → Option ℕ)
    (hdecoder : program.decoder = rowsOf index program.scale row)
    (content : Blocks.Content d program.scale (TileType d (GluePort Label))) :
    program.decodeBlock index code content =
      decodeOutput code (row (index.blockRank program.scale content)) := by
  have hget : program.decoder.getD (index.blockRank program.scale content)
      none = row (index.blockRank program.scale content) := by
    rw [hdecoder]
    exact rowsOf_getD index program.scale row
      (index.blockRank_lt program.scale content)
  unfold decodeBlock
  rw [hget]
  rcases row (index.blockRank program.scale content) with _ | targetId
  · rfl
  · rfl

end ProgramData

#print axioms PlatformTileIndex.readSymbol_succ
#print axioms PlatformTileIndex.readSymbol_symbolOf_of_mem
#print axioms PlatformTileIndex.readSymbol_primrec
#print axioms PlatformTileIndex.symbolAt_primrec
#print axioms PlatformTileIndex.symbolAt_blockRank
#print axioms ProgramData.rowsOf_getD
#print axioms ProgramData.mem_rowsOf
#print axioms ProgramData.decodeBlock_of_rowsOf

end Simulation
end Tile
