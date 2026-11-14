/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalTarget
public import Tile.Blocks.CommitPattern

@[expose] public section


/-!
# The semantic half of a commit pattern for a canonical code

A `CommitPattern` mixes two kinds of data: the physical layout (bit cells,
bit roles, seal) and the semantic code (targets and their binary words).
For a valid canonical target code the semantic half is canonical: target
`id` is the decoded tile `code.tileOfId id`, injective by `Valid.tiles_nodup`,
and its word is the binary expansion of `id` in any width `w` with
`code.tiles.length ≤ 2 ^ w`, injective because bits above the width are zero.

This file records exactly that half (`tileOfId_injective`, `idBits`,
`idBits_injective`, `commitWidth`), so a physical layout only has to supply
cells and roles.
-/

namespace Tile
namespace Simulation

open ATAM

/-! ## 1. Binary identifier words -/

/-- The binary word of a natural number in a fixed width. -/
def idBits (width : ℕ) (n : ℕ) : Fin width → Bool := fun i => n.testBit i.val

/-- Numbers below `2 ^ width` are determined by their binary words. -/
theorem idBits_injective_of_lt {width a b : ℕ} (ha : a < 2 ^ width) (hb : b < 2 ^ width)
    (h : idBits width a = idBits width b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · exact congrFun h ⟨i, hi⟩
  · have hw : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hw),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hw)]

/-- The least width whose words cover `n` identifiers: `n ≤ 2 ^ commitWidth n`. -/
def commitWidth (n : ℕ) : ℕ := Nat.size n

theorem lt_two_pow_commitWidth {n i : ℕ} (hi : i < n) : i < 2 ^ commitWidth n :=
  lt_of_lt_of_le hi (Nat.lt_size_self n).le

/-! ## 2. The canonical semantic half -/

namespace CanonicalTargetCode

variable {d : ℕ} (code : CanonicalTargetCode d)

/-- Decoded tiles of distinct in-range ids are distinct, by `tiles_nodup`. -/
theorem tileOfId_injective (hcode : code.Valid) :
    Function.Injective fun id : Fin code.tiles.length => code.tileOfId id.val := by
  intro a b h
  have ha : a.val < code.tiles.length := a.isLt
  have hb : b.val < code.tiles.length := b.isLt
  have hmap : ∀ i (hi : i < code.tiles.length),
      code.tileOfId i =
        (code.tiles.map code.decodeTile)[i]'(by rw [List.length_map]; exact hi) := by
    intro i hi
    rw [tileOfId, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_map]
  have h' := h
  simp only at h'
  rw [hmap a.val ha, hmap b.val hb] at h'
  exact Fin.ext ((List.Nodup.getElem_inj_iff hcode.tiles_nodup).mp h')

/-- Identifier words of the canonical code in any sufficient width. -/
def idWord (width : ℕ) (id : Fin code.tiles.length) : Fin width → Bool :=
  idBits width id.val

theorem idWord_injective {width : ℕ} (hwidth : code.tiles.length ≤ 2 ^ width) :
    Function.Injective (code.idWord width) := by
  intro a b h
  exact Fin.ext (idBits_injective_of_lt (lt_of_lt_of_le a.isLt hwidth)
    (lt_of_lt_of_le b.isLt hwidth) h)

theorem idWord_commitWidth_injective :
    Function.Injective (code.idWord (commitWidth code.tiles.length)) :=
  code.idWord_injective (Nat.lt_size_self _).le

/-- **A commit pattern for a canonical code from a physical layout.**  The
semantic half is canonical; only the cells, the two bit roles and the seal are
supplied. -/
def commitPattern (hcode : code.Valid) {simulatorDim : ℕ} {scale : ℕ+}
    {SimulatorTile : Type*} {width : ℕ} (hwidth : code.tiles.length ≤ 2 ^ width)
    (bitCell : Fin width → Blocks.Offset simulatorDim scale)
    (bitCell_injective : Function.Injective bitCell)
    (sealCell : Blocks.Offset simulatorDim scale)
    (sealCell_ne_bitCell : ∀ i, sealCell ≠ bitCell i)
    (bit0 bit1 sealTile : SimulatorTile) (bit0_ne_bit1 : bit0 ≠ bit1)
    (seal_ne_bit0 : sealTile ≠ bit0) (seal_ne_bit1 : sealTile ≠ bit1) :
    Blocks.CommitPattern simulatorDim scale SimulatorTile (TileType d (GluePort code.Label)) where
  targetCount := code.tiles.length
  width := width
  targetOf := fun id => code.tileOfId id.val
  targetOf_injective := code.tileOfId_injective hcode
  code := code.idWord width
  code_injective := code.idWord_injective hwidth
  bitCell := bitCell
  bitCell_injective := bitCell_injective
  sealCell := sealCell
  sealCell_ne_bitCell := sealCell_ne_bitCell
  bit0 := bit0
  bit1 := bit1
  bit0_ne_bit1 := bit0_ne_bit1
  sealTile := sealTile
  seal_ne_bit0 := seal_ne_bit0
  seal_ne_bit1 := seal_ne_bit1

/-- The pattern's targets are exactly the decoded inventory. -/
theorem commitPattern_targetOf_mem (hcode : code.Valid) {simulatorDim : ℕ} {scale : ℕ+}
    {SimulatorTile : Type*} {width : ℕ} (hwidth : code.tiles.length ≤ 2 ^ width)
    (bitCell : Fin width → Blocks.Offset simulatorDim scale)
    (bitCell_injective : Function.Injective bitCell)
    (sealCell : Blocks.Offset simulatorDim scale)
    (sealCell_ne_bitCell : ∀ i, sealCell ≠ bitCell i)
    (bit0 bit1 sealTile : SimulatorTile) (bit0_ne_bit1 : bit0 ≠ bit1)
    (seal_ne_bit0 : sealTile ≠ bit0) (seal_ne_bit1 : sealTile ≠ bit1) (id : Fin code.tiles.length) :
    (code.commitPattern hcode hwidth bitCell bitCell_injective sealCell sealCell_ne_bitCell
      bit0 bit1 sealTile bit0_ne_bit1 seal_ne_bit0 seal_ne_bit1).targetOf id ∈ code.tileFinset :=
  code.tileOfId_mem_tileFinset id.isLt

end CanonicalTargetCode

#print axioms idBits
#print axioms idBits_injective_of_lt
#print axioms commitWidth
#print axioms lt_two_pow_commitWidth
#print axioms CanonicalTargetCode.tileOfId_injective
#print axioms CanonicalTargetCode.idWord_injective
#print axioms CanonicalTargetCode.idWord_commitWidth_injective
#print axioms CanonicalTargetCode.commitPattern
#print axioms CanonicalTargetCode.commitPattern_targetOf_mem

end Simulation
end Tile
