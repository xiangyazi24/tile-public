/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Blocks.CommitPattern
import Tile.Simulation.CanonicalTarget

/-!
# A canonical one-hot positive commit pattern

Every valid canonical target code has a finite, duplicate-free semantic tile
inventory.  This module turns that inventory into a positive commit pattern:
identifier `i` is represented by the one-hot word whose unique true bit is
`i`, and a final coordinate is reserved for the seal.  The scale is exactly
one more than the target inventory length, so all bit and seal offsets fit on
one selected simulator axis.

The construction is static.  Its three simulator roles are supplied by a
later physical platform, and this file does not claim that a Section 4 writer
places the one-hot word or its seal.
-/

set_option autoImplicit false

namespace Tile.Simulation.CanonicalOneHotCommitPattern

open Tile.ATAM

universe u v

variable {simulatorDim targetDim : ℕ}
variable {SimulatorTile : Type u}

/-- One more than the target inventory length, packaged as a positive scale. -/
def scale (code : CanonicalTargetCode targetDim) : ℕ+ :=
  ⟨code.tiles.length + 1, Nat.succ_pos _⟩

/-- Put one finite coordinate on a selected simulator axis and zero on all
other axes. -/
def axisOffset (code : CanonicalTargetCode targetDim)
    (axis : Fin simulatorDim) (coordinate : Fin (scale code)) :
    Blocks.Offset simulatorDim (scale code) := fun current =>
  if current = axis then coordinate else 0

@[simp]
theorem axisOffset_selected (code : CanonicalTargetCode targetDim)
    (axis : Fin simulatorDim) (coordinate : Fin (scale code)) :
    axisOffset code axis coordinate axis = coordinate := by
  simp [axisOffset]

/-- Coordinate of one bit in the one-hot strip. -/
def bitCoordinate (code : CanonicalTargetCode targetDim)
    (bit : Fin code.tiles.length) : Fin (scale code) :=
  ⟨bit.1, Nat.lt_succ_of_lt bit.2⟩

/-- The final coordinate, immediately after all one-hot bits. -/
def sealCoordinate (code : CanonicalTargetCode targetDim) : Fin (scale code) :=
  ⟨code.tiles.length, Nat.lt_succ_self _⟩

/-- Offset of one target-id bit along the selected simulator axis. -/
def bitCell (code : CanonicalTargetCode targetDim)
    (axis : Fin simulatorDim) (bit : Fin code.tiles.length) :
    Blocks.Offset simulatorDim (scale code) :=
  axisOffset code axis (bitCoordinate code bit)

/-- Offset of the late seal at the end of the one-hot strip. -/
def sealCell (code : CanonicalTargetCode targetDim)
    (axis : Fin simulatorDim) : Blocks.Offset simulatorDim (scale code) :=
  axisOffset code axis (sealCoordinate code)

theorem bitCell_injective (code : CanonicalTargetCode targetDim)
    (axis : Fin simulatorDim) : Function.Injective (bitCell code axis) := by
  intro first second equality
  apply Fin.ext
  simpa [bitCell, bitCoordinate] using
    congrArg (fun offset => ((offset axis : Fin (scale code)) : ℕ)) equality

theorem sealCell_ne_bitCell (code : CanonicalTargetCode targetDim)
    (axis : Fin simulatorDim) (bit : Fin code.tiles.length) :
    sealCell code axis ≠ bitCell code axis bit := by
  intro equality
  have coordinateEquality : code.tiles.length = bit.1 := by
    simpa [sealCell, bitCell, sealCoordinate, bitCoordinate] using
      congrArg (fun offset => ((offset axis : Fin (scale code)) : ℕ)) equality
  omega

/-- The Boolean word with its unique true bit at the target identifier. -/
def oneHotCode {count : ℕ} (id bit : Fin count) : Bool :=
  decide (id = bit)

theorem oneHotCode_injective (count : ℕ) :
    Function.Injective (oneHotCode (count := count)) := by
  intro first second equality
  have atFirst := congrFun equality first
  have secondEqFirst : second = first := by
    apply of_decide_eq_true
    simpa [oneHotCode] using atFirst.symm
  exact secondEqFirst.symm

/-- Semantic target tile at one canonical inventory identifier. -/
def targetOf (code : CanonicalTargetCode targetDim)
    (id : Fin code.tiles.length) : TileType targetDim (GluePort code.Label) :=
  code.decodeTile (code.tiles.get id)

theorem targetOf_injective (code : CanonicalTargetCode targetDim)
    (valid : code.Valid) : Function.Injective (targetOf code) := by
  intro first second equality
  have firstBound : first.1 < (code.tiles.map code.decodeTile).length := by
    simpa only [List.length_map] using first.2
  have secondBound : second.1 < (code.tiles.map code.decodeTile).length := by
    simpa only [List.length_map] using second.2
  apply Fin.ext
  apply (valid.tiles_nodup.getElem_inj_iff
    (hi := firstBound) (hj := secondBound)).mp
  simpa [targetOf] using equality

/-- Canonical one-hot positive commit pattern over any chosen simulator axis
and any three pairwise-distinct physical simulator roles. -/
def pattern (code : CanonicalTargetCode targetDim) (valid : code.Valid)
    (axis : Fin simulatorDim)
    (bit0 bit1 sealTile : SimulatorTile)
    (bit0_ne_bit1 : bit0 ≠ bit1)
    (seal_ne_bit0 : sealTile ≠ bit0)
    (seal_ne_bit1 : sealTile ≠ bit1) :
    Blocks.CommitPattern simulatorDim (scale code) SimulatorTile
      (TileType targetDim (GluePort code.Label)) where
  targetCount := code.tiles.length
  width := code.tiles.length
  targetOf := targetOf code
  targetOf_injective := targetOf_injective code valid
  code := oneHotCode
  code_injective := oneHotCode_injective code.tiles.length
  bitCell := bitCell code axis
  bitCell_injective := bitCell_injective code axis
  sealCell := sealCell code axis
  sealCell_ne_bitCell := sealCell_ne_bitCell code axis
  bit0 := bit0
  bit1 := bit1
  sealTile := sealTile
  bit0_ne_bit1 := bit0_ne_bit1
  seal_ne_bit0 := seal_ne_bit0
  seal_ne_bit1 := seal_ne_bit1

@[simp]
theorem pattern_targetOf (code : CanonicalTargetCode targetDim)
    (valid : code.Valid) (axis : Fin simulatorDim)
    (bit0 bit1 sealTile : SimulatorTile)
    (bit0_ne_bit1 : bit0 ≠ bit1)
    (seal_ne_bit0 : sealTile ≠ bit0)
    (seal_ne_bit1 : sealTile ≠ bit1)
    (id : Fin code.tiles.length) :
    (pattern code valid axis bit0 bit1 sealTile bit0_ne_bit1
      seal_ne_bit0 seal_ne_bit1).targetOf id =
        code.decodeTile (code.tiles.get id) := rfl

@[simp]
theorem pattern_code (code : CanonicalTargetCode targetDim)
    (valid : code.Valid) (axis : Fin simulatorDim)
    (bit0 bit1 sealTile : SimulatorTile)
    (bit0_ne_bit1 : bit0 ≠ bit1)
    (seal_ne_bit0 : sealTile ≠ bit0)
    (seal_ne_bit1 : sealTile ≠ bit1)
    (id bit : Fin code.tiles.length) :
    (pattern code valid axis bit0 bit1 sealTile bit0_ne_bit1
      seal_ne_bit0 seal_ne_bit1).code id bit = (id = bit) := by
  simp [pattern, oneHotCode]

@[simp]
theorem pattern_scale (code : CanonicalTargetCode targetDim)
    (valid : code.Valid) (axis : Fin simulatorDim)
    (bit0 bit1 sealTile : SimulatorTile)
    (bit0_ne_bit1 : bit0 ≠ bit1)
    (seal_ne_bit0 : sealTile ≠ bit0)
    (seal_ne_bit1 : sealTile ≠ bit1) :
    (pattern code valid axis bit0 bit1 sealTile bit0_ne_bit1
      seal_ne_bit0 seal_ne_bit1).targetCount = code.tiles.length ∧
    (pattern code valid axis bit0 bit1 sealTile bit0_ne_bit1
      seal_ne_bit0 seal_ne_bit1).width = code.tiles.length := by
  exact ⟨rfl, rfl⟩

end Tile.Simulation.CanonicalOneHotCommitPattern
