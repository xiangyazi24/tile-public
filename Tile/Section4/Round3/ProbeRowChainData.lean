/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.ProbeRowReset
public import Tile.Section4.Round3.PassDriverSepFilter

@[expose] public section


/-!
# Two probe rows: finite separation facts

The kernel checks behind `ProbeRowChain`: the footprint of the next PROBE6
row (the eight geometries at the flipped parity, one generation `+17` up)
against the current row's geometries, the reset pieces and the next row's
final exit cell `(31, 19, 0)`.  All are `sepX` checks (`PassDriverChain`):
`sepX bad L1 L2` says that a cell of `L1` at column `a` and a cell of `L2`
at column `b` differ whenever `bad (b - a)`.

For unequal columns, `chainOK` certifies separation for every geometry pair.
At the same column, it certifies separation only for opposite parities when
the next geometry reads the bit written by the current geometry (`gOut`).
The current station writes its output bit at `nextReadGuard`, while the next
geometry reading the other bit places a tile there.  The generator mirrors
these checks (`reset_replica`, the chain
part) over the PROBE6 states directly.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeRowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.ProbeRowReset (posCell pgCells)

/-- A cell one generation up. -/
def upCell (c : Cell) : Cell := (c.1, c.2.1 + 17, c.2.2)

/-- The cells of the PROBE6 geometry `g`, one generation up. -/
def upCells (g : ℕ) : List Cell := (pgCells g).map upCell

/-- The bit written by a station of geometry `g`: its cell `(2, 17, 0)`
(`nextReadGuard true`) is present. -/
def gOut (g : ℕ) : Bool := decide (((2, 17, 0) : Cell) ∈ pgCells g)

/-- Certified separation conditions for current geometry `g` and next geometry
`g'`: unequal columns are always separated; at the same column, separation is
certified for opposite parities (`g / 4 ≠ g' / 4`) when `g'` reads the bit
written by `g`. -/
def chainOK (g g' : ℕ) (d : ℤ) : Bool :=
  d != 0 || (g / 4 != g' / 4 && g' % 2 == (if gOut g then 1 else 0))

/-- The next row's final exit cell `(31, 2, 0) + (0, 17, 0)`. -/
def finalCell : Cell := (31, 19, 0)

/-- Current and next row geometries are disjoint at every permitted column offset; the zero-offset case requires matching written and read bits. -/
theorem sep_row_next (g g' : Fin 8) :
    sepX (chainOK g g') (pgCells g) (upCells g') = true := by
  apply sepX_of_filter
  revert g g'
  decide +kernel

/-- The reset tail misses next-row stations at nonpositive column offsets. -/
theorem sep_tail_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) (upCells g') = true := by
  cases p <;> fin_cases g' <;> decide +kernel

/-- The first reset column misses next-row stations at nonpositive column offsets. -/
theorem sep_colFirst_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) ((colT p true).map Entry.cell) (upCells g') = true := by
  cases p <;> fin_cases g' <;> decide +kernel

/-- Every middle reset column misses next-row station geometries at all column offsets. -/
theorem sep_colMid_next (p : Parity) (g' : Fin 8) :
    sepX (fun _ => true) ((colT p false).map Entry.cell) (upCells g') = true := by
  cases p <;> fin_cases g' <;> decide +kernel

/-- The reset head misses next-row stations at nonnegative column offsets. -/
theorem sep_head_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (0 ≤ d)) ((resetHead p).map Entry.cell) (upCells g') = true := by
  cases p <;> fin_cases g' <;> decide +kernel

/-- Every current-row geometry misses the next row final exit at all column offsets. -/
theorem sep_row_final (g : Fin 8) : sepX (fun _ => true) (pgCells g) [finalCell] = true := by
  fin_cases g <;> decide +kernel

/-- The reset tail misses the next row final exit at every column offset. -/
theorem sep_tail_final (p : Parity) :
    sepX (fun _ => true) ((resetTail p).map Entry.cell) [finalCell] = true := by
  cases p <;> decide +kernel

/-- The first reset column misses the next row final exit at every column offset. -/
theorem sep_colFirst_final (p : Parity) :
    sepX (fun _ => true) ((colT p true).map Entry.cell) [finalCell] = true := by
  cases p <;> decide +kernel

/-- A middle reset column misses the next row final exit whenever their columns differ. -/
theorem sep_colMid_final (p : Parity) :
    sepX (fun d => d != 0) ((colT p false).map Entry.cell) [finalCell] = true := by
  cases p <;> decide +kernel

/-- The reset head misses the next row final exit at every column offset. -/
theorem sep_head_final (p : Parity) :
    sepX (fun _ => true) ((resetHead p).map Entry.cell) [finalCell] = true := by
  cases p <;> decide +kernel

/-- The head path places `(-1, 18, 0)`, the parent cell of the next row's
first station. -/
theorem head_parent_mem (p : Parity) : ((-1, 18, 0) : Cell) ∈ (resetHead p).map Entry.cell := by
  cases p <;> decide +kernel

end Tile.Section4.Round3.ProbeRowChain
