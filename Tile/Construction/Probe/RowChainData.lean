/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowReset
public import Tile.Construction.Probe.ResetBoxes
public import Tile.Construction.Passes.SepFilter
public import Tile.Construction.Passes.Lift.ProbeGeometry

@[expose] public section


/-!
# Two probe rows: finite separation facts

The separation facts behind `Tile.Construction.Probe.RowChain`: the footprint of the next PROBE6
row (the eight geometries at the flipped parity, one generation `+17` up)
against the current row's geometries, the reset pieces and the next row's
final exit cell `(31, 19, 0)`.  All are `sepX` checks (`Tile.Construction.Chain.Chain`):
`sepX bad L1 L2` says that a cell of `L1` at column `a` and a cell of `L2`
at column `b` differ whenever `bad (b - a)`.  Each is a check on the boxes of
the source corner segments of both sides (`Tile.Construction.Chain.SepXBoxes.sepX_of_covers`, covers
from `Tile.Construction.Probe.RowReset`); the next row's boxes are the station boxes moved up by
`17`.  No cell of either side is listed.

For unequal columns, `chainOK` certifies separation for every geometry pair.
At the same column, it certifies separation only for opposite parities when
the next geometry reads the bit written by the current geometry (`gOut`).
The current station writes its output bit at `nextReadGuard`, while the next
geometry reading the other bit places a tile there.  The generator mirrors
these checks (`reset_replica`, the chain
part) over the PROBE6 states directly.

`sep_row_next` splits on the offset: at a nonzero offset one box check over the
corner boxes of all eight geometries; at offset `0` the certified pairs are those
of opposite parity whose next station reads the bit `w` the current one wrote
(`chainOK_shape`), one box check per parity, read bit and the two written bits.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset
open Tile.Construction.Probe.RowReset (posCell pgCells probeBoxes shapeBoxes shape_covers
  pgCells_covers)
open Tile.Construction.Probe.ResetBoxes (tailBoxes tail_covers colBoxes headBoxes head_covers)
open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift shiftBox segBox)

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

/-! ## Box covers of the next row -/

theorem upCells_eq (g : ℕ) : upCells g = (pgCells g).map fun c => shift c (0, 17, 0) :=
  List.map_congr_left fun c _ => by
    change (c.1, c.2.1 + 17, c.2.2) = (c.1 + 0, c.2.1 + 17, c.2.2 + 0)
    rw [Int.add_zero, Int.add_zero]

/-- Boxes moved one generation up. -/
def upBoxes (S : List Box) : List Box := S.map fun s => shiftBox s (0, 17, 0)

theorem upCells_covers (g : ℕ) : Cover (upCells g) (upBoxes probeBoxes) := by
  rw [upCells_eq]
  exact (pgCells_covers g).map_shift _

theorem upShape_covers (p b w : Bool) :
    Cover (upCells (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w))
        (upBoxes (shapeBoxes p b w)) := by
  rw [upCells_eq]
  exact (shape_covers p b w).map_shift _

/-! ## The geometry index, its parity, read bit and written bit -/

theorem fin8_shape (g : Fin 8) : ∃ p b w, (g : ℕ) =
    Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w := by
  fin_cases g
  exacts [⟨false, false, false, rfl⟩, ⟨false, true, true, rfl⟩, ⟨false, false, true, rfl⟩,
    ⟨false, true, false, rfl⟩, ⟨true, false, false, rfl⟩, ⟨true, true, true, rfl⟩,
    ⟨true, false, true, rfl⟩, ⟨true, true, false, rfl⟩]

/-- The source station path of flags `p b w` has the cell `(2, 17, 0)` exactly when `w`. -/
theorem positions_write : ∀ p b w : Bool,
    decide (((2, 17, 0) : Cell) ∈ (Tile.Construction.Passes.Lift.ProbeGeometry.positions p b w).map
        posCell) = w := by
  decide

/-- The station of flags `p b w` writes `w`: its geometry is the source station path of
flags `p b w` (`Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry`). -/
theorem gOut_shape (p b w : Bool) : gOut (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) =
    w := by
  unfold gOut pgCells
  rw [← Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry]
  exact positions_write p b w

theorem chainOK_shape (p b w p' b' w' : Bool) (d : ℤ) :
    chainOK (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w)
        (Tile.Construction.Passes.Lift.ProbeGeometry.shape p' b' w') d =
      (d != 0 || (p != p' && b' == w)) := by
  unfold chainOK
  rw [gOut_shape]
  cases p <;> cases b <;> cases w <;> cases p' <;> cases b' <;> cases w' <;> rfl

/-! ## Row against row -/

/-- At a nonzero offset no two station boxes, one a generation up, meet. -/
theorem row_off_boxes : sepAllB (fun d => d != 0) probeBoxes (upBoxes probeBoxes) = true := by
  decide +kernel

/-- At offset `0`, a station of flags `p b w` and the next station of the other parity
reading `w` (written bit `w'`) have no meeting boxes. -/
theorem row_zero_boxes (p b w w' : Bool) :
    sepAllB (fun d => d == 0) (shapeBoxes p b w) (upBoxes (shapeBoxes (!p) w w')) = true := by
  cases p <;> cases b <;> cases w <;> cases w' <;> decide +kernel

/-- Current and next row geometries are disjoint at every permitted column offset; the zero-offset
case requires matching written and read bits. -/
theorem sep_row_next (g g' : Fin 8) :
    sepX (chainOK g g') (pgCells g) (upCells g') = true := by
  obtain ⟨p, b, w, hg⟩ := fin8_shape g
  obtain ⟨p', b', w', hg'⟩ := fin8_shape g'
  rw [hg, hg']
  refine sepX_of_split (bad1 := fun d => d != 0)
    (bad2 := fun d => d == 0 && (p != p' && b' == w)) (fun d hd => ?_)
    (sepX_of_covers (pgCells_covers _) (upCells_covers _) row_off_boxes) ?_
  · change (d != 0) = true ∨ (d == 0 && (p != p' && b' == w)) = true
    rw [chainOK_shape] at hd
    have hne : (d != 0) = !(d == 0) := rfl
    rw [hne] at hd ⊢
    revert hd
    generalize (d == 0) = z
    generalize (p != p' && b' == w) = x
    cases z <;> cases x <;> decide
  · cases hx : (p != p' && b' == w)
    · exact sepX_of_false fun d => Bool.and_false _
    · have hp : p' = !p := by
        revert hx; cases p <;> cases p' <;> cases b' <;> cases w <;> decide
      have hb : b' = w := by
        revert hx; cases p <;> cases p' <;> cases b' <;> cases w <;> decide
      rw [hp, hb]
      simp only [Bool.and_true]
      exact sepX_of_covers (shape_covers _ _ _) (upShape_covers _ _ _) (row_zero_boxes _ _ _ _)

/-! ## Reset pieces against the next row -/

/-- The reset tail misses next-row stations at nonpositive column offsets. -/
theorem sep_tail_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (tail_covers p) (upCells_covers g') (by decide +kernel)

/-- The first reset column misses next-row stations at nonpositive column offsets. -/
theorem sep_colFirst_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (d ≤ 0)) ((colT p true).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (col_covers p true) (upCells_covers g') (by decide +kernel)

/-- Every middle reset column misses next-row station geometries at all column offsets. -/
theorem sep_colMid_next (p : Parity) (g' : Fin 8) :
    sepX (fun _ => true) ((colT p false).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (col_covers p false) (upCells_covers g') (by decide +kernel)

/-- The reset head misses next-row stations at nonnegative column offsets. -/
theorem sep_head_next (p : Parity) (g' : Fin 8) :
    sepX (fun d => decide (0 ≤ d)) ((resetHead p).map Entry.cell) (upCells g') = true :=
  sepX_of_covers (head_covers p) (upCells_covers g') (by decide +kernel)

/-! ## The next row's final exit -/

/-- Every current-row geometry misses the next row final exit at all column offsets. -/
theorem sep_row_final (g : Fin 8) : sepX (fun _ => true) (pgCells g) [finalCell] = true :=
  sepX_of_covers (pgCells_covers g) (cover_single finalCell) (by decide +kernel)

/-- The reset tail misses the next row final exit at every column offset. -/
theorem sep_tail_final (p : Parity) :
    sepX (fun _ => true) ((resetTail p).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (tail_covers p) (cover_single finalCell) (by decide +kernel)

/-- The first reset column misses the next row final exit at every column offset. -/
theorem sep_colFirst_final (p : Parity) :
    sepX (fun _ => true) ((colT p true).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (col_covers p true) (cover_single finalCell) (by decide +kernel)

/-- A middle reset column misses the next row final exit whenever their columns differ. -/
theorem sep_colMid_final (p : Parity) :
    sepX (fun d => d != 0) ((colT p false).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (col_covers p false) (cover_single finalCell) (by decide +kernel)

/-- The reset head misses the next row final exit at every column offset. -/
theorem sep_head_final (p : Parity) :
    sepX (fun _ => true) ((resetHead p).map Entry.cell) [finalCell] = true :=
  sepX_of_covers (head_covers p) (cover_single finalCell) (by decide +kernel)

/-- The head path places `(-1, 18, 0)`, the parent cell of the next row's
first station: it is the last entry of the head path. -/
theorem head_parent_mem (p : Parity) : ((-1, 18, 0) : Cell) ∈ (resetHead p).map Entry.cell := by
  cases p
  · have h : (resetHead .even)[50]? = some ((-1), 18, 0, 105856) := by decide
    exact List.mem_map.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨50, h⟩, Eq.refl _⟩
  · have h : (resetHead .odd)[50]? = some ((-1), 18, 0, 105871) := by decide
    exact List.mem_map.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨50, h⟩, Eq.refl _⟩

end Tile.Construction.Probe.RowChain
