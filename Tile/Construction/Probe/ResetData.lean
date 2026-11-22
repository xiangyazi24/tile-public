/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.Chain
public import Tile.Construction.Passes.Shift
public import Tile.Construction.Prefix.ReaderProbeReset
public import Tile.Construction.Probe.ResetBoxes
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Data.Bool
import all Init.Prelude

@[expose] public section


/-!
# The PROBE6 row-to-row reset: pieces and kernel checks

The pieces of the reset (`Tile.Construction.Prefix.ReaderProbeReset`) assembled into the column
template `colT`, and every finite fact `Tile.Construction.Probe.Reset` uses, checked in
the kernel: the local route checks of the tail, the column pieces (both
states, nonfinal and final exit) and the head path from their blockers
(`stock.rawRouteCheck`, as in `pstationOK`); distinct cells; the first
entries of the pieces; the cells the proof reads back (forks, written cells);
and the `sepX` separation facts between the pieces at their column offsets.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Probe (probeDriver luTile)
open Tile.Construction.Probe.ResetBoxes
open Tile.Checker.SegmentBoxes (Cover segBox)

/-! ## The pieces and their kernel checks -/

/-- The column piece at a station, in its frame: the lower path (first column
if `s`), the west chain, the middle fork. -/
def colT (p : Parity) (s : Bool) : List Entry :=
  (if s then resetLowerFirst p else resetLowerMid p) ++ resetWest p ++ resetMfork p

/-- The first entry of a column piece (at `(31, 8, 4)`). -/
def colHead (p : Parity) (s : Bool) : Entry := (colT p s).headD (0, 0, 0, 0)

/-- The first entry of the head path (at `(-1, 8, 6)`). -/
def headHead (p : Parity) : Entry := (resetHead p).headD (0, 0, 0, 0)

/-- The next row's LU, in the frame of the first station: the LU of
`pInitial` at the flipped parity, one generation (`+17`) above `(-1, 1, 1)`. -/
def nextLu (p : Parity) : Entry := (-1, 18, 1, pLu p.flip pInitial)

/-- The exit of a column piece: the next column's lower path one pitch west,
or, after the westmost column, the head path. -/
def colExit (p : Parity) (final : Bool) : Entry :=
  if final then headHead p else atE (col (-1)) (colHead p false)

/-- The guard a column piece reads at the fork it ends on: the guide cell of
the next station (`(-1, 8, 6)` = `(31, 8, 6)` one pitch west), or after the
westmost column the head guard `(-1, 8, 4)` of the first station. -/
def colGuard (final : Bool) : Cell := if final then (-1, 8, 4) else (-1, 8, 6)

/-- The fork a column piece starts from (tail fork or previous middle fork). -/
def colFork : Cell := (31, 8, 5)

theorem col_check (p : Parity) (s final : Bool) :
    stock.rawRouteCheck ([colGuard final, colFork].map cellPos)
      ((colT p s ++ [colExit p final]).map ent) = true := by
  cases p <;> revert s final <;> decide +kernel

theorem colT_cons (p : Parity) (s : Bool) : colT p s = colHead p s :: (colT p s).tail := by
  cases p <;> cases s <;> rfl

theorem colHead_cell (p : Parity) (s : Bool) : (colHead p s).cell = (31, 8, 4) := by
  cases p <;> cases s <;> rfl

theorem headHead_cell (p : Parity) : (headHead p).cell = (-1, 8, 6) := by
  cases p <;> rfl

/-! ### The cells of the pieces, from the source corners

Every piece is a source restart path translated along `x`
(`Tile.Construction.Prefix.ResetSegments`): the tail and the lower paths by `31`
(`Tile.Construction.Prefix.Stitch.tailCorners`, `lowerFirstCorners`, `lowerMiddleCorners`), the west
chain by `31`, the head by `-1` (`headCorners`).  So the cell lists of the pieces are rule-built
lists of the corners, and the facts below are decided on those lists; no generated entry is read. -/

/-- The cells of a piece, rewritten through the source path it translates. -/
theorem cells_of_points {L : List Entry} {P : List Cell} {d : ℤ}
    (hL : L.map resetEntryPt = P.map (resetShift d)) : L.map Entry.cell = P.map (resetShift d) := by
  rw [entry_cell_map, hL]

/-- The cells of a column piece: its lower path, the west chain and the middle fork. -/
def colCells (s : Bool) : List Cell :=
  (Tile.Construction.Prefix.Stitch.points (if s then .lowerFirst else .lowerMiddle)).map
      (resetShift 31) ++
    (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]

theorem colT_cells (p : Parity) (s : Bool) : (colT p s).map Entry.cell = colCells s := by
  cases s
  · change (resetLowerMid p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerMid_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]
  · change (resetLowerFirst p ++ resetWest p ++ resetMfork p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) ++
        (Tile.Construction.Prefix.Stitch.points .west).map (resetShift 31) ++ [(-1, 8, 5)]
    rw [List.map_append, List.map_append, cells_of_points (resetLowerFirst_points p),
      cells_of_points (resetWest_points p), entry_cell_map (resetMfork p), resetMfork_points p]

theorem tail_cells (p : Parity) :
    (resetTail p).map Entry.cell =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  rw [entry_cell_map, resetTail_points]

theorem head_cells (p : Parity) :
    (resetHead p).map Entry.cell = (Tile.Construction.Prefix.ProbeResetLN.points .head).map
        (resetShift (-1)) :=
  cells_of_points (resetHead_points p)

theorem nextLu_cell (p : Parity) : (nextLu p).cell = (-1, 18, 1) := by
  simp only [nextLu, Entry.cell]

/-- The exit of a column piece: the head path's first cell, or the next column's first cell. -/
def colExitCell (final : Bool) : Cell := if final then (-1, 8, 6) else (-1, 8, 4)

theorem colExit_cell (p : Parity) (final : Bool) : (colExit p final).cell = colExitCell final := by
  cases final
  · change (atE (col (-1)) (colHead p false)).cell = (-1, 8, 4)
    have h := colHead_cell p false
    simp only [Entry.cell, Prod.mk.injEq] at h
    simp [atE, col, Entry.cell, h.1, h.2.1, h.2.2]
  · exact headHead_cell p

theorem tail_nodup (p : Parity) : ((resetTail p ++ [colHead p true]).map Entry.cell).Nodup := by
  have h : ((Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++
      [((31, 8, 5) : Cell)] ++
      [((31, 8, 4) : Cell)]).Nodup := by
    decide +kernel
  rw [List.map_append, tail_cells, List.map_singleton, colHead_cell]
  exact h

theorem col_nodup (p : Parity) (s final : Bool) :
    ((colT p s ++ [colExit p final]).map Entry.cell).Nodup := by
  have h : (colCells s ++ [colExitCell final]).Nodup := by
    cases s <;> cases final <;> decide +kernel
  rw [List.map_append, colT_cells, List.map_singleton, colExit_cell]
  exact h

theorem head_nodup (p : Parity) : ((resetHead p ++ [nextLu p]).map Entry.cell).Nodup := by
  have h : ((Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) ++
      [((-1, 18, 1) : Cell)]).Nodup := by
    decide +kernel
  rw [List.map_append, head_cells, List.map_singleton, nextLu_cell]
  exact h

/-- Every column piece ends on the middle fork `(-1, 8, 5)`. -/
theorem col_fork_mem (p : Parity) (s : Bool) : ((-1, 8, 5) : Cell) ∈ (colT p s).map Entry.cell := by
  rw [colT_cells]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The cells the reset writes for the next row and the RET reader: the cap
`(31, 18, 1)` of the first lower path, the reset cell `(31, 19, 0)` of the
middle lower paths, the head marks `(-1, 25, 4)` and `(-1, 21, -1)`. -/
theorem writes_mem (p : Parity) :
    ((31, 18, 1) : Cell) ∈ (colT p true).map Entry.cell ∧
      ((31, 19, 0) : Cell) ∈ (colT p false).map Entry.cell ∧
      ((-1, 25, 4) : Cell) ∈ (resetHead p).map Entry.cell ∧
      ((-1, 21, -1) : Cell) ∈ (resetHead p).map Entry.cell := by
  have h : ((31, 18, 1) : Cell) ∈ colCells true ∧ ((31, 19, 0) : Cell) ∈ colCells false ∧
      ((-1, 25, 4) : Cell) ∈ (Tile.Construction.Prefix.ProbeResetLN.points .head).map
          (resetShift (-1)) ∧
      ((-1, 21, -1) : Cell) ∈ (Tile.Construction.Prefix.ProbeResetLN.points .head).map
          (resetShift (-1)) := by
    decide +kernel
  rw [colT_cells, colT_cells, head_cells]
  exact h

/-! ### Separation

`sepX bad L1 L2`: a cell of `L1` at column `a` and a cell of `L2` at column
`b` differ whenever `bad (b - a)`.  The tail sits at column `0`, column piece
`m` at `-m`, the head path at `-n`; so the tail is east of everything else,
and each column piece is east of the head path. -/

/-- The cells of the head path and its exit. -/
def headCells (p : Parity) : List Cell := (resetHead p ++ [nextLu p]).map Entry.cell

theorem col_covers (p : Parity) (s : Bool) : Cover ((colT p s).map Entry.cell) (colBoxes s) := by
  unfold colT colBoxes
  rw [List.map_append, List.map_append]
  exact ((lower_covers p s).append (west_covers p)).append (mfork_covers p)

theorem headCells_covers (p : Parity) :
    Cover (headCells p) (headBoxes ++ [segBox (-1, 18, 1) (-1, 18, 1)]) := by
  unfold headCells
  rw [List.map_append]
  exact (head_covers p).append (cover_single _)

theorem headHead_covers (p : Parity) :
    Cover [(headHead p).cell] [segBox (-1, 8, 6) (-1, 8, 6)] := by
  rw [headHead_cell]
  exact cover_single _

theorem sep_tail_col (p : Parity) (s : Bool) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) ((colT p s).map Entry.cell) =
      true :=
  sepX_of_covers (tail_covers p) (col_covers p s) (by cases s <;> decide +kernel)

theorem sep_tail_head (p : Parity) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) (headCells p) = true :=
  sepX_of_covers (tail_covers p) (headCells_covers p) (by decide +kernel)

theorem sep_col_head (p : Parity) (s : Bool) :
    sepX (fun d => decide (d ≤ 0)) ((colT p s).map Entry.cell) (headCells p) = true :=
  sepX_of_covers (col_covers p s) (headCells_covers p) (by cases s <;> decide +kernel)

theorem sep_col_col (p : Parity) (s s' : Bool) :
    sepX (fun d => decide (d ≠ 0)) ((colT p s).map Entry.cell) ((colT p s').map Entry.cell) =
      true :=
  sepX_of_covers (col_covers p s) (col_covers p s')
    (by cases s <;> cases s' <;> decide +kernel)

theorem sep_col_exit (p : Parity) (s : Bool) :
    sepX (fun d => decide (d < 0)) ((colT p s).map Entry.cell) [(headHead p).cell] = true :=
  sepX_of_covers (col_covers p s) (headHead_covers p) (by cases s <;> decide +kernel)

end Tile.Construction.Probe.Reset
