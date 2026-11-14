/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChain
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Section4.Round3.Q6serGen.ProbeReset
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Init.Data.Bool
import all Init.Prelude

@[expose] public section


/-!
# The PROBE6 row-to-row reset: pieces and kernel checks

The pieces of the reset (`Q6serGen.ProbeReset`) assembled into the column
template `colT`, and every finite fact `PassDriverProbeReset` uses, checked in
the kernel: the local route checks of the tail, the column pieces (both
states, nonfinal and final exit) and the head path from their blockers
(`stock.rawRouteCheck`, as in `pstationOK`); distinct cells; the first
entries of the pieces; the cells the proof reads back (forks, written cells);
and the `sepX` separation facts between the pieces at their column offsets.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverProbeReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbe (probeDriver luTile)

/-! ## The pieces and their kernel checks -/

/-- The column piece at a station, in its frame: the lower path (first column
if `s`), the west chain, the middle fork. -/
def colT (p : Parity) (s : Bool) : List Entry :=
  (if s then resetLowerFirst p else resetLowerMid p) ++ resetWest p ++ resetMfork p

/-- The first entry of a column piece (at `(31, 8, 4)`). -/
def colHead (p : Parity) (s : Bool) : Entry := (colT p s).headD (0, 0, 0, 0)

/-- The first entry of the head path (at `(-1, 8, 6)`). -/
def headHead (p : Parity) : Entry := (resetHead p).headD (0, 0, 0, 0)

/-- The first entry of the continue tail (at `(31, 2, 0)`). -/
def tailHead (p : Parity) : Entry := (resetTail p).headD (0, 0, 0, 0)

/-- The next row's LU, in the frame of the first station: the LU of
`pInitial` at the flipped parity, one generation (`+17`) above `(-1, 1, 1)`. -/
def nextLu (p : Parity) : Entry := (-1, 18, 1, pLu p.flip pInitial)

/-- The exit of a column piece: the next column's lower path one pitch west,
or, after the westmost column, the head path. -/
def colExit (p : Parity) (final : Bool) : Entry :=
  if final then headHead p else atE (col (-1)) (colHead p false)

/-- The blockers of the tail: the fork of the last station and its guide cell. -/
def tailBlk : List Cell := [(31, 1, 0), (31, 8, 6)]

/-- The guard a column piece reads at the fork it ends on: the guide cell of
the next station (`(-1, 8, 6)` = `(31, 8, 6)` one pitch west), or after the
westmost column the head guard `(-1, 8, 4)` of the first station. -/
def colGuard (final : Bool) : Cell := if final then (-1, 8, 4) else (-1, 8, 6)

/-- The fork a column piece starts from (tail fork or previous middle fork). -/
def colFork : Cell := (31, 8, 5)

/-- The blocker of the head path: the last middle fork. -/
def headBlk : List Cell := [(-1, 8, 5)]

theorem tail_check (p : Parity) :
    stock.rawRouteCheck (tailBlk.map cellPos) ((resetTail p ++ [colHead p true]).map ent) = true := by
  cases p <;> decide +kernel

theorem col_check (p : Parity) (s final : Bool) :
    stock.rawRouteCheck ([colGuard final, colFork].map cellPos)
      ((colT p s ++ [colExit p final]).map ent) = true := by
  cases p <;> revert s final <;> decide +kernel

theorem head_check (p : Parity) :
    stock.rawRouteCheck (headBlk.map cellPos) ((resetHead p ++ [nextLu p]).map ent) = true := by
  cases p <;> decide +kernel

theorem tail_nodup (p : Parity) : ((resetTail p ++ [colHead p true]).map Entry.cell).Nodup := by
  cases p <;> decide +kernel

theorem col_nodup (p : Parity) (s final : Bool) :
    ((colT p s ++ [colExit p final]).map Entry.cell).Nodup := by
  cases p <;> revert s final <;> decide +kernel

theorem head_nodup (p : Parity) : ((resetHead p ++ [nextLu p]).map Entry.cell).Nodup := by
  cases p <;> decide +kernel

theorem tail_cons (p : Parity) :
    ∃ r, resetTail p = (31, 2, 0, (pHead p (pDone false)).getD 0) :: r := by
  refine ⟨(resetTail p).tail, ?_⟩
  cases p <;> decide +kernel

theorem colT_cons (p : Parity) (s : Bool) : colT p s = colHead p s :: (colT p s).tail := by
  cases p <;> cases s <;> rfl

theorem head_cons (p : Parity) : resetHead p = headHead p :: (resetHead p).tail := by
  cases p <;> rfl

theorem colHead_cell (p : Parity) (s : Bool) : (colHead p s).cell = (31, 8, 4) := by
  cases p <;> cases s <;> rfl

theorem headHead_cell (p : Parity) : (headHead p).cell = (-1, 8, 6) := by
  cases p <;> rfl

/-- The tail ends on the reset fork. -/
theorem tail_fork_mem (p : Parity) : colFork ∈ (resetTail p).map Entry.cell := by
  cases p <;> decide +kernel

/-- Every column piece ends on the middle fork `(-1, 8, 5)`. -/
theorem col_fork_mem (p : Parity) (s : Bool) : ((-1, 8, 5) : Cell) ∈ (colT p s).map Entry.cell := by
  cases p <;> cases s <;> decide +kernel

/-- The cells the reset writes for the next row and the RET reader: the cap
`(31, 18, 1)` of the first lower path, the reset cell `(31, 19, 0)` of the
middle lower paths, the head marks `(-1, 25, 4)` and `(-1, 21, -1)`. -/
theorem writes_mem (p : Parity) :
    ((31, 18, 1) : Cell) ∈ (colT p true).map Entry.cell ∧
      ((31, 19, 0) : Cell) ∈ (colT p false).map Entry.cell ∧
      ((-1, 25, 4) : Cell) ∈ (resetHead p).map Entry.cell ∧
      ((-1, 21, -1) : Cell) ∈ (resetHead p).map Entry.cell := by
  cases p <;> decide +kernel

/-! ### Separation

`sepX bad L1 L2`: a cell of `L1` at column `a` and a cell of `L2` at column
`b` differ whenever `bad (b - a)`.  The tail sits at column `0`, column piece
`m` at `-m`, the head path at `-n`; so the tail is east of everything else,
and each column piece is east of the head path. -/

/-- The cells of the head path and its exit. -/
def headCells (p : Parity) : List Cell := (resetHead p ++ [nextLu p]).map Entry.cell

theorem sep_tail_col (p : Parity) (s : Bool) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) ((colT p s).map Entry.cell) =
      true := by
  cases p <;> cases s <;> decide +kernel

theorem sep_tail_head (p : Parity) :
    sepX (fun d => decide (d ≤ 0)) ((resetTail p).map Entry.cell) (headCells p) = true := by
  cases p <;> decide +kernel

theorem sep_col_head (p : Parity) (s : Bool) :
    sepX (fun d => decide (d ≤ 0)) ((colT p s).map Entry.cell) (headCells p) = true := by
  cases p <;> cases s <;> decide +kernel

theorem sep_col_col (p : Parity) (s s' : Bool) :
    sepX (fun d => decide (d ≠ 0)) ((colT p s).map Entry.cell) ((colT p s').map Entry.cell) =
      true := by
  cases p <;> cases s <;> cases s' <;> decide +kernel

theorem sep_col_exit (p : Parity) (s : Bool) :
    sepX (fun d => decide (d < 0)) ((colT p s).map Entry.cell) [(headHead p).cell] = true := by
  cases p <;> cases s <;> decide +kernel

end Tile.Section4.Round3.PassDriverProbeReset
