/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.Q6serGen.Chain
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
import all Init.Prelude

@[expose] public section


/-!
# The chain from the Q6SER handoff to the PROBE6 launch: data and kernel checks

The pieces of the chain (working reset, Q6RET, Q6SEAL; `Q6serGen.Chain`) are
translates of nine templates by whole columns.  This module fixes, for every
pair of consecutive piece kinds, the column offset of the next piece
(`dOf`) and the cells the piece needs occupied (`blkOf`, in the frame of the
piece's column), and checks in the kernel:

* `chk_*`: every piece, followed by the first tile of its successor, is a
  whole-stock route certificate from its local blockers (`stepChk`);
* `chk_nodup`, `chk_sep`, `chk_bsep`: the templates have distinct cells; two
  templates meet only at the column offsets listed by `clashB` (or at offset
  `0` for the same kind), and a blocker cell meets a template only at the
  offsets listed by `bclashB`;
* `mem_*`: the cells a piece needs from earlier pieces lie in those pieces.

The generator (`gen_round5_q6ser_lean.py`, `CHAIN_STEPS`) derives the local
blockers from the templates and checks that they are these ones.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6serGen

/-! ## Cells and entries -/

/-- A lattice cell as an integer triple. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- A template entry `(x, y, z, stock row)`. -/
abbrev Entry := ℤ × ℤ × ℤ × ℕ

/-- The cell of a template entry. -/
def Entry.cell (e : Entry) : Cell := (e.1, e.2.1, e.2.2.1)

/-- The lattice position of a cell. -/
def cellPos (c : Cell) : Position 3 := pos c.1 c.2.1 c.2.2

/-- A template entry as a stock route entry. -/
def ent (e : Entry) : Position 3 × Nat := (cellPos e.cell, e.2.2.2)

/-- Translate a cell by a vector. -/
def addCell (v c : Cell) : Cell := (v.1 + c.1, v.2.1 + c.2.1, v.2.2 + c.2.2)

/-- Translate a template entry by a vector (the stock row is kept). -/
def atE (v : Cell) (e : Entry) : Entry := (v.1 + e.1, v.2.1 + e.2.1, v.2.2 + e.2.2.1, e.2.2.2)

/-- Translate a template. -/
def atL (v : Cell) (L : List Entry) : List Entry := L.map (atE v)

/-- The origin of column `c` (pitch `32` along `x`). -/
def col (c : ℤ) : Cell := (32 * c, 0, 0)

/-- The first entry of a template. -/
def headE (k : CKind) : Entry := (chainTmpl k).headD (0, 0, 0, 0)

/-- The cells of a template. -/
def cellsK (k : CKind) : List Cell := (chainTmpl k).map Entry.cell

theorem tmpl_cons (k : CKind) : chainTmpl k = headE k :: (chainTmpl k).tail := by
  cases k <;> rfl

theorem tmpl_X : chainTmpl .X = [headE .X] := rfl

/-! ## Steps between consecutive pieces -/

/-- The column offset from a piece to the next one. -/
def dOf : CKind → CKind → ℤ
  | .M, .HE => 1
  | .HE, .Q => 1
  | .Q, .Q => 1
  | .W, .HS => 0
  | .HS, .X => 0
  | _, _ => -1

theorem dOf_PF : dOf .P .F = -1 := rfl
theorem dOf_FM : dOf .F .M = -1 := rfl
theorem dOf_MM : dOf .M .M = -1 := rfl
theorem dOf_MHE : dOf .M .HE = 1 := rfl
theorem dOf_HEQ : dOf .HE .Q = 1 := rfl
theorem dOf_QQ : dOf .Q .Q = 1 := rfl
theorem dOf_QTC : dOf .Q .TC = -1 := rfl
theorem dOf_TCW : dOf .TC .W = -1 := rfl
theorem dOf_WW : dOf .W .W = -1 := rfl
theorem dOf_WHS : dOf .W .HS = 0 := rfl
theorem dOf_HSX : dOf .HS .X = 0 := rfl

/-- **The local blockers of a step**, in the frame of the current piece: the
producer of the piece's first tile (an earlier piece or an external cell) and
the reader cell of its fork. -/
def blkOf : CKind → CKind → List Cell
  | .P, .F => [(-1, 1, 0), (-1, 8, 6)]
  | .F, .M => [(-1, 8, 6), (31, 8, 5)]
  | .M, .M => [(-1, 8, 6), (31, 8, 5)]
  | .M, .HE => [(-1, 8, 4), (31, 8, 5)]
  | .HE, .Q => [(-33, 8, 5), (-1, 19, -1)]
  | .Q, .Q => [(-32, 19, -1), (-1, 19, -1)]
  | .Q, .TC => [(-32, 19, -1), (0, 18, -1)]
  | .TC, .W => [(-3, 18, -16), (32, 19, -1)]
  | .W, .W => [(-3, 18, -16), (30, 18, -16)]
  | .W, .HS => [(-2, 18, -15), (30, 18, -16)]
  | .HS, .X => [(-2, 18, -16)]
  | _, _ => []

/-- The first entry of the next piece, in the frame of the current one. -/
def nxRel (k k' : CKind) : Entry := atE (col (dOf k k')) (headE k')

/-- **The local route check of a step**: the piece followed by the first tile of
the next piece, from the local blockers. -/
def stepChk (k k' : CKind) : Bool :=
  stock.rawRouteCheck ((blkOf k k').map cellPos) ((chainTmpl k ++ [nxRel k k']).map ent)

theorem chk_PF : stepChk .P .F = true := by decide +kernel
theorem chk_FM : stepChk .F .M = true := by decide +kernel
theorem chk_MM : stepChk .M .M = true := by decide +kernel
theorem chk_MHE : stepChk .M .HE = true := by decide +kernel
theorem chk_HEQ : stepChk .HE .Q = true := by decide +kernel
theorem chk_QQ : stepChk .Q .Q = true := by decide +kernel
theorem chk_QTC : stepChk .Q .TC = true := by decide +kernel
theorem chk_TCW : stepChk .TC .W = true := by decide +kernel
theorem chk_WW : stepChk .W .W = true := by decide +kernel
theorem chk_WHS : stepChk .W .HS = true := by decide +kernel
theorem chk_HSX : stepChk .HS .X = true := by decide +kernel

/-! ## Cells supplied by earlier pieces -/

theorem mem_fork : (-1, 8, 5) ∈ cellsK .P ∧ (-1, 8, 5) ∈ cellsK .F ∧ (-1, 8, 5) ∈ cellsK .M := by
  decide +kernel

theorem mem_M_reader : (31, 19, -1) ∈ cellsK .M := by decide +kernel

theorem mem_Q_prev : (0, 19, -1) ∈ cellsK .HE ∧ (0, 19, -1) ∈ cellsK .Q := by decide +kernel

theorem mem_F_stop : (32, 18, -1) ∈ cellsK .F := by decide +kernel

theorem mem_seal : (-2, 18, -16) ∈ cellsK .TC ∧ (-2, 18, -16) ∈ cellsK .W := by decide +kernel

/-! ## The two ends -/

theorem headE_P : headE .P = (-1, 2, 0, qHead) := by decide +kernel

theorem headE_X : headE .X = (-1, 18, -13, pLu .even pInitial) := by decide +kernel

/-! ## Separation at pitch `32` -/

/-- **Kernel separation check.**  No cell of `L1` at column `a` meets a cell of
`L2` at column `b` whenever `bad (b - a)` holds. -/
def sepX (bad : ℤ → Bool) (L1 L2 : List Cell) : Bool :=
  L1.all fun p => L2.all fun q =>
    !(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))

/-- The column offsets `b - a` at which a template of kind `k` at column `a`
meets a template of kind `k'` at column `b` (besides `0` for `k = k'`). -/
def clashB : CKind → CKind → ℤ → Bool
  | .P, .F, d => decide (d = 0)
  | .P, .M, d => decide (d = 0)
  | .F, .P, d => decide (d = 0)
  | .F, .M, d => decide (d = 0)
  | .F, .HE, d => decide (d = 2)
  | .F, .Q, d => decide (d = 2)
  | .M, .P, d => decide (d = 0)
  | .M, .F, d => decide (d = 0)
  | .M, .HE, d => decide (d = 2)
  | .M, .TC, d => decide (d = 0)
  | .HE, .F, d => decide (d = -2)
  | .HE, .M, d => decide (d = -2)
  | .HE, .HE, d => decide (d = -1 ∨ d = 1)
  | .HE, .Q, d => decide (d = -1 ∨ d = 0)
  | .HE, .TC, d => decide (d = -2)
  | .Q, .F, d => decide (d = -2)
  | .Q, .HE, d => decide (d = 0 ∨ d = 1)
  | .Q, .TC, d => decide (d = -2)
  | .TC, .M, d => decide (d = 0)
  | .TC, .HE, d => decide (d = 2)
  | .TC, .Q, d => decide (d = 2)
  | .TC, .TC, d => decide (d = -1 ∨ d = 1)
  | .TC, .W, d => decide (d = 0)
  | .TC, .X, d => decide (d = 1)
  | .W, .TC, d => decide (d = 0)
  | .X, .TC, d => decide (d = -1)
  | _, _, _ => false

/-- The offsets that must be separated for a pair of kinds. -/
def badT (k k' : CKind) (d : ℤ) : Bool :=
  !(clashB k k' d) && !(decide (k = k') && decide (d = 0))

theorem chk_nodup (k : CKind) : (cellsK k).Nodup := by
  cases k <;> decide +kernel

theorem chk_sep (k k' : CKind) : sepX (badT k k') (cellsK k) (cellsK k') = true := by
  cases k <;> cases k' <;> decide +kernel

/-- The external blocker kinds: the fork of the last Q6SER station, the guide
and the DRP cells of the working row, the seal marks and the seal west cell. -/
inductive BKind where
  | qfork | guide | drp | mark | bw
  deriving DecidableEq, Repr

/-- The cell of an external blocker, in the frame of its column. -/
def bCell : BKind → Cell
  | .qfork => (-1, 1, 0)
  | .guide => (-1, 8, 6)
  | .drp => (-1, 8, 4)
  | .mark => (-3, 18, -16)
  | .bw => (-2, 18, -15)

/-- The column offsets at which a blocker meets a template. -/
def bclashB : BKind → CKind → ℤ → Bool
  | .guide, .HE, d => decide (d = 1)
  | .drp, .F, d => decide (d = -1)
  | .drp, .M, d => decide (d = -1)
  | .mark, .HS, d => decide (d = 0)
  | .bw, .W, d => decide (d = -1)
  | _, _, _ => false

theorem chk_bsep (b : BKind) (k : CKind) :
    sepX (fun d => !(bclashB b k d)) [bCell b] (cellsK k) = true := by
  cases b <;> cases k <;> decide +kernel

end Tile.Section4.Round3.PassDriverChain
