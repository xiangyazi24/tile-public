/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Prefix.ReaderChain
public import Tile.Geometry.Segments
public import Tile.Geometry.SegmentCorners
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude

@[expose] public section


/-!
# The chain from the Q6SER handoff to the PROBE6 launch: data and kernel checks

The pieces of the chain (working reset, Q6RET, Q6SEAL; `Tile.Construction.Prefix.ReaderChain`) are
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

The template cells are polylines through turning points (`chainTurns`, `cellsK_poly`, one check
per template), so `chk_nodup`, `chk_sep`, `chk_bsep` and `mem_*` are tests on the corners and the
segment boxes (`nodup_polyline`, `sepX_of_clip` with `Segments.apart_of_clip`), not on the cells.

The generator (`gen_round5_q6ser_lean.py`, `CHAIN_STEPS`) derives the local
blockers from the templates and checks that they are these ones.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen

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

/-! ## The template cells as polylines

The cells of every template are the polyline through its turning points (`chainTurns`): the
working reset's tail, lower paths, west chain and head (`P`, `F`, `M`, `HE`, the serial route
corners of `Tile.Construction.Passes.Delay.StructuralRouteGeometry`), the Q6RET period and terminal (`Q`, `TC`), the seal
(`W`, `HS`) and the exit cell (`X`).  `cellsK_poly` checks this once per template; the facts below
about the cells (memberships, no repeated cell, separation) are then tests on the corners and the
segment boxes (`Tile.Geometry.Segments`), with no cell enumerated. -/

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline covers_single InReg
  region_of_covers ClipApart apart_of_clip nodup_polyline)

/-- The turning points of a template, in the frame of its column. -/
def chainTurns : CKind → List Cell
  | .P => [(-1, 2, 0), (-1, 2, 5), (0, 2, 5), (0, 8, 5), (-1, 8, 5)]
  | .F => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 18, 9), (30, 18, 1), (32, 18, 1),
      (32, 18, -1), (30, 18, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | .M => [(31, 8, 4), (31, 9, 4), (30, 9, 4), (30, 9, 9), (30, 19, 9), (30, 19, 0), (31, 19, 0),
      (31, 19, -1), (30, 19, -1), (30, 8, -1), (30, 8, 5), (-1, 8, 5)]
  | .HE => [(-33, 8, 6), (-35, 8, 6), (-35, 8, 11), (-35, 24, 11), (-35, 24, 4), (-35, 25, 4),
      (-31, 25, 4), (-31, 25, -1), (-33, 25, -1), (-33, 18, -1), (-33, 18, -2), (-1, 18, -2),
      (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | .Q => [(-32, 18, -1), (-32, 18, -2), (-1, 18, -2), (-1, 19, -2), (0, 19, -2), (0, 19, -1)]
  | .TC => [(31, 19, -1), (31, 20, -1), (31, 20, -2), (33, 20, -2), (33, 2, -2), (33, 2, -14),
      (31, 2, -14), (31, 2, -17), (32, 2, -17), (32, 17, -17), (32, 17, -13), (32, 18, -13),
      (31, 18, -13), (31, 16, -13), (31, 16, -17), (-2, 16, -17), (-2, 18, -17), (-2, 18, -16)]
  | .W => [(30, 18, -15), (30, 19, -15), (30, 19, -14), (31, 19, -14), (31, 19, -16), (29, 19, -16),
      (29, 19, -17), (-2, 19, -17), (-2, 18, -17), (-2, 18, -16)]
  | .HS => [(-3, 18, -16), (-3, 17, -16), (-1, 17, -16), (-1, 17, -14), (-1, 18, -14)]
  | .X => [(-1, 18, -13)]

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

theorem cellsK_covers (k : CKind) : Covers (cellsK k) (pieceBoxes (chainTurns k)) := by
  rw [cellsK_poly]
  exact covers_polyline _

/-- Every template cell has `x ∈ [-35, 33]`, read off the corners. -/
theorem cellsK_x (k : CKind) : ∀ c ∈ cellsK k, -35 ≤ c.1 ∧ c.1 ≤ 33 := by
  intro c hc
  have h := region_of_covers (cellsK_covers k) (x0 := -35) (x1 := 33) (y0 := -1000)
    (y1 := 1000) (z0 := -1000) (z1 := 1000) (by cases k <;> decide +kernel) c hc
  unfold InReg at h
  omega

/-! ## Cells supplied by earlier pieces

Each of these cells is a turning point of the templates that supply it, and every turning point
is a template cell (`cellsK_of_turn`: consecutive turning points are aligned, so each lies on the
polyline). -/

/-- Consecutive turning points of every template differ in at most one coordinate. -/
theorem chainTurns_cornersAligned (k : CKind) :
    Tile.Geometry.SegmentCorners.CornersAligned (chainTurns k) := by
  cases k <;> simp [chainTurns, Tile.Geometry.SegmentCorners.CornersAligned,
    Tile.Geometry.SegmentCorners.CornerAligned]

/-- **A turning point of a template is a template cell.** -/
theorem cellsK_of_turn {k : CKind} {c : Cell} (h : c ∈ chainTurns k) : c ∈ cellsK k := by
  rw [cellsK_poly]
  exact Tile.Geometry.SegmentCorners.corner_mem_polyline _ (chainTurns_cornersAligned k) c h

theorem mem_fork : (-1, 8, 5) ∈ cellsK .P ∧ (-1, 8, 5) ∈ cellsK .F ∧ (-1, 8, 5) ∈ cellsK .M :=
  ⟨cellsK_of_turn (by simp [chainTurns]), cellsK_of_turn (by simp [chainTurns]),
    cellsK_of_turn (by simp [chainTurns])⟩

theorem mem_M_reader : (31, 19, -1) ∈ cellsK .M :=
  cellsK_of_turn (by simp [chainTurns])

theorem mem_Q_prev : (0, 19, -1) ∈ cellsK .HE ∧ (0, 19, -1) ∈ cellsK .Q :=
  ⟨cellsK_of_turn (by simp [chainTurns]), cellsK_of_turn (by simp [chainTurns])⟩

theorem mem_F_stop : (32, 18, -1) ∈ cellsK .F :=
  cellsK_of_turn (by simp [chainTurns])

theorem mem_seal : (-2, 18, -16) ∈ cellsK .TC ∧ (-2, 18, -16) ∈ cellsK .W :=
  ⟨cellsK_of_turn (by simp [chainTurns]), cellsK_of_turn (by simp [chainTurns])⟩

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

/-- The column offsets at which two cells with `x ∈ [-35, 33]` can share a lattice column. -/
def nearD : List ℤ := [-2, -1, 0, 1, 2]

/-- **`sepX` from segment boxes**: if the boxes of `L1` are apart from the boxes of `L2` moved by
`32 d` for every bad near offset `d`, no cell of `L1` meets a cell of `L2` at a bad offset. -/
theorem sepX_of_clip {bad : ℤ → Bool} {L1 L2 : List Cell} {S T : List (Cell × Cell)}
    (h1 : Covers L1 S) (h2 : Covers L2 T)
    (hx1 : ∀ p ∈ L1, -35 ≤ p.1 ∧ p.1 ≤ 33) (hx2 : ∀ q ∈ L2, -35 ≤ q.1 ∧ q.1 ≤ 33)
    (hd : ∀ d ∈ nearD, bad d = true → ClipApart S T (32 * d) 0 0) :
    sepX bad L1 L2 = true := by
  unfold sepX
  refine List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr fun q hq => ?_
  show (!(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) && decide ((p.1 - q.1) % 32 = 0) &&
    bad ((p.1 - q.1) / 32))) = true
  cases h : (decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hy, hz⟩, hm⟩, hb⟩ := h
    obtain ⟨hp1, hp2⟩ := hx1 p hp
    obtain ⟨hq1, hq2⟩ := hx2 q hq
    have hpd : p.1 = q.1 + 32 * ((p.1 - q.1) / 32) := by omega
    have hdm : (p.1 - q.1) / 32 ∈ nearD := by
      have hlo : -2 ≤ (p.1 - q.1) / 32 := by omega
      have hhi : (p.1 - q.1) / 32 ≤ 2 := by omega
      have : (p.1 - q.1) / 32 = -2 ∨ (p.1 - q.1) / 32 = -1 ∨ (p.1 - q.1) / 32 = 0 ∨
          (p.1 - q.1) / 32 = 1 ∨ (p.1 - q.1) / 32 = 2 := by omega
      rcases this with e | e | e | e | e <;> rw [e] <;> decide
    exact apart_of_clip h1 h2 (hd _ hdm hb) p hp q hq ⟨hpd, by omega, by omega⟩

theorem chk_nodup (k : CKind) : (cellsK k).Nodup := by
  rw [cellsK_poly]
  cases k
  all_goals exact nodup_polyline (by decide +kernel) (by decide +kernel)

theorem chk_sep (k k' : CKind) : sepX (badT k k') (cellsK k) (cellsK k') = true :=
  sepX_of_clip (cellsK_covers k) (cellsK_covers k') (cellsK_x k) (cellsK_x k')
    (by cases k <;> cases k' <;> decide +kernel)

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
    sepX (fun d => !(bclashB b k d)) [bCell b] (cellsK k) = true :=
  sepX_of_clip (covers_single (bCell b)) (cellsK_covers k)
    (by cases b <;> decide +kernel) (cellsK_x k)
    (by cases b <;> cases k <;> decide +kernel)

end Tile.Construction.Chain.Chain
