/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.Stock
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Tile.Geometry.Segments
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Construction.Return.Generated
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Fintype.Option
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Array.Basic
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Order.Hom.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Order.RelIso.Basic
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Init.Data.Array.DecidableEq
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Finset.Option
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# The winner return RET is physically forced

The winner return (P7; ROUND3 6.6, R4.md section 6.6, `design-round3/MISC/walker.py`)
is a single serial walker.  From the `+z` face of the winning claim it climbs,
runs south and west over the terminal probe row (RET_START, the 92-cell apex39
version of R5 G1), and then reads two rulers that the probe left behind:

* **route A** (bit anchors `a_i = (32 i, 17 m, 0)`, `i = n, …, 0`): at every
  anchor the walker descends to the fork `F_A = (-1, 8, 5)`, whose `cont` face
  points at `c_A = (-1, 8, 4)` and whose `stop` face points at
  `s_A = (-1, 8, 6)`.  The probe occupies `s_A` at every `i ≥ 1` and `c_A` at
  `i = 0`; at temperature one only the branch whose cell is vacant can attach.
  `cont` walks to the next anchor, `stop` walks to the top of route B.
* **route B** (row anchors `b_g = (0, 17 g, 0)`, `g = m, …, 0`): the same with
  the fork `F_B = (0, 4, -1)` reading `s_B = (-1, 4, -1)` (occupied for
  `g ≥ 1`, by the head of the probe row `g - 1`) and `c_B = (0, 3, -1)`
  (occupied for `g = 0`, by the Q6SER BACKWRITE corridor).  This is the R5
  route B of RET-B-FIX (`design-round5/RET-B/retb-design.json`); the R4 fork
  `(-2, 2, -1)` had both branch cells occupied on the actual row-0 residue.
  The `g = 0` stop ends at `KONN = (-2, -4, 12)`, whose `-x` face is the input
  of route C'.

No marker is written: the walker only reads.  The number of periods of each
ruler is the number of anchors the probe produced, so the walk has length
`50 (n + 1) + 53 (m + 1) + 61` (`walk_length`).

## Statement

`ret_forced`: on the RET stock (`Tile.Construction.Return.Generated.tileSet`: the RET
walker family, the route C'/D' family of the G1-DPRIME design, the claim, and
the demo seed types) at temperature one, for **every** `n m : ℕ`, from any state
satisfying `RetCut` there is one forced prefix whose placements are exactly the
walk, and whose endpoint has exactly one attachable move: the first tile of
route C' at `KONN + (-1, 0, 0)`.

`RetCut` is the local entry context required by the winner-return theorem;
intended to be supplied by the probe/claim residue: the claim and the reader
cells (`s_A` at `a_1 … a_n`, `c_A` at `a_0`, `s_B` at `b_1 … b_m`, `c_B` at `b_0`)
are occupied, the walk and the C' entry cell are vacant, and the first
RET_START tile is the only attachable move.  The census C6-i
(`design-round4/C/ret_context.py`, 21 local classes) covers the pre-RET-B-FIX
route B (fork `(-2, 2, -1)`); it is not a producer census for the current
route B (`design-round5/RET-B/retb-design.json`).  `PassDriverReturnInstance`
exhibits genuine seeded systems that satisfy `RetCut` (non-vacuity).

## Proof

The walk is one route; `route_forcedPrefix_handoff` needs its whole-stock
certificate `RouteOK` from the blocker set and the nodup of its cells.

* `RouteOK` is assembled from nine kernel-checked local route checks (the
  start, the A period, the A stop, the B period and the B stop, each with its
  `cont` or `stop` exit), translated to their anchors (`RouteOK.translate`),
  glued by `routeOK_append` and weakened to the global occupied set by
  `routeOK_mono`; the local blockers of each piece are its producer (the
  previous fork, or the claim) and one reader.
* The cells are distinct and avoid the blockers (`walk_fresh`): within route A
  every piece is a template at an `x`-pitch-`32` offset (`sepA`), within route
  B at a `y`-pitch-`17` offset (`sepB`).  Route A without ASTOP lies at
  `y ≥ 17 m + 8` and route B at `y ≤ 17 m + 5`; ASTOP (`y = 17 m + 3 … 17 m + 8`,
  at `a_0 = b_m`) is separated from route B by `sepB` checks.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.Generated

/-! ## Cells, anchors and translated entries -/

/-- Translate a cell by a vector. -/
def addCell (v c : Cell) : Cell := (v.1 + c.1, v.2.1 + c.2.1, v.2.2 + c.2.2)

/-- Translate a template entry by a vector (the stock row is kept). -/
def atE (v : Cell) (e : Entry) : Entry := (v.1 + e.1, v.2.1 + e.2.1, v.2.2 + e.2.2.1, e.2.2.2)

/-- Translate a template. -/
def atL (v : Cell) (L : List Entry) : List Entry := L.map (atE v)

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem decode_atE (v : Cell) (e : Entry) :
    decodeEntry (atE v e) = translateMove (cellPos v) (decodeEntry e) := by
  show (cellPos (atE v e).cell, inventoryTileAt (atE v e).row) =
    (Position.translate (cellPos v) (cellPos e.cell), inventoryTileAt e.row)
  rw [atE_cell, cellPos_addCell]
  rfl

theorem addCell_injective (v : Cell) : Function.Injective (addCell v) := by
  intro a b h
  simp only [addCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

/-- The bit anchor `a_i` of route A (on the row `17 m` of the terminal pass). -/
def aAnchor (m : ℕ) (i : ℤ) : Cell := (32 * i, 17 * (m : ℤ), 0)

/-- The row anchor `b_g` of route B. -/
def bAnchor (g : ℤ) : Cell := (0, 17 * g, 0)

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

/-! ## The walk -/

/-- One period of route A in the frame of its anchor `a_i`: ACONT from the fork
of `a_(i+1)`, then AIN and the fork of `a_i`. -/
def aPeriod : List Entry := acontT ++ ainFork

/-- One period of route B in the frame of its anchor `b_g`. -/
def bPeriod : List Entry := bcontT ++ binFork

/-- The periods of route A at the anchors `a_(k-1), …, a_0`, in walking order. -/
def aTail (m : ℕ) : ℕ → List Entry
  | 0 => []
  | i + 1 => atL (aAnchor m i) aPeriod ++ aTail m i

/-- The periods of route B at the anchors `b_(k-1), …, b_0`, in walking order. -/
def bTail : ℕ → List Entry
  | 0 => []
  | g + 1 => atL (bAnchor g) bPeriod ++ bTail g

/-- **The winner return** with `n + 1` bit anchors and `m + 1` row anchors, in
walking order: RET_START and the first AIN/fork at `a_n`, the A periods, ASTOP
with the first BIN/fork at `a_0 = b_m`, the B periods, BSTOP at `b_0`. -/
def walk (n m : ℕ) : List Entry :=
  atL (aAnchor m n) (startT ++ ainFork) ++ aTail m n ++ atL (bAnchor m) (astopT ++ binFork) ++
    bTail m ++ bstopT

/-- The first tile of RET_START (at `a_n + (49, 39, 1)`). -/
def startHead : Entry := startT.headD (0, 0, 0, 0)

theorem startT_cons : startT = startHead :: startT.tail := (rfl)

theorem walk_cons' (n m : ℕ) :
    walk n m = atE (aAnchor m n) startHead :: (atL (aAnchor m n) (startT.tail ++ ainFork) ++
      aTail m n ++ atL (bAnchor m) (astopT ++ binFork) ++ bTail m ++ bstopT) := by
  conv_lhs => rw [walk, startT_cons]
  rfl

/-! ### The templates by rule

Every route template walks an axis-aligned polyline through a few corners
(`Tile.Geometry.Segments.polyline`), and the stock rows of RET_START are three consecutive runs
(the climb, the south run, the west run) between the claim's neighbour and the end cell.
`templates_rule` is the one comparison of these rules with the installed entries; the template
lengths and every geometric check below (`chk_nodup`, `chk_sepA`, `chk_sepB`, `chk_band`,
`chk_sepAstop`, the first entries in `chk_heads`) are read off the rules. -/

open Tile.Geometry.Segments (polyline)

/-- RET_START: the climb `z = 1 … 12` above the claim, south to `y = 8`, west to `x = 0`. -/
def startCorners : List Cell := [(49, 39, 1), (49, 39, 12), (49, 8, 12), (0, 8, 12)]
/-- AIN and the fork `F_A`. -/
def ainCorners : List Cell := [(-1, 8, 12), (-2, 8, 12), (-2, 8, 5), (-1, 8, 5)]
/-- ACONT from the fork of `a_(i+1)` to `a_i + (0, 8, 12)`. -/
def acontCorners : List Cell := [(31, 8, 4), (2, 8, 4), (2, 8, 5), (0, 8, 5), (0, 8, 12)]
/-- ASTOP from `s_A` to `(-2, 3, 12)`. -/
def astopCorners : List Cell := [(-1, 8, 6), (-1, 7, 6), (-2, 7, 6), (-2, 3, 6), (-2, 3, 12)]
/-- BIN and the fork `F_B`. -/
def binCorners : List Cell :=
  [(-2, 2, 12), (-2, 2, 11), (1, 2, 11), (1, 4, 11), (1, 4, 1), (0, 4, 1), (0, 4, -1)]
/-- BCONT from the fork of `b_(g+1)` to `b_g + (-2, 3, 12)`. -/
def bcontCorners : List Cell := [(0, 20, -1), (0, 17, -1), (-2, 17, -1), (-2, 3, -1), (-2, 3, 12)]
/-- BSTOP from `s_B` to `KONN = (-2, -4, 12)`. -/
def bstopCorners : List Cell :=
  [(-1, 4, -1), (-1, 5, -1), (1, 5, -1), (1, 5, 3), (-1, 5, 3), (-1, 2, 3), (-2, 2, 3),
    (-2, -4, 3), (-2, -4, 12)]

/-- The stock rows of RET_START: the claim's `+z` neighbour (row `1`), the climb
(rows `51 … 60`), the south run (rows `109 … 139`), the west run (rows `246 … 294`) and the end
cell (row `296`). -/
def startRows : List ℕ :=
  [1] ++ List.range' 51 10 ++ List.range' 109 31 ++ List.range' 246 49 ++ [296]

/-- **The installed templates are their rules**: the one comparison with the generated entries
(cells of the seven templates, the RET_START rows, the claim and C' entry cells, and the first
entries of the four continuation templates), as one Boolean of equality tests. -/
theorem templates_rule_check :
    (startT.map Entry.cell == polyline startCorners && startT.map Entry.row == startRows &&
      ainFork.map Entry.cell == polyline ainCorners &&
      acontT.map Entry.cell == polyline acontCorners &&
      astopT.map Entry.cell == polyline astopCorners &&
      binFork.map Entry.cell == polyline binCorners &&
      bcontT.map Entry.cell == polyline bcontCorners &&
      bstopT.map Entry.cell == polyline bstopCorners &&
      claimEntry.cell == ((49, 39, 0) : Cell) && cprimeIn.cell == ((-3, -4, 12) : Cell) &&
      acontT.head? == some (atE (32, 0, 0) aContExit) && astopT.head? == some aStopExit &&
      bcontT.head? == some (atE (0, 17, 0) bContExit) && bstopT.head? == some bStopExit) =
      true := by
  decide +kernel

/-- The rule comparison as propositions. -/
theorem templates_rule :
    startT.map Entry.cell = polyline startCorners ∧ startT.map Entry.row = startRows ∧
    ainFork.map Entry.cell = polyline ainCorners ∧
    acontT.map Entry.cell = polyline acontCorners ∧
    astopT.map Entry.cell = polyline astopCorners ∧
    binFork.map Entry.cell = polyline binCorners ∧
    bcontT.map Entry.cell = polyline bcontCorners ∧
    bstopT.map Entry.cell = polyline bstopCorners ∧
    claimEntry.cell = (49, 39, 0) ∧ cprimeIn.cell = (-3, -4, 12) ∧
    acontT.head? = some (atE (32, 0, 0) aContExit) ∧ astopT.head? = some aStopExit ∧
    bcontT.head? = some (atE (0, 17, 0) bContExit) ∧ bstopT.head? = some bStopExit := by
  have h := templates_rule_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem startT_cells : startT.map Entry.cell = polyline startCorners := templates_rule.1
/-- The stock rows of the installed RET_START are `startRows`. -/
theorem startT_rows : startT.map Entry.row = startRows := templates_rule.2.1
theorem ainFork_cells : ainFork.map Entry.cell = polyline ainCorners := templates_rule.2.2.1
theorem acontT_cells : acontT.map Entry.cell = polyline acontCorners := templates_rule.2.2.2.1
theorem astopT_cells : astopT.map Entry.cell = polyline astopCorners :=
  templates_rule.2.2.2.2.1
theorem binFork_cells : binFork.map Entry.cell = polyline binCorners :=
  templates_rule.2.2.2.2.2.1
theorem bcontT_cells : bcontT.map Entry.cell = polyline bcontCorners :=
  templates_rule.2.2.2.2.2.2.1
theorem bstopT_cells : bstopT.map Entry.cell = polyline bstopCorners :=
  templates_rule.2.2.2.2.2.2.2.1
theorem claimEntry_cell : claimEntry.cell = (49, 39, 0) := templates_rule.2.2.2.2.2.2.2.2.1
theorem cprimeIn_cell : cprimeIn.cell = (-3, -4, 12) := templates_rule.2.2.2.2.2.2.2.2.2.1

theorem length_of_cells {L : List Entry} {R : List Cell} (h : L.map Entry.cell = R) :
    L.length = R.length := by
  rw [← h, List.length_map]

/-- The RET_START rows are distinct. -/
theorem startRows_nodup : startRows.Nodup := by
  decide +kernel

/-- RET_START has 92 cells. -/
theorem length_startT : startT.length = 92 := by
  have h : startRows.length = 92 := by decide +kernel
  rw [← h, ← startT_rows, List.length_map]

/-- The lengths of the other six templates, read off their rules. -/
theorem template_lengths :
    ainFork.length = 10 ∧ acontT.length = 40 ∧ astopT.length = 13 ∧ binFork.length = 20 ∧
      bcontT.length = 33 ∧ bstopT.length = 29 := by
  have h : (polyline ainCorners).length = 10 ∧ (polyline acontCorners).length = 40 ∧
      (polyline astopCorners).length = 13 ∧ (polyline binCorners).length = 20 ∧
      (polyline bcontCorners).length = 33 ∧ (polyline bstopCorners).length = 29 := by
    decide +kernel
  rw [length_of_cells ainFork_cells, length_of_cells acontT_cells, length_of_cells astopT_cells,
    length_of_cells binFork_cells, length_of_cells bcontT_cells, length_of_cells bstopT_cells]
  exact h

/-! ## Reader cells and the blocker list -/

/-- `s_A`, read at a bit anchor: occupied at every `a_i` with `i ≥ 1`. -/
def saCell : Cell := (-1, 8, 6)
/-- `c_A`, read at a bit anchor: occupied at `a_0`. -/
def caCell : Cell := (-1, 8, 4)
/-- `s_B`, read at a row anchor: occupied at every `b_g` with `g ≥ 1`. -/
def sbCell : Cell := (-1, 4, -1)
/-- `c_B`, read at a row anchor: occupied at `b_0`. -/
def cbCell : Cell := (0, 3, -1)
/-- `s_A` of `a_(i+1)` in the frame of `a_i`. -/
def saNext : Cell := (31, 8, 6)
/-- `s_B` of `b_(g+1)` in the frame of `b_g`. -/
def sbNext : Cell := (-1, 21, -1)
/-- The fork `F_A` of a bit anchor. -/
def forkA : Cell := (-1, 8, 5)
/-- The fork `F_B` of a row anchor. -/
def forkB : Cell := (0, 4, -1)

/-- Copies of a cell template at the anchors `a_(k-1), …, a_0`. -/
def famA (m : ℕ) (T : List Cell) : ℕ → List Cell
  | 0 => []
  | i + 1 => T.map (addCell (aAnchor m i)) ++ famA m T i

/-- Copies of a cell template at the anchors `b_(k-1), …, b_0`. -/
def famB (T : List Cell) : ℕ → List Cell
  | 0 => []
  | g + 1 => T.map (addCell (bAnchor g)) ++ famB T g

/-- The route-A blockers: the claim, `s_A` at `a_1 … a_n`, `c_A` at `a_0`. -/
def blockersA (n m : ℕ) : List Cell :=
  addCell (aAnchor m n) claimEntry.cell :: (famA m [saNext] n ++ [addCell (aAnchor m 0) caCell])

/-- The route-B blockers: `s_B` at `b_1 … b_m`, `c_B` at `b_0`. -/
def blockersB (m : ℕ) : List Cell := famB [sbNext] m ++ [cbCell]

/-- **The cells the walk needs occupied**: the claim and every reader of the two
rulers. -/
def blockers (n m : ℕ) : List Cell := blockersA n m ++ blockersB m

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

/-! ## Separation checks at pitch `32` along `x` and pitch `17` along `y` -/

/-- **Kernel separation check, route A.**  No cell of `L1` at the anchor `a_a`
meets a cell of `L2` at the anchor `a_b` whenever `bad (b - a)` holds. -/
def sepA (bad : ℤ → Bool) (L1 L2 : List Cell) : Bool :=
  L1.all fun p => L2.all fun q =>
    !(decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32))

/-- **Kernel separation check, route B** (pitch `17` along `y`). -/
def sepB (bad : ℤ → Bool) (L1 L2 : List Cell) : Bool :=
  L1.all fun p => L2.all fun q =>
    !(decide (p.1 = q.1) && decide (p.2.2 = q.2.2) &&
      decide ((p.2.1 - q.2.1) % 17 = 0) && bad ((p.2.1 - q.2.1) / 17))

theorem sepA_sound (m : ℕ) {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepA bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (aAnchor m a) p ≠ addCell (aAnchor m b) q := by
  intro heq
  simp only [addCell, aAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hy' : p.2.1 = q.2.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.1 - q.1 = 32 * (b - a) := by omega
  have hmod : (p.1 - q.1) % 32 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.1 - q.1) / 32 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hy', hz', hmod, hdiv, hbad] at hh

theorem sepB_sound {bad : ℤ → Bool} {L1 L2 : List Cell} (h : sepB bad L1 L2 = true)
    {p q : Cell} (hp : p ∈ L1) (hq : q ∈ L2) {a b : ℤ} (hbad : bad (b - a) = true) :
    addCell (bAnchor a) p ≠ addCell (bAnchor b) q := by
  intro heq
  simp only [addCell, bAnchor, Prod.mk.injEq] at heq
  obtain ⟨hx, hy, hz⟩ := heq
  have hx' : p.1 = q.1 := by omega
  have hz' : p.2.2 = q.2.2 := by omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  have hd : p.2.1 - q.2.1 = 17 * (b - a) := by omega
  have hmod : (p.2.1 - q.2.1) % 17 = 0 := by rw [hd]; exact Int.mul_emod_right _ _
  have hdiv : (p.2.1 - q.2.1) / 17 = b - a := by
    rw [hd]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  simp [hx', hz', hmod, hdiv, hbad] at hh

/-- A cell of route A: a template cell at an anchor `a_i` with `O i`. -/
def InA (m : ℕ) (T : List Cell) (O : ℤ → Prop) (c : Cell) : Prop :=
  ∃ a, O a ∧ ∃ x ∈ T, c = addCell (aAnchor m a) x

/-- A cell of route B: a template cell at an anchor `b_g` with `O g`. -/
def InB (T : List Cell) (O : ℤ → Prop) (c : Cell) : Prop :=
  ∃ a, O a ∧ ∃ x ∈ T, c = addCell (bAnchor a) x

theorem neA {m : ℕ} {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepA bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InA m T1 O1 c) (hd : InA m T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepA_sound m h hx hy (hO a b ha hb)

theorem neB {T1 T2 : List Cell} {O1 O2 : ℤ → Prop} {bad : ℤ → Bool}
    (h : sepB bad T1 T2 = true) (hO : ∀ a b, O1 a → O2 b → bad (b - a) = true)
    {c d : Cell} (hc : InB T1 O1 c) (hd : InB T2 O2 d) : c ≠ d := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  obtain ⟨b, hb, y, hy, rfl⟩ := hd
  exact sepB_sound h hx hy (hO a b ha hb)

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem nodup_famA (m : ℕ) {T : List Cell} (hT : T.Nodup)
    (hsep : sepA (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famA m T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famA, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famA m hT hsep k, ?_⟩
      intro c hc d hd
      exact neA hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inA_single hc) (inA_fam hd)

theorem nodup_famB {T : List Cell} (hT : T.Nodup)
    (hsep : sepB (fun d => decide (d ≠ 0)) T T = true) : ∀ k, (famB T k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
      rw [famB, List.nodup_append]
      refine ⟨hT.map (addCell_injective _), nodup_famB hT hsep k, ?_⟩
      intro c hc d hd
      exact neB hsep (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_single hc) (inB_fam hd)

/-! ### The kernel checks -/

/-- Template cells, for the separation checks. -/
def hCells : List Cell := (startT ++ ainFork).map Entry.cell
def aPCells : List Cell := aPeriod.map Entry.cell
def astopCells : List Cell := astopT.map Entry.cell
def binCells : List Cell := binFork.map Entry.cell
def bPCells : List Cell := bPeriod.map Entry.cell
def bstopCells : List Cell := bstopT.map Entry.cell

/-- The claim cell in the frame of `a_n`. -/
def claimCell : Cell := claimEntry.cell

/-- The template cells by rule. -/
def hCellsR : List Cell := polyline startCorners ++ polyline ainCorners
def aPCellsR : List Cell := polyline acontCorners ++ polyline ainCorners
def astopCellsR : List Cell := polyline astopCorners
def binCellsR : List Cell := polyline binCorners
def bPCellsR : List Cell := polyline bcontCorners ++ polyline binCorners
def bstopCellsR : List Cell := polyline bstopCorners
/-- The C' entry cell. -/
def cprimeCellR : Cell := (-3, -4, 12)
/-- The claim cell, by rule. -/
def claimCellR : Cell := (49, 39, 0)

theorem hCells_eq : hCells = hCellsR := by
  rw [hCells, hCellsR, List.map_append, startT_cells, ainFork_cells]
theorem aPCells_eq : aPCells = aPCellsR := by
  rw [aPCells, aPCellsR, aPeriod, List.map_append, acontT_cells, ainFork_cells]
theorem astopCells_eq : astopCells = astopCellsR := astopT_cells
theorem binCells_eq : binCells = binCellsR := binFork_cells
theorem bPCells_eq : bPCells = bPCellsR := by
  rw [bPCells, bPCellsR, bPeriod, List.map_append, bcontT_cells, binFork_cells]
theorem bstopCells_eq : bstopCells = bstopCellsR := bstopT_cells
theorem claimCell_eqR : claimCell = claimCellR := claimEntry_cell
theorem cprimeIn_cellR : cprimeIn.cell = cprimeCellR := cprimeIn_cell

theorem chk_nodup :
    hCells.Nodup ∧ aPCells.Nodup ∧ astopCells.Nodup ∧ binCells.Nodup ∧ bPCells.Nodup ∧
      bstopCells.Nodup := by
  have h : hCellsR.Nodup ∧ aPCellsR.Nodup ∧ astopCellsR.Nodup ∧ binCellsR.Nodup ∧
      bPCellsR.Nodup ∧ bstopCellsR.Nodup := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The route-A pair checks (`true`: every offset; otherwise the offsets that
occur). -/
theorem chk_sepA :
    sepA (fun _ => true) [claimCell] [saNext] = true ∧
    sepA (fun _ => true) [claimCell] [caCell] = true ∧
    sepA (fun _ => true) [claimCell] hCells = true ∧
    sepA (fun _ => true) [claimCell] aPCells = true ∧
    sepA (fun _ => true) [claimCell] astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) [saNext] [saNext] = true ∧
    sepA (fun _ => true) [saNext] [caCell] = true ∧
    sepA (fun _ => true) [saNext] hCells = true ∧
    sepA (fun _ => true) [saNext] aPCells = true ∧
    sepA (fun d => decide (d ≤ 0)) [saNext] astopCells = true ∧
    sepA (fun _ => true) [caCell] hCells = true ∧
    sepA (fun d => decide (0 ≤ d)) [caCell] aPCells = true ∧
    sepA (fun _ => true) [caCell] astopCells = true ∧
    sepA (fun d => decide (d < 0)) hCells aPCells = true ∧
    sepA (fun _ => true) hCells astopCells = true ∧
    sepA (fun d => decide (d ≠ 0)) aPCells aPCells = true ∧
    sepA (fun _ => true) aPCells astopCells = true := by
  have h : sepA (fun _ => true) [claimCellR] [saNext] = true ∧
      sepA (fun _ => true) [claimCellR] [caCell] = true ∧
      sepA (fun _ => true) [claimCellR] hCellsR = true ∧
      sepA (fun _ => true) [claimCellR] aPCellsR = true ∧
      sepA (fun _ => true) [claimCellR] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) [saNext] [saNext] = true ∧
      sepA (fun _ => true) [saNext] [caCell] = true ∧
      sepA (fun _ => true) [saNext] hCellsR = true ∧
      sepA (fun _ => true) [saNext] aPCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≤ 0)) [saNext] astopCellsR = true ∧
      sepA (fun _ => true) [caCell] hCellsR = true ∧
      sepA (fun d => Decidable.decide (0 ≤ d)) [caCell] aPCellsR = true ∧
      sepA (fun _ => true) [caCell] astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d < 0)) hCellsR aPCellsR = true ∧
      sepA (fun _ => true) hCellsR astopCellsR = true ∧
      sepA (fun d => Decidable.decide (d ≠ 0)) aPCellsR aPCellsR = true ∧
      sepA (fun _ => true) aPCellsR astopCellsR = true := by
    decide +kernel
  rw [hCells_eq, aPCells_eq, astopCells_eq, claimCell_eqR]
  exact h

/-- The route-B pair checks. -/
theorem chk_sepB :
    sepB (fun d => decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
    sepB (fun _ => true) [sbNext] [cbCell] = true ∧
    sepB (fun _ => true) [sbNext] binCells = true ∧
    sepB (fun _ => true) [sbNext] bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) [sbNext] bstopCells = true ∧
    sepB (fun _ => true) [sbNext] [cprimeIn.cell] = true ∧
    sepB (fun _ => true) [cbCell] binCells = true ∧
    sepB (fun d => decide (0 ≤ d)) [cbCell] bPCells = true ∧
    sepB (fun _ => true) [cbCell] bstopCells = true ∧
    sepB (fun _ => true) [cbCell] [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d < 0)) binCells bPCells = true ∧
    sepB (fun _ => true) binCells bstopCells = true ∧
    sepB (fun _ => true) binCells [cprimeIn.cell] = true ∧
    sepB (fun d => decide (d ≠ 0)) bPCells bPCells = true ∧
    sepB (fun d => decide (d ≤ 0)) bPCells bstopCells = true ∧
    sepB (fun _ => true) bPCells [cprimeIn.cell] = true ∧
    sepB (fun _ => true) bstopCells [cprimeIn.cell] = true := by
  have h : sepB (fun d => Decidable.decide (d ≠ 0)) [sbNext] [sbNext] = true ∧
      sepB (fun _ => true) [sbNext] [cbCell] = true ∧
      sepB (fun _ => true) [sbNext] binCellsR = true ∧
      sepB (fun _ => true) [sbNext] bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) [sbNext] bstopCellsR = true ∧
      sepB (fun _ => true) [sbNext] [cprimeCellR] = true ∧
      sepB (fun _ => true) [cbCell] binCellsR = true ∧
      sepB (fun d => Decidable.decide (0 ≤ d)) [cbCell] bPCellsR = true ∧
      sepB (fun _ => true) [cbCell] bstopCellsR = true ∧
      sepB (fun _ => true) [cbCell] [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d < 0)) binCellsR bPCellsR = true ∧
      sepB (fun _ => true) binCellsR bstopCellsR = true ∧
      sepB (fun _ => true) binCellsR [cprimeCellR] = true ∧
      sepB (fun d => Decidable.decide (d ≠ 0)) bPCellsR bPCellsR = true ∧
      sepB (fun d => Decidable.decide (d ≤ 0)) bPCellsR bstopCellsR = true ∧
      sepB (fun _ => true) bPCellsR [cprimeCellR] = true ∧
      sepB (fun _ => true) bstopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-- The band checks: every route-A template cell except ASTOP has `y ≥ 8`;
route-B templates stay at `y ≤ 5` (periods: `y ≤ 21`, one pitch lower). -/
theorem chk_band :
    ([claimCell, saNext, caCell] ++ hCells ++ aPCells).all
      (fun c => decide (8 ≤ c.2.1)) = true ∧
    ([sbNext] ++ bPCells).all (fun c => decide (c.2.1 ≤ 21)) = true ∧
    ([cbCell, cprimeIn.cell] ++ binCells ++ bstopCells).all (fun c => decide (c.2.1 ≤ 5)) =
        true := by
  have h : ([claimCellR, saNext, caCell] ++ hCellsR ++ aPCellsR).all
        (fun c => Decidable.decide (8 ≤ c.2.1)) = true ∧
      ([sbNext] ++ bPCellsR).all (fun c => Decidable.decide (c.2.1 ≤ 21)) = true ∧
      ([cbCell, cprimeCellR] ++ binCellsR ++ bstopCellsR).all
        (fun c => Decidable.decide (c.2.1 ≤ 5)) = true := by
    decide +kernel
  rw [cprimeIn_cellR, hCells_eq, aPCells_eq, binCells_eq, bPCells_eq, bstopCells_eq,
    claimCell_eqR]
  exact h

/-- ASTOP (at `a_0 = b_m`) against every route-B template: only the B periods at
the lower anchors `b_g`, `g < m`, can share a column with it, and they do not. -/
theorem chk_sepAstop :
    sepB (fun _ => true) astopCells [sbNext] = true ∧
    sepB (fun _ => true) astopCells [cbCell] = true ∧
    sepB (fun _ => true) astopCells binCells = true ∧
    sepB (fun d => decide (d < 0)) astopCells bPCells = true ∧
    sepB (fun _ => true) astopCells bstopCells = true ∧
    sepB (fun _ => true) astopCells [cprimeIn.cell] = true := by
  have h : sepB (fun _ => true) astopCellsR [sbNext] = true ∧
      sepB (fun _ => true) astopCellsR [cbCell] = true ∧
      sepB (fun _ => true) astopCellsR binCellsR = true ∧
      sepB (fun d => Decidable.decide (d < 0)) astopCellsR bPCellsR = true ∧
      sepB (fun _ => true) astopCellsR bstopCellsR = true ∧
      sepB (fun _ => true) astopCellsR [cprimeCellR] = true := by
    decide +kernel
  rw [cprimeIn_cellR, astopCells_eq, binCells_eq, bPCells_eq, bstopCells_eq]
  exact h

/-! ### The cells of the walk and the blockers are distinct -/

/-- Route-A cells of the walk: RET_START and the first fork, the A periods, ASTOP. -/
def cellsWA (n m : ℕ) : List Cell :=
  hCells.map (addCell (aAnchor m n)) ++ famA m aPCells n ++ astopCells.map (addCell (aAnchor m 0))

/-- Route-B cells of the walk and the C' entry. -/
def cellsWB (m : ℕ) : List Cell :=
  binCells.map (addCell (bAnchor m)) ++ famB bPCells m ++ bstopCells ++ [cprimeIn.cell]

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem mem_blockersA {n m : ℕ} {c : Cell} (h : c ∈ blockersA n m) :
    InA m [claimCell] (· = n) c ∨ InA m [saNext] (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m [caCell] (· = 0) c := by
  simp only [blockersA, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact Or.inl ⟨(n : ℤ), rfl, claimCell, List.mem_singleton_self _, h⟩
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩)

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

theorem mem_blockersB {m : ℕ} {c : Cell} (h : c ∈ blockersB m) :
    InB [sbNext] (fun a => 0 ≤ a ∧ a < m) c ∨ InB [cbCell] (· = 0) c := by
  simp only [blockersB, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (inB_fam h)
  · exact Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))

theorem bandA {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell}
    (hT : ∀ x ∈ T, 8 ≤ x.2.1) (hc : InA m T O c) : 17 * (m : ℤ) + 8 ≤ c.2.1 := by
  obtain ⟨a, -, x, hx, rfl⟩ := hc
  have := hT x hx
  simp only [addCell, aAnchor]
  omega

theorem bandB {m : ℕ} {T : List Cell} {O : ℤ → Prop} {c : Cell} (Y : ℤ)
    (hT : ∀ x ∈ T, x.2.1 ≤ Y) (hO : ∀ a, O a → 17 * a + Y ≤ 17 * (m : ℤ) + 5)
    (hc : InB T O c) : c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hc
  have h1 := hT x hx
  have h2 := hO a ha
  simp only [addCell, bAnchor]
  omega

theorem band_all {L : List Cell} {P : Cell → Prop} [DecidablePred P]
    (h : L.all (fun c => decide (P c)) = true) : ∀ x ∈ L, P x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- Every route-A cell (walk or blocker) other than an ASTOP cell lies at
`y ≥ 17 m + 8`. -/
theorem band_groupA {n m : ℕ} {c : Cell}
    (h : c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) :
    17 * (m : ℤ) + 8 ≤ c.2.1 := by
  have hb := band_all chk_band.1
  rcases h with h | h | h
  · rcases mem_blockersA h with h | h | h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
    · exact bandA (fun x hx => hb x (by simp at hx; simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h
  · exact bandA (fun x hx => hb x (by simp [hx])) h

/-- Every route-B cell (walk, C' entry or blocker) lies at `y ≤ 17 m + 5`. -/
theorem band_groupB {m : ℕ} {c : Cell} (h : c ∈ blockersB m ∨ c ∈ cellsWB m) :
    c.2.1 ≤ 17 * (m : ℤ) + 5 := by
  have h21 := band_all chk_band.2.1
  have h5 := band_all chk_band.2.2
  rcases h with h | h
  · rcases mem_blockersB h with h | h
    · exact bandB 21 (fun x hx => h21 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx]))
        (fun a ha => by omega) h
  · rcases mem_cellsWB h with h | h | h | h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 21 (fun x hx => h21 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp [hx])) (fun a ha => by omega) h
    · exact bandB 5 (fun x hx => h5 x (by simp at hx; simp [hx])) (fun a ha => by omega) h

/-- ASTOP, at the anchor `a_0 = b_m`, avoids every route-B cell (`chk_sepAstop`). -/
theorem astop_ne {m : ℕ} {c d : Cell} (hc : InA m astopCells (· = 0) c)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chk_sepAstop
  have hc' : InB astopCells (· = (m : ℤ)) c := by
    obtain ⟨a, rfl, x, hx, rfl⟩ := hc
    exact ⟨m, rfl, x, hx, by rw [bAnchor_eq_aAnchor]⟩
  rcases hd with hd | hd
  · rcases mem_blockersB hd with hd | hd
    · exact neB h1 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h2 (fun _ _ _ _ => rfl) hc' hd
  · rcases mem_cellsWB hd with hd | hd | hd | hd
    · exact neB h3 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h4 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc' hd
    · exact neB h5 (fun _ _ _ _ => rfl) hc' hd
    · exact neB h6 (fun _ _ _ _ => rfl) hc' hd

theorem cross_ne {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m ∨ c ∈ cellsWA n m)
    (hd : d ∈ blockersB m ∨ d ∈ cellsWB m) : c ≠ d := by
  have hc' : (c ∈ blockersA n m ∨ InA m hCells (· = n) c ∨
      InA m aPCells (fun a => 0 ≤ a ∧ a < n) c) ∨ InA m astopCells (· = 0) c := by
    rcases hc with hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases mem_cellsWA hc with h | h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
  rcases hc' with hc' | hc'
  · intro heq
    have h1 := band_groupA hc'
    have h2 := band_groupB hd
    rw [heq] at h1
    omega
  · exact astop_ne hc' hd

theorem sepAA {n m : ℕ} {c d : Cell} (hc : c ∈ blockersA n m) (hd : d ∈ cellsWA n m) : c ≠ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepA
  rcases mem_blockersA hc with hc | hc | hc <;> rcases mem_cellsWA hd with hd | hd | hd
  · exact neA h3 (fun _ _ _ _ => rfl) hc hd
  · exact neA h4 (fun _ _ _ _ => rfl) hc hd
  · exact neA h5 (fun _ _ _ _ => rfl) hc hd
  · exact neA h8 (fun _ _ _ _ => rfl) hc hd
  · exact neA h9 (fun _ _ _ _ => rfl) hc hd
  · exact neA h10 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h11 (fun _ _ _ _ => rfl) hc hd
  · exact neA h12 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neA h13 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersA (n m : ℕ) : (blockersA n m).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := chk_sepA
  rw [blockersA, List.nodup_cons, List.nodup_append]
  refine ⟨?_, ⟨nodup_famA m (List.nodup_singleton _) h6 n, List.nodup_singleton _, ?_⟩⟩
  · intro hmem
    rw [List.mem_append] at hmem
    have hc : InA m [claimCell] (· = n) (addCell (aAnchor m n) claimEntry.cell) :=
      ⟨n, rfl, claimCell, List.mem_singleton_self _, rfl⟩
    rcases hmem with h | h
    · exact neA h1 (fun _ _ _ _ => rfl) hc (inA_fam h) rfl
    · rw [List.mem_singleton] at h
      exact neA h2 (fun _ _ _ _ => rfl) hc ⟨0, rfl, caCell, List.mem_singleton_self _, h⟩ rfl
  · intro c hc d hd
    rw [List.mem_singleton] at hd
    exact neA h7 (fun _ _ _ _ => rfl) (inA_fam hc) ⟨0, rfl, caCell, List.mem_singleton_self _, hd⟩

theorem nodup_cellsWA (n m : ℕ) : (cellsWA n m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, h16, h17⟩ := chk_sepA
  obtain ⟨nH, nP, nS, -⟩ := chk_nodup
  rw [cellsWA, List.nodup_append, List.nodup_append]
  refine ⟨⟨nH.map (addCell_injective _), nodup_famA m nP h16 n, ?_⟩,
    nS.map (addCell_injective _), ?_⟩
  · intro c hc d hd
    exact neA h14 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inA_single hc) (inA_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neA h15 (fun _ _ _ _ => rfl) (inA_single hc) (inA_single hd)
    · exact neA h17 (fun _ _ _ _ => rfl) (inA_fam hc) (inA_single hd)

theorem sepBB {m : ℕ} {c d : Cell} (hc : c ∈ blockersB m) (hd : d ∈ cellsWB m) : c ≠ d := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chk_sepB
  rcases mem_blockersB hc with hc | hc <;> rcases mem_cellsWB hd with hd | hd | hd | hd
  · exact neB h3 (fun _ _ _ _ => rfl) hc hd
  · exact neB h4 (fun _ _ _ _ => rfl) hc hd
  · exact neB h5 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h6 (fun _ _ _ _ => rfl) hc hd
  · exact neB h7 (fun _ _ _ _ => rfl) hc hd
  · exact neB h8 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega) hc hd
  · exact neB h9 (fun _ _ _ _ => rfl) hc hd
  · exact neB h10 (fun _ _ _ _ => rfl) hc hd

theorem nodup_blockersB (m : ℕ) : (blockersB m).Nodup := by
  obtain ⟨h1, h2, -⟩ := chk_sepB
  rw [blockersB, List.nodup_append]
  refine ⟨nodup_famB (List.nodup_singleton _) h1 m, List.nodup_singleton _, ?_⟩
  intro c hc d hd
  rw [List.mem_singleton] at hd
  exact neB h2 (fun _ _ _ _ => rfl) (inB_fam hc)
    (inB_zero (by rw [hd]; exact List.mem_singleton_self _))

theorem nodup_cellsWB (m : ℕ) : (cellsWB m).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, h14, h15, h16, h17⟩ := chk_sepB
  obtain ⟨-, -, -, nB, nP, nS⟩ := chk_nodup
  rw [cellsWB, List.nodup_append, List.nodup_append, List.nodup_append]
  have hX : ∀ {c}, c ∈ [cprimeIn.cell] → InB [cprimeIn.cell] (· = 0) c := fun h => inB_zero h
  refine ⟨⟨⟨nB.map (addCell_injective _), nodup_famB nP h14 m, ?_⟩, nS, ?_⟩,
    List.nodup_singleton _, ?_⟩
  · intro c hc d hd
    exact neB h11 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
      (inB_single hc) (inB_fam hd)
  · intro c hc d hd
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · exact neB h12 (fun _ _ _ _ => rfl) (inB_single hc) (inB_zero hd)
    · exact neB h15 (fun a b ha hb => by simp only [decide_eq_true_eq]; omega)
        (inB_fam hc) (inB_zero hd)
  · intro c hc d hd
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact neB h13 (fun _ _ _ _ => rfl) (inB_single hc) (hX hd)
    · exact neB h16 (fun _ _ _ _ => rfl) (inB_fam hc) (hX hd)
    · exact neB h17 (fun _ _ _ _ => rfl) (inB_zero hc) (hX hd)

/-- **The blockers and the cells of the walk (with the C' entry) are pairwise
distinct.** -/
theorem nodup_all (n m : ℕ) :
    (blockers n m ++ (walk n m ++ [cprimeIn]).map Entry.cell).Nodup := by
  rw [walk_cells, blockers, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_blockersA n m, nodup_blockersB m, ?_⟩,
    ⟨nodup_cellsWA n m, nodup_cellsWB m, ?_⟩, ?_⟩
  · intro c hc d hd
    exact cross_ne (Or.inl hc) (Or.inl hd)
  · intro c hc d hd
    exact cross_ne (Or.inr hc) (Or.inr hd)
  · intro c hc d hd
    rw [List.mem_append] at hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact sepAA hc hd
    · exact cross_ne (Or.inl hc) (Or.inr hd)
    · exact (cross_ne (Or.inr hd) (Or.inl hc)).symm
    · exact sepBB hc hd

/-! ## Route certificates: local pieces, gluing and weakening -/

/-- The moves of a template list. -/
def mv (L : List Entry) : List (Position 3 × PhysicalTile) := L.map decodeEntry

/-- The cells of a list of moves. -/
def cellsOf (r : List (Position 3 × PhysicalTile)) : Finset (Position 3) :=
  (r.map Prod.fst).toFinset


/-- **Weakening of a route certificate.**  A certificate from the occupied set
`occ` stays valid from a larger set `occ'` as long as no later route cell is in
`occ'` without being in `occ`. -/
theorem routeOK_mono (S : System 3 Label) :
    ∀ (r : List (Position 3 × PhysicalTile)) (occ occ' : Finset (Position 3)),
      RouteOK S portIndex occ r → occ ⊆ occ' → (∀ x ∈ r.tail, x.1 ∈ occ' → x.1 ∈ occ) →
      RouteOK S portIndex occ' r
  | [], _, _, _, _, _ => trivial
  | [_], _, _, _, _, _ => trivial
  | cur :: nxt :: rest, occ, occ', h, hsub, hfresh => by
      obtain ⟨⟨out, h1, h2, h3, h4⟩, hr⟩ := h
      refine ⟨⟨out, h1, fun hm => h2 (hfresh nxt (by simp) hm), h3,
        fun d hd => (h4 d hd).imp_left (fun h => hsub h)⟩,
        routeOK_mono S (nxt :: rest) (insert cur.1 occ) (insert cur.1 occ') hr
          (Finset.insert_subset_insert _ hsub) ?_⟩
      intro x hx hmem
      rw [Finset.mem_insert] at hmem ⊢
      rcases hmem with h | h
      · exact Or.inl h
      · exact Or.inr (hfresh x (List.mem_cons_of_mem _ hx) h)

/-- **Gluing two route certificates** at the handoff move `h`: the first piece
is checked up to `h`, the rest from `h` with the first piece's cells occupied. -/
theorem routeOK_append (S : System 3 Label) :
    ∀ (p : List (Position 3 × PhysicalTile)) (h : Position 3 × PhysicalTile)
      (rest : List (Position 3 × PhysicalTile)) (occ : Finset (Position 3)),
      RouteOK S portIndex occ (p ++ [h]) → RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest) →
      RouteOK S portIndex occ (p ++ h :: rest)
  | [], h, rest, occ, _, h2 => by
      have e : occ ∪ cellsOf [] = occ := by simp [cellsOf]
      rw [e] at h2
      exact h2
  | [a], h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ [a, h] := h1
      obtain ⟨hs, -⟩ := h1'
      show RouteOK S portIndex occ (a :: h :: rest)
      refine ⟨hs, ?_⟩
      have e : occ ∪ cellsOf [a] = insert a.1 occ := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        tauto
      rw [e] at h2
      exact h2
  | a :: b :: p, h, rest, occ, h1, h2 => by
      have h1' : RouteOK S portIndex occ (a :: b :: (p ++ [h])) := h1
      obtain ⟨hs, hr⟩ := h1'
      show RouteOK S portIndex occ (a :: b :: (p ++ h :: rest))
      refine ⟨hs, ?_⟩
      have e : insert a.1 occ ∪ cellsOf (b :: p) = occ ∪ cellsOf (a :: b :: p) := by
        ext x
        simp only [cellsOf, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
          List.mem_cons]
        tauto
      have := routeOK_append S (b :: p) h rest (insert a.1 occ) hr (by rw [e]; exact h2)
      exact this

/-- The remaining route is vacant of the occupied set and has distinct cells. -/
def Fresh (occ : Finset (Position 3)) (r : List (Position 3 × PhysicalTile)) : Prop :=
  (r.map Prod.fst).Nodup ∧ ∀ x ∈ r, x.1 ∉ occ

theorem Fresh.next {occ : Finset (Position 3)} {p : List (Position 3 × PhysicalTile)}
    {h : Position 3 × PhysicalTile} {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) : Fresh (occ ∪ cellsOf p) (h :: rest) := by
  obtain ⟨hnd, hocc⟩ := hF
  rw [List.map_append, List.nodup_append] at hnd
  refine ⟨hnd.2.1, fun x hx hm => ?_⟩
  rw [Finset.mem_union] at hm
  rcases hm with hm | hm
  · exact hocc x (List.mem_append_right _ hx) hm
  · rw [cellsOf, List.mem_toFinset] at hm
    exact hnd.2.2 _ hm _ (List.mem_map_of_mem hx) rfl

theorem mono_of_fresh (S : System 3 Label) {loc occ : Finset (Position 3)}
    {r : List (Position 3 × PhysicalTile)} (h : RouteOK S portIndex loc r) (hsub : loc ⊆ occ)
    (hF : Fresh occ r) : RouteOK S portIndex occ r :=
  routeOK_mono S r loc occ h hsub (fun x hx hm => absurd hm (hF.2 x (List.mem_of_mem_tail hx)))

/-- One step of the descent: a locally checked piece `p` handing off to `h`,
followed by a certified rest. -/
theorem route_step (S : System 3 Label) {occ loc : Finset (Position 3)}
    {p : List (Position 3 × PhysicalTile)} {h : Position 3 × PhysicalTile}
    {rest : List (Position 3 × PhysicalTile)}
    (hF : Fresh occ (p ++ h :: rest)) (hloc : RouteOK S portIndex loc (p ++ [h]))
    (hsub : loc ⊆ occ) (hnext : RouteOK S portIndex (occ ∪ cellsOf p) (h :: rest)) :
    RouteOK S portIndex occ (p ++ h :: rest) := by
  refine routeOK_append S p h rest occ (routeOK_mono S _ loc occ hloc hsub ?_) hnext
  intro x hx hm
  have hx' : x ∈ p ++ h :: rest := by
    have := List.mem_of_mem_tail hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at this ⊢
    tauto
  exact absurd hm (hF.2 x hx')

theorem mv_append (a b : List Entry) : mv (a ++ b) = mv a ++ mv b := List.map_append

theorem mv_atL_snoc (v : Cell) (L : List Entry) (e : Entry) :
    mv (atL v (L ++ [e])) = mv (atL v L) ++ [decodeEntry (atE v e)] := by
  simp [mv, atL]

/-- **A kernel-checked template, translated to an anchor**, is a route
certificate from its translated blockers. -/
theorem local_at (S : System 3 Label) (hphysics : S.glue = physics) (v : Cell)
    (blk : List Cell) (L : List Entry) (h : rawRouteCheck blk L = true) :
    RouteOK S portIndex ((blk.map fun c => cellPos (addCell v c)).toFinset) (mv (atL v L)) := by
  have h1 := RouteOK.translate _ _ (rawRouteCheck_sound S hphysics L blk h) (cellPos v)
  have e1 : ((blk.map cellPos).toFinset).image (Position.translate (cellPos v)) =
      (blk.map fun c => cellPos (addCell v c)).toFinset := by
    ext p
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, cellPos_addCell v c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (cellPos_addCell v c).symm⟩
  have e2 : (L.map decodeEntry).map (translateMove (cellPos v)) = mv (atL v L) := by
    simp [mv, atL, List.map_map, Function.comp_def, decode_atE]
  rw [e1, e2] at h1
  exact h1

theorem mem_cellsOf_atL {v : Cell} {L : List Entry} {c : Cell} (hc : c ∈ L.map Entry.cell) :
    cellPos (addCell v c) ∈ cellsOf (mv (atL v L)) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  rw [cellsOf, List.mem_toFinset]
  show _ ∈ ((L.map (atE v)).map decodeEntry).map Prod.fst
  exact List.mem_map.mpr ⟨decodeEntry (atE v e),
    List.mem_map.mpr ⟨atE v e, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩, rfl⟩

/-! ### The local route checks

Each piece is checked on its zero-origin template, from its producer and the
one reader its fork needs; `final` selects the `stop` exit. -/

/-- The exit of an A piece: the next ACONT (`final = false`) or ASTOP. -/
def aExit (final : Bool) : Entry := if final then aStopExit else aContExit
/-- The exit of a B piece: the next BCONT (`final = false`) or BSTOP. -/
def bExit (final : Bool) : Entry := if final then bStopExit else bContExit
/-- The reader an A fork needs occupied: `s_A` to continue, `c_A` to stop. -/
def aReader (final : Bool) : Cell := if final then caCell else saCell
/-- The reader a B fork needs occupied: `s_B` to continue, `c_B` to stop. -/
def bReader (final : Bool) : Cell := if final then cbCell else sbCell
theorem aExit_false : aExit false = aContExit := if_neg Bool.false_ne_true
theorem aExit_true : aExit true = aStopExit := if_pos (Eq.refl true)
theorem bExit_false : bExit false = bContExit := if_neg Bool.false_ne_true
theorem bExit_true : bExit true = bStopExit := if_pos (Eq.refl true)
/-- Translation keeps the stock row. -/
theorem atE_row (v : Cell) (e : Entry) : (atE v e).row = e.row := by
  simp only [atE, Entry.row]
/-- The fork of `a_(i+1)` in the frame of `a_i`: producer of an ACONT chain. -/
def forkAPrev : Cell := (31, 8, 5)
/-- The fork of `b_(g+1)` in the frame of `b_g`: producer of a BCONT chain. -/
def forkBPrev : Cell := (0, 21, -1)

theorem chk_start (final : Bool) :
    rawRouteCheck [claimCell, aReader final] (startT ++ ainFork ++ [aExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_aPeriod (final : Bool) :
    rawRouteCheck [forkAPrev, aReader final] (aPeriod ++ [aExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_mid (final : Bool) :
    rawRouteCheck [forkA, bReader final] (astopT ++ binFork ++ [bExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_bPeriod (final : Bool) :
    rawRouteCheck [forkBPrev, bReader final] (bPeriod ++ [bExit final]) = true := by
  cases final <;> decide +kernel

theorem chk_end : rawRouteCheck [forkB] (bstopT ++ [cprimeIn]) = true := by
  decide +kernel

theorem eq_cons_of_head {L : List Entry} {a : Entry} (h : L.head? = some a) :
    L = a :: L.tail := by
  cases L with
  | nil => simp at h
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    rw [h, List.tail_cons]

theorem chk_heads :
    acontT = atE (32, 0, 0) aContExit :: acontT.tail ∧
    astopT = aStopExit :: astopT.tail ∧
    bcontT = atE (0, 17, 0) bContExit :: bcontT.tail ∧
    bstopT = bStopExit :: bstopT.tail ∧
    forkA ∈ ainFork.map Entry.cell ∧ forkB ∈ binFork.map Entry.cell := by
  have hf : forkA ∈ polyline ainCorners ∧ forkB ∈ polyline binCorners := by
    decide +kernel
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := templates_rule
  rw [ainFork_cells, binFork_cells]
  exact ⟨eq_cons_of_head h1, eq_cons_of_head h2, eq_cons_of_head h3, eq_cons_of_head h4,
    hf.1, hf.2⟩

/-! ### Anchor arithmetic -/

theorem atE_atE (u v : Cell) (e : Entry) : atE u (atE v e) = atE (addCell u v) e := by
  simp only [atE, addCell, add_assoc]

theorem atE_bAnchor_zero (e : Entry) : atE (bAnchor ((0 : ℕ) : ℤ)) e = e := by
  simp [atE, bAnchor]

theorem aAnchor_step (m i : ℕ) : addCell (aAnchor m i) (32, 0, 0) =
    aAnchor m ((i + 1 : ℕ) : ℤ) := by
  ext <;> simp [addCell, aAnchor, Nat.cast_add, Nat.cast_one]; ring

theorem bAnchor_step (g : ℕ) : addCell (bAnchor g) (0, 17, 0) = bAnchor ((g + 1 : ℕ) : ℤ) := by
  ext <;> simp [addCell, bAnchor, Nat.cast_add, Nat.cast_one]; ring

theorem sa_succ (m j : ℕ) :
    addCell (aAnchor m ((j + 1 : ℕ) : ℤ)) saCell = addCell (aAnchor m j) saNext := by
  ext <;> simp [addCell, aAnchor, saCell, saNext, Nat.cast_add, Nat.cast_one]; ring

theorem sb_succ (j : ℕ) :
    addCell (bAnchor ((j + 1 : ℕ) : ℤ)) sbCell = addCell (bAnchor j) sbNext := by
  ext <;> simp [addCell, bAnchor, sbCell, sbNext, Nat.cast_add, Nat.cast_one]; ring

theorem forkA_succ (m i : ℕ) :
    addCell (aAnchor m i) forkAPrev = addCell (aAnchor m ((i + 1 : ℕ) : ℤ)) forkA := by
  ext <;> simp [addCell, aAnchor, forkA, forkAPrev, Nat.cast_add, Nat.cast_one]; ring

theorem forkB_succ (g : ℕ) :
    addCell (bAnchor g) forkBPrev = addCell (bAnchor ((g + 1 : ℕ) : ℤ)) forkB := by
  ext <;> simp [addCell, bAnchor, forkB, forkBPrev, Nat.cast_add, Nat.cast_one]; ring

/-! ### The remaining routes and their first moves -/

/-- The route from the first B period at `b_(g-1)` to the C' entry. -/
def RB (g : ℕ) : List (Position 3 × PhysicalTile) := mv (bTail g ++ bstopT) ++
    [decodeEntry cprimeIn]

/-- The route from ASTOP to the C' entry. -/
def RM (m : ℕ) : List (Position 3 × PhysicalTile) := mv (atL (bAnchor m) (astopT ++ binFork)) ++
    RB m

/-- The route from the A period at `a_(i-1)` to the C' entry. -/
def RA (m i : ℕ) : List (Position 3 × PhysicalTile) := mv (aTail m i) ++ RM m

theorem RB_zero : RB 0 = mv bstopT ++ [decodeEntry cprimeIn] := by simp [RB, bTail]

theorem RB_succ (g : ℕ) : RB (g + 1) = mv (atL (bAnchor g) bPeriod) ++ RB g := by
  simp [RB, bTail, mv_append, List.append_assoc]

theorem RA_zero (m : ℕ) : RA m 0 = RM m := by simp [RA, aTail, mv]

theorem RA_succ (m i : ℕ) : RA m (i + 1) = mv (atL (aAnchor m i) aPeriod) ++ RA m i := by
  simp [RA, aTail, mv_append, List.append_assoc]

theorem RB_head_zero :
    ∃ rest, RB 0 = decodeEntry (atE (bAnchor ((0 : ℕ) : ℤ)) (bExit true)) :: rest := by
  refine ⟨mv bstopT.tail ++ [decodeEntry cprimeIn], ?_⟩
  rw [RB_zero, atE_bAnchor_zero, bExit, if_pos rfl]
  conv_lhs => rw [chk_heads.2.2.2.1]
  rfl

theorem RB_head_succ (g : ℕ) :
    ∃ rest, RB (g + 1) = decodeEntry (atE (bAnchor ((g + 1 : ℕ) : ℤ)) (bExit false)) :: rest := by
  refine ⟨mv (atL (bAnchor g) bcontT.tail) ++ mv (atL (bAnchor g) binFork) ++ RB g, ?_⟩
  rw [RB_succ, bPeriod, bExit, if_neg Bool.false_ne_true, ← bAnchor_step, ← atE_atE]
  conv_lhs => rw [chk_heads.2.2.1]
  simp [mv, atL, List.append_assoc]

theorem RM_head (m : ℕ) :
    ∃ rest, RM m = decodeEntry (atE (aAnchor m 0) (aExit true)) :: rest := by
  refine ⟨mv (atL (bAnchor m) (astopT.tail ++ binFork)) ++ RB m, ?_⟩
  rw [RM, aExit, if_pos rfl, ← bAnchor_eq_aAnchor]
  conv_lhs => rw [chk_heads.2.1]
  simp [mv, atL]

theorem RA_head_succ (m i : ℕ) :
    ∃ rest, RA m (i + 1) = decodeEntry (atE (aAnchor m ((i + 1 : ℕ) : ℤ)) (aExit false)) ::
        rest := by
  refine ⟨mv (atL (aAnchor m i) acontT.tail) ++ mv (atL (aAnchor m i) ainFork) ++ RA m i, ?_⟩
  rw [RA_succ, aPeriod, aExit, if_neg Bool.false_ne_true, ← aAnchor_step, ← atE_atE]
  conv_lhs => rw [chk_heads.1]
  simp [mv, atL, List.append_assoc]

theorem RA_head (m : ℕ) : ∀ i : ℕ,
    ∃ rest, RA m i = decodeEntry (atE (aAnchor m i) (aExit (decide (i = 0)))) :: rest
  | 0 => by
      obtain ⟨rest, h⟩ := RM_head m
      exact ⟨rest, by rw [RA_zero, h]; rfl⟩
  | i + 1 => by
      obtain ⟨rest, h⟩ := RA_head_succ m i
      exact ⟨rest, by rw [h]; rfl⟩

theorem RB_head : ∀ g : ℕ,
    ∃ rest, RB g = decodeEntry (atE (bAnchor g) (bExit (decide (g = 0)))) :: rest
  | 0 => RB_head_zero
  | g + 1 => by
      obtain ⟨rest, h⟩ := RB_head_succ g
      exact ⟨rest, by rw [h]; rfl⟩

/-! ### The descent -/

theorem subset_pair {v : Cell} {c₁ c₂ : Cell} {occ : Finset (Position 3)}
    (h₁ : cellPos (addCell v c₁) ∈ occ) (h₂ : cellPos (addCell v c₂) ∈ occ) :
    ([c₁, c₂].map fun c => cellPos (addCell v c)).toFinset ⊆ occ := by
  intro p hp
  simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h₁
  · exact h₂

/-- **Route B and the C' entry**: from the fork of `b_g`, the B periods at
`b_(g-1) … b_0` and BSTOP are certified whenever the fork of `b_g` and the
readers of `b_(g-1) … b_0` are occupied. -/
theorem routeB (S : System 3 Label) (hphysics : S.glue = physics) :
    ∀ (g : ℕ) (occ : Finset (Position 3)), Fresh occ (RB g) →
      cellPos (addCell (bAnchor g) forkB) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j < g → cellPos (addCell (bAnchor j) sbCell) ∈ occ) →
      cellPos cbCell ∈ occ → RouteOK S portIndex occ (RB g)
  | 0, occ, hF, hfork, _, _ => by
      rw [RB_zero] at hF ⊢
      have h := rawRouteCheck_sound S hphysics _ _ chk_end
      rw [List.map_append] at h
      refine mono_of_fresh S h ?_ hF
      intro p hp
      simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rw [hp]
      simpa [addCell, bAnchor] using hfork
  | g + 1, occ, hF, hfork, hsb, hcb => by
      obtain ⟨rest, hhead⟩ := RB_head g
      have hloc := local_at S hphysics (bAnchor g) _ _ (chk_bPeriod (decide (g = 0)))
      rw [mv_atL_snoc] at hloc
      rw [RB_succ, hhead] at hF ⊢
      refine route_step S hF hloc (subset_pair ?_ ?_) ?_
      · rw [forkB_succ]; exact hfork
      · rcases Nat.eq_zero_or_pos g with h0 | hpos
        · subst h0
          simpa [bReader, addCell, bAnchor] using hcb
        · have hne : decide (g = 0) = false := by simp; omega
          rw [hne, bReader, if_neg Bool.false_ne_true]
          exact hsb g hpos (by omega)
      · rw [← hhead]
        refine routeB S hphysics g _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_
        · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
            rw [bPeriod, List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.2))
        · intro j h1 h2
          exact Finset.mem_union_left _ (hsb j h1 (by omega))
        · exact Finset.mem_union_left _ hcb

/-- **ASTOP and route B.** -/
theorem routeM (S : System 3 Label) (hphysics : S.glue = physics) (m : ℕ)
    (occ : Finset (Position 3)) (hF : Fresh occ (RM m))
    (hfork : cellPos (addCell (aAnchor m 0) forkA) ∈ occ)
    (hsb : ∀ j : ℕ, 1 ≤ j → j ≤ m → cellPos (addCell (bAnchor j) sbCell) ∈ occ)
    (hcb : cellPos cbCell ∈ occ) : RouteOK S portIndex occ (RM m) := by
  obtain ⟨rest, hhead⟩ := RB_head m
  have hloc := local_at S hphysics (bAnchor m) _ _ (chk_mid (decide (m = 0)))
  rw [mv_atL_snoc] at hloc
  rw [RM, hhead] at hF ⊢
  refine route_step S hF hloc (subset_pair ?_ ?_) ?_
  · rw [bAnchor_eq_aAnchor]; exact hfork
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simpa [bReader, addCell, bAnchor] using hcb
    · have hne : decide (m = 0) = false := by simp; omega
      rw [hne, bReader, if_neg Bool.false_ne_true]
      exact hsb m hpos le_rfl
  · rw [← hhead]
    refine routeB S hphysics m _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_
    · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
        rw [List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.2))
    · intro j h1 h2
      exact Finset.mem_union_left _ (hsb j h1 (by omega))
    · exact Finset.mem_union_left _ hcb

/-- **Route A, ASTOP and route B.** -/
theorem routeA (S : System 3 Label) (hphysics : S.glue = physics) (m : ℕ) :
    ∀ (i : ℕ) (occ : Finset (Position 3)), Fresh occ (RA m i) →
      cellPos (addCell (aAnchor m i) forkA) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j < i → cellPos (addCell (aAnchor m j) saCell) ∈ occ) →
      cellPos (addCell (aAnchor m 0) caCell) ∈ occ →
      (∀ j : ℕ, 1 ≤ j → j ≤ m → cellPos (addCell (bAnchor j) sbCell) ∈ occ) →
      cellPos cbCell ∈ occ → RouteOK S portIndex occ (RA m i)
  | 0, occ, hF, hfork, _, _, hsb, hcb => by
      rw [RA_zero] at hF ⊢
      exact routeM S hphysics m occ hF hfork hsb hcb
  | i + 1, occ, hF, hfork, hsa, hca, hsb, hcb => by
      obtain ⟨rest, hhead⟩ := RA_head m i
      have hloc := local_at S hphysics (aAnchor m i) _ _ (chk_aPeriod (Decidable.decide (i = 0)))
      rw [mv_atL_snoc] at hloc
      rw [RA_succ, hhead] at hF ⊢
      refine route_step S hF hloc (subset_pair ?_ ?_) ?_
      · rw [forkA_succ]; exact hfork
      · rcases Nat.eq_zero_or_pos i with h0 | hpos
        · subst h0
          simpa [aReader] using hca
        · have hne : decide (i = 0) = false := by simp; omega
          rw [hne, aReader, if_neg Bool.false_ne_true]
          exact hsa i hpos (by omega)
      · rw [← hhead]
        refine routeA S hphysics m i _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_ ?_ ?_
        · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
            rw [aPeriod, List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.1))
        · intro j h1 h2
          exact Finset.mem_union_left _ (hsa j h1 (by omega))
        · exact Finset.mem_union_left _ hca
        · intro j h1 h2
          exact Finset.mem_union_left _ (hsb j h1 h2)
        · exact Finset.mem_union_left _ hcb

/-! ### The blockers are in the blocker set -/

/-- The occupied set of the cut: the blocker cells. -/
def blockerSet (n m : ℕ) : Finset (Position 3) := ((blockers n m).map cellPos).toFinset

theorem mem_blockerSet {n m : ℕ} {c : Cell} (h : c ∈ blockers n m) :
    cellPos c ∈ blockerSet n m :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem blk_claim (n m : ℕ) : addCell (aAnchor m n) claimCell ∈ blockers n m :=
  List.mem_append_left _ List.mem_cons_self

theorem blk_ca (n m : ℕ) : addCell (aAnchor m 0) caCell ∈ blockers n m :=
  List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_singleton_self _)))

theorem blk_sa (n m j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    addCell (aAnchor m j) saCell ∈ blockers n m := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [sa_succ]
  refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
  exact (mem_famA m [saNext] _ n).mpr ⟨j', by omega, saNext, List.mem_singleton_self _, rfl⟩

theorem blk_cb (n m : ℕ) : cbCell ∈ blockers n m :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem blk_sb (n m j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ m) :
    addCell (bAnchor j) sbCell ∈ blockers n m := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [sb_succ]
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  exact (mem_famB [sbNext] _ m).mpr ⟨j', by omega, sbNext, List.mem_singleton_self _, rfl⟩

/-! ## The theorem -/

theorem walk_split (n m : ℕ) :
    mv (walk n m) ++ [decodeEntry cprimeIn] = mv (atL (aAnchor m n) (startT ++ ainFork)) ++
        RA m n := by
  simp [walk, RA, RM, RB, mv_append, List.append_assoc]

theorem map_fst_mv (L : List Entry) : (mv L).map Prod.fst = (L.map Entry.cell).map cellPos := by
  simp [mv, decodeEntry, List.map_map, Function.comp_def]

/-- The walk with its C' entry is fresh for the blocker set. -/
theorem walk_fresh (n m : ℕ) :
    Fresh (blockerSet n m) (mv (walk n m) ++ [decodeEntry cprimeIn]) := by
  have hall := nodup_all n m
  rw [List.nodup_append] at hall
  obtain ⟨-, hw, hsep⟩ := hall
  have e : mv (walk n m) ++ [decodeEntry cprimeIn] = mv (walk n m ++ [cprimeIn]) := by
    simp [mv]
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [map_fst_mv]
    exact hw.map cellPos_injective
  · intro x hx hmem
    unfold mv at hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    rw [blockerSet, List.mem_toFinset] at hmem
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hmem
    exact hsep c hc e'.cell (List.mem_map_of_mem he') (cellPos_injective hce)

/-- **The whole-stock route certificate of the winner return.** -/
theorem walk_routeOK (S : System 3 Label) (hphysics : S.glue = physics) (n m : ℕ) :
    RouteOK S portIndex (blockerSet n m) (mv (walk n m) ++ [decodeEntry cprimeIn]) := by
  have hF := walk_fresh n m
  obtain ⟨rest, hhead⟩ := RA_head m n
  have hloc := local_at S hphysics (aAnchor m n) _ _ (chk_start (decide (n = 0)))
  rw [mv_atL_snoc] at hloc
  rw [walk_split, hhead] at hF ⊢
  refine route_step S hF hloc (subset_pair (mem_blockerSet (blk_claim n m)) ?_) ?_
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simpa [aReader] using mem_blockerSet (blk_ca 0 m)
    · have hne : decide (n = 0) = false := by simp; omega
      rw [hne, aReader, if_neg Bool.false_ne_true]
      exact mem_blockerSet (blk_sa n m n hpos le_rfl)
  · rw [← hhead]
    refine routeA S hphysics m n _ (by rw [hhead]; exact hF.next) ?_ ?_ ?_ ?_ ?_
    · exact Finset.mem_union_right _ (mem_cellsOf_atL (by
        rw [List.map_append]; exact List.mem_append_right _ chk_heads.2.2.2.2.1))
    · intro j h1 h2
      exact Finset.mem_union_left _ (mem_blockerSet (blk_sa n m j h1 (by omega)))
    · exact Finset.mem_union_left _ (mem_blockerSet (blk_ca n m))
    · intro j h1 h2
      exact Finset.mem_union_left _ (mem_blockerSet (blk_sb n m j h1 h2))
    · exact Finset.mem_union_left _ (mem_blockerSet (blk_cb n m))

/-- **The entry cut of the winner return** (the local entry context required
by the winner-return theorem; intended to be supplied by the probe/claim
residue): the claim and every reader cell are occupied, the walk and the C'
entry cell are vacant, and the first RET_START tile is the only attachable
move. -/
structure RetCut (S : System 3 Label) (st : S.State) (n m : ℕ) : Prop where
  blocked : ∀ c ∈ blockers n m, ¬ Configuration.Vacant st.1 (cellPos c)
  vacant : ∀ e ∈ walk n m ++ [cprimeIn], Configuration.Vacant st.1 (cellPos e.cell)
  frontier : ∃ F : EnabledFrontier S st, F.moves = {decodeEntry (atE (aAnchor m n) startHead)}

#print axioms walk_routeOK

end Tile.Construction.Return.WinnerReturnForced
