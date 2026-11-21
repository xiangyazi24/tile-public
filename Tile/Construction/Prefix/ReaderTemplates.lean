/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderDriver
public import Tile.Construction.Prefix.ReaderStock
public import Tile.Construction.Prefix.SourceStateMap
public import Tile.Construction.Prefix.StockTemplate
public import Tile.Construction.Passes.Lift.StationGeometry

public section


set_option autoImplicit false

/-!
# Zero-origin station templates of the Q6SER pass (odd parity), by rule

The template read in generated state `s` with bit `b` is the odd source station
`Tile.Construction.Prefix.Station.stationPiece true (sourceState s) b` at the zero origin: LU at `(-1, 1, 1)`,
decision fork at `(31, 1, 0)`; a tail station carries its double store and the Q6SEAL marker path; the
trigger station carries the 534-cell BACKWRITE detour between its native route and its guide.

Nothing here is a table. The positions are shared through `qgeom` (7 geometries), each the source cell
list `Tile.Construction.Passes.Lift.SemanticGeometry.positions` of one read/write/tail/trigger case. The stock rows `qidx s b`
are the station rule's rows `Tile.Construction.Prefix.StockTemplate.templateRows (sourceState s) b` in the stock's rule
numbering (`Tile.Construction.Prefix.Stock.q6Idx`), so `qidx s b = Tile.Construction.Prefix.StockTemplate.templateIdx (sourceState s) b` holds by
definition (`qidx_rule`). `qLu` is the LU row entered in a state, `qHead` the first tile of the working
reset (the handoff of a completed row). `qstationOK` is the finite check of one template: head, fork,
per-entry geometry (`qcellOK`), distinct positions, and the whole-stock numeric route checks with the
next-station exit and, after a `DONE` state, the handoff.

The literal templates this module replaces (894 row lists, the geometry catalog, the shared bond records)
were checked equal to these rows for all 894 stations before they were deleted: refactor doc
LABELS-STRUCTURAL, section 8, and `docs/refactor/evidence/q6s_template_audit.py`.
-/

namespace Tile.Construction.Prefix.Q6serGen

noncomputable section

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.SemanticGeometry (suffix)

/-- The station geometries after the common reader prefix: the source cells of the seven
read/write/tail/trigger cases (`Tile.Construction.Passes.Lift.SemanticGeometry.suffix`). -/
def readerGeometries : Tile.Checker.ReaderStock.GeometryCatalog where
  tail0 := suffix false false false false
  tail1 := suffix true true false false
  tail2 := suffix true false false false
  tail3 := suffix false true false false
  tail4 := suffix false false false true
  tail5 := suffix false false true false
  tail6 := suffix true true true false

/-- The suffix of a geometry after the common reader prefix. -/
def qsuffix : {bit : Bool} → Tile.Checker.ReaderStock.GeometryKind bit → List (Position 3)
  | _, .g0 => readerGeometries.tail0
  | _, .g1 => readerGeometries.tail1
  | _, .g2 => readerGeometries.tail2
  | _, .g3 => readerGeometries.tail3
  | _, .g4 => readerGeometries.tail4
  | _, .g5 => readerGeometries.tail5
  | _, .g6 => readerGeometries.tail6

/-- The geometry of a station reading `b`, writing `c`, of class `k` (0 ordinary,
1 tail, 2 trigger): ordinary stations by their two bits, the trigger station, and
tail stations by their bit. -/
def qkind : (b : Bool) → Bool → Nat → Tile.Checker.ReaderStock.GeometryKind b
  | false, false, 0 => .g0
  | true, true, 0 => .g1
  | true, false, 0 => .g2
  | false, true, 0 => .g3
  | false, _, 2 => .g4
  | false, _, _ => .g5
  | true, _, _ => .g6

/-- The geometry of the station read in state `s` with bit `b`. -/
def qkindOf (s : QState) (b : Bool) : Tile.Checker.ReaderStock.GeometryKind b :=
  qkind b (qdelta s b).1 (qcls s b)

/-- A stock row, named by its ordinal. -/
structure QRowRef where
  ordinal : Nat

/-- One reader occurrence: its row ordinals and its geometry. -/
structure QReader (bit : Bool) where
  entry : QRowRef
  guard : QRowRef
  lu : Nat
  ln : Nat
  pb : Nat
  bl : Nat
  tail : List Nat
  geometry : Tile.Checker.ReaderStock.GeometryKind bit

/-- The row ordinals of an occurrence, in template order. -/
def QReader.indices {bit : Bool} (reader : QReader bit) : List Nat :=
  [reader.lu, reader.ln, reader.pb, reader.bl, reader.entry.ordinal, reader.guard.ordinal] ++
    reader.tail

/-- The LU row entered in a state: the LU row of its typed source state. -/
def qLu (s : QState) : Nat := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 0)

/-- One occurrence: the rows of the station rule at the typed source state, numbered by the stock's
rule numbering, and the geometry from `qkindOf`. -/
def reader (s : QState) (b : Bool) : QReader b where
  entry := ⟨Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 4)⟩
  guard := ⟨Tile.Construction.Prefix.Stock.q6Idx (.branch (sourceState s) b 0)⟩
  lu := qLu s
  ln := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 1)
  pb := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 2)
  bl := Tile.Construction.Prefix.Stock.q6Idx (.pre (sourceState s) 3)
  tail := (Tile.Construction.Prefix.StockTemplate.tailRows (sourceState s) b).map Tile.Construction.Prefix.Stock.q6Idx
  geometry := qkindOf s b

/-- The distinct station geometries, with the original empty default. -/
def qgeom : Nat → List (Position 3) := readerGeometries.at

def qgeoOf (s : QState) (b : Bool) : Nat := (reader s b).geometry.ordinal

/-- Ordered station indices: the station rule's rows at the typed source state. -/
def qidx (s : QState) (b : Bool) : List Nat := (reader s b).indices

/-- **The template rows are the station rule's rows**, by definition. -/
theorem qidx_rule (s : QState) (b : Bool) :
    qidx s b = Tile.Construction.Prefix.StockTemplate.templateIdx (sourceState s) b := by
  first
  | rfl
  | simp only [qidx, reader, QReader.indices, qLu, Tile.Construction.Prefix.StockTemplate.templateIdx,
      Tile.Construction.Prefix.StockTemplate.templateRows, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]

/-- The numeric station template. -/
def qtemplate (s : QState) (b : Bool) : List (Position 3 × Nat) :=
  (qgeom (qgeoOf s b)).zip (qidx s b)

/-- The first row of the working reset of a completed row. -/
def qHead : Nat := 106572

/-- The read guard of a station reading `b` (the input bit's blocker). -/
def readGuard (b : Bool) : Position 3 := if b then pos 2 0 0 else pos 2 2 0

/-- Per-entry geometry of a station of class `c`: the cells at `z ≥ 0` lie in
the slab `-1 ≤ x ≤ 31` with the two separation faces of `Tile.Construction.Passes.Driver.Extent`;
the cells below the working row (`z < 0`: double stores, markers, detour)
satisfy `x ≤ 27`, lie at `x ≥ -4` unless the station is the trigger, and
never belong to an ordinary station. -/
def qcellOK (c : Nat) (q : Position 3) : Bool :=
  decide ((0 ≤ q 2 →
      -1 ≤ q 0 ∧ q 0 ≤ 31 ∧
      (q 0 = -1 → q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0) ∧
      (q 0 = 31 → q = pos 31 1 0 ∨ 6 ≤ q 2)) ∧
    (q 2 < 0 → q 0 ≤ 27 ∧ (c ≠ 2 → -4 ≤ q 0) ∧ c ≠ 0))

/-- The cell of the next generation's read guard of bit `c`: where the station
writes `c` into the working row. -/
def nextReadGuard (c : Bool) : Position 3 := if c then pos 2 17 0 else pos 2 19 0

/-- The probe-row cell of bit `c`, 14 below the working row. -/
def probeStore (c : Bool) : Position 3 := if c then pos 2 17 (-14) else pos 2 19 (-14)

/-- The written bit is deposited: the station occupies the working-row cell of
its output bit and not the other one; a tail station also occupies the probe-row
cell of its output bit and not the other one. -/
def qwriteOK (s : QState) (b : Bool) : Bool :=
  let g := qgeom (qgeoOf s b)
  let c := (qdelta s b).1
  decide (nextReadGuard c ∈ g) && decide (nextReadGuard (!c) ∉ g) &&
  (decide (qcls s b ≠ 1) || (decide (probeStore c ∈ g) && decide (probeStore (!c) ∉ g)))

/-- The order facts of the driver: `qpost` is closed under steps, a station
entered before the trigger state is reachable only from ordinary stations,
and the trigger station is entered in a state that can reach itself. -/
def qorderOK (s : QState) (b : Bool) : Bool :=
  (!qpost s || qpost (qdelta s b).2) &&
  (qpost (qdelta s b).2 || decide (qcls s b = 0)) &&
  (decide (qcls s b ≠ 2) || !qpost s)

end

end Tile.Construction.Prefix.Q6serGen

#print axioms Tile.Construction.Prefix.Q6serGen.qidx_rule
