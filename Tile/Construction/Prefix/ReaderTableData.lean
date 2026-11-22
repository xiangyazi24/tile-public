/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixReader
import all Tile.Construction.Prefix.ReaderTemplates

@[expose] public section


/-! Q6SER table data and its driver, independent of station route certificates. -/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serTable

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver
open Tile.Construction.Prefix.Q6serGen (QState qdelta qdone qpost qcls qcellOK readGuard
  nextReadGuard probeStore qorderOK qorderOK_all)
open Tile.Construction.Prefix.ReaderWord (qrun)

/-! ## Tables -/

/-- **A Q6SER station table**: the parity-dependent data of the pass. -/
structure Table where
  /-- The number of glue labels. -/
  N : ℕ
  /-- The stock. -/
  stock : Stock
  /-- The distinct station geometries. -/
  geom : ℕ → List (Position 3)
  /-- The geometry of the station read in state `s` with bit `b`. -/
  geoOf : QState → Bool → ℕ
  /-- The stock rows of the station read in state `s` with bit `b`. -/
  idx : QState → Bool → List ℕ
  /-- The LU row entered in a state. -/
  lu : QState → ℕ
  /-- The handoff row of a completed row (the first tile of the working reset). -/
  head : ℕ

namespace Table

variable (T : Table)

/-- The numeric station template. -/
def template (s : QState) (b : Bool) : List (Position 3 × ℕ) :=
  (T.geom (T.geoOf s b)).zip (T.idx s b)

/-- The physical tile of a stock row. -/
def tileOf (i : ℕ) : PhysicalTile 3 (Fin T.N) := T.stock.tileAt (N := T.N) i

/-- The physical station route read in state `s` with bit `b`. -/
def localMoves (s : QState) (b : Bool) : List (PhysicalMove 3 (Fin T.N)) :=
  (T.template s b).map (T.stock.decode (N := T.N))

/-- The LU tile entered in state `s`. -/
def luTile (s : QState) : PhysicalTile 3 (Fin T.N) := T.tileOf (T.lu s)

/-- The handoff tile of a completed row. -/
def headTile : PhysicalTile 3 (Fin T.N) := T.tileOf T.head

/-- The exit guard: at a nonfinal station the reset cell, at the final station
the next-LU cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- **The Q6SER pass of the table**, as a pass driver. -/
def driver : Driver 3 (Fin T.N) where
  State := QState
  step := fun s b => (qdelta s b).2
  shift := pos (-32) 0 0
  template := T.localMoves
  first := fun s _ => (pos (-1) 1 1, T.luTile s)
  exit := fun s b final =>
    if final then (pos 31 2 0, T.headTile) else (pos 31 1 1, T.luTile (qdelta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => qdone (qdelta s b).2

end Table

/-! ## The odd instance is the existing Q6SER pass -/

/-- The odd-parity tables of `Q6serGen`. -/
def oddTable : Table where
  N := Q6serGen.labelCount
  stock := Q6serGen.stock
  geom := Q6serGen.qgeom
  geoOf := Q6serGen.qgeoOf
  idx := Q6serGen.qidx
  lu := Q6serGen.qLu
  head := Q6serGen.qHead

theorem odd_localMoves : oddTable.localMoves = Tile.Construction.Prefix.PrefixReader.localMoves :=
    (rfl)
theorem odd_luTile : oddTable.luTile = Tile.Construction.Prefix.PrefixReader.luTile := rfl
theorem odd_exitGuard : Table.exitGuard = Tile.Construction.Prefix.PrefixReader.exitGuard := (rfl)

/-- The generic handoff tile of the odd table is
`Tile.Construction.Prefix.PrefixReader.headTile`. -/
theorem odd_headTile : oddTable.headTile = Tile.Construction.Prefix.PrefixReader.headTile := rfl

end

end Tile.Construction.Prefix.Q6serTable
