/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverQ6ser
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

@[expose] public section


/-! Q6SER table data and its driver, independent of station route certificates. -/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverQ6serTable

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.Q6serGen (QState qdelta qdone qpost qcls qcellOK readGuard
  nextReadGuard probeStore qorderOK qorderOK_all)
open Tile.Section4.Round3.Q6serWord (qrun)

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

/-- The write check of one station (`Q6serGen.qwriteOK` over the table). -/
def writeOK (s : QState) (b : Bool) : Bool :=
  let g := T.geom (T.geoOf s b)
  let c := (qdelta s b).1
  decide (nextReadGuard c ∈ g) && decide (nextReadGuard (!c) ∉ g) &&
  (decide (qcls s b ≠ 1) || (decide (probeStore c ∈ g) && decide (probeStore (!c) ∉ g)))

/-- **The finite check of one station template** (`Q6serGen.qstationOK` over
the table). -/
def stationOK (s : QState) (b : Bool) : Bool :=
  let t := T.template s b
  let nxt := (qdelta s b).2
  decide (t.head? = some (pos (-1) 1 1, T.lu s)) &&
  decide (pos 31 1 0 ∈ t.map Prod.fst) &&
  (t.map Prod.fst).all (qcellOK (qcls s b)) &&
  decide ((t.map Prod.fst ++ [pos 31 1 1]).Nodup) &&
  T.stock.rawRouteCheck [pos (-1) 1 0, readGuard b, pos 31 2 0]
    (t ++ [(pos 31 1 1, T.lu nxt)]) &&
  (!qdone nxt ||
    (decide ((t.map Prod.fst ++ [pos 31 2 0]).Nodup) &&
     T.stock.rawRouteCheck [pos (-1) 1 0, readGuard b, pos 31 1 1]
       (t ++ [(pos 31 2 0, T.head)]))) &&
  decide ((T.geom (T.geoOf s b)).length = (T.idx s b).length) &&
  T.writeOK s b

/-- The tile set of the table's system. -/
def tileSet : Finset (PhysicalTile 3 (Fin T.N)) := T.stock.tileSet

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

theorem odd_localMoves : oddTable.localMoves = PassDriverQ6ser.localMoves := (rfl)
theorem odd_luTile : oddTable.luTile = PassDriverQ6ser.luTile := rfl
theorem odd_exitGuard : Table.exitGuard = PassDriverQ6ser.exitGuard := (rfl)

/-- The generic driver of the odd table is `PassDriverQ6ser.q6serDriver`. -/
theorem odd_driver : oddTable.driver = PassDriverQ6ser.q6serDriver := by
  unfold Table.driver PassDriverQ6ser.q6serDriver
  rw [odd_localMoves, odd_luTile, odd_exitGuard]
  rfl

/-- The generic handoff tile of the odd table is `PassDriverQ6ser.headTile`. -/
theorem odd_headTile : oddTable.headTile = PassDriverQ6ser.headTile := rfl

end

end Tile.Section4.Round3.PassDriverQ6serTable

#print axioms Tile.Section4.Round3.PassDriverQ6serTable.odd_driver
