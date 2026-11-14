/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainLiftOutBox
public import Tile.Section4.Round3.PassDriverTdnKTables
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated

@[expose] public section


/-!
# LIFT, TDN and OUT pieces are shears of one unsheared route (piece tables)

There is no Lean LIFT pass: `PassDriverLFTGenerated*` is the LFT stock only (tiles,
ports), with no driver or schedule.  So `R5ChainLiftOutBox.liftPass` (assembled from
the tables `PassDriverLiftOutGenerated.lift*`, cut from `lift_r5.lift_pass('lft', ..)`)
has no Lean object to be compared with.  What the generators do determine is the
relation between the tables: `lift.lift_pass` builds a LIFT pass (`dz = +7`) and a
TDN/TDM pass (`dz = -7`) as `lift.shear(tiles, 0, dz, ..)` of the same unsheared
tiles for a copy driver (`seam.native_and_guide` stations, `lift.keyed_route`
return), and OUT's `bterm` return (`cbp_stock.keyed_route`) is that return unsheared.

This module mirrors `lift.shear` on positions (`shearL dz`: cells with `y ≥ 13`
move `dz` in `z`; where two consecutive cells come apart, the vertical bridge at the
second cell's `(x, y)` from the first cell's `z` toward its own, `SHEAR_BRIDGE`) and
proves, piece by piece (both parities; decided on the tables), with the unsheared
pieces `u*` computed from the TDN tables by `unshearL (-7)`:

* `tdn_pieces_shear`: `shearL (-7) u* = ` the TDN cell tables of `PassDriverTdnKTables`
  (`stationCells`, `prefixCells`, `segCells`, `headCells`), i.e. `u*` is a preimage;
* `lift_pieces_shear`: `shearL 7 u* = ` the LIFT tables of `R5ChainLiftOutBox`
  (`liftSt p b b`, `liftPre`, `liftSegE`, `liftSegW`, `liftHead`) in their frames
  (route pieces `+31`, head `-1` along `x`);
* `out_pieces_eq`: `u* = ` the OUT `bterm` tables (`outPre`, `outSegE`, `outSegW`,
  `outHead`) in the same frames.

Not covered: LIFT_1's writing station `liftSt p false true` (LFT1 writes `0 → 1`; no
TDN station has that shape) and the never-used shape `(true, false)`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTableEqsLift

open Tile.Section4.Round3.PassDriverTdnKTables (stationCells prefixCells segCells headCells)
open Tile.Section4.Round3.R5ChainLiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead
  outPre outSegE outSegW outHead)

/-- A lattice cell `(x, y, z)`. -/
abbrev C := ℤ × ℤ × ℤ

/-! ## `lift.shear` on positions -/

/-- The shear of one cell: `y ≥ 13` moves `dz` along `z`. -/
def shiftZ (dz : ℤ) (c : C) : C := (c.1, c.2.1, c.2.2 + if 13 ≤ c.2.1 then dz else 0)

/-- Its inverse. -/
def unshiftZ (dz : ℤ) (c : C) : C := (c.1, c.2.1, c.2.2 - if 13 ≤ c.2.1 then dz else 0)

/-- Unit-distance adjacency. -/
def adjB (a b : C) : Bool :=
  (a.1 - b.1).natAbs + (a.2.1 - b.2.1).natAbs + (a.2.2 - b.2.2).natAbs == 1

/-- The vertical bridge between sheared cells `A` and `B`: `(B.x, B.y, z)` for `z`
from `A.z` toward `B.z`, `B.z` excluded (`range(z0, z1, step)` in `lift.shear`). -/
def bridgePts (A B : C) : List C :=
  if A.2.2 ≤ B.2.2 then (List.range (B.2.2 - A.2.2).toNat).map fun i => (B.1, B.2.1, A.2.2 + i)
  else (List.range (A.2.2 - B.2.2).toNat).map fun i => (B.1, B.2.1, A.2.2 - i)

/-- The bridge `lift.shear` inserts between consecutive cells `a`, `b`: none when
their sheared cells are adjacent. -/
def bridge (dz : ℤ) (a b : C) : List C :=
  if adjB (shiftZ dz a) (shiftZ dz b) then [] else bridgePts (shiftZ dz a) (shiftZ dz b)

/-- The shear of a serial path after the cell `a`. -/
def shearAux (dz : ℤ) : C → List C → List C
  | _, [] => []
  | a, b :: t => bridge dz a b ++ shiftZ dz b :: shearAux dz b t

/-- **`lift.shear(tiles, 0, dz, ..)` on positions.** -/
def shearL (dz : ℤ) : List C → List C
  | [] => []
  | a :: t => shiftZ dz a :: shearAux dz a t

/-- Undo a shear: unshift, dropping every cell not adjacent to the last kept one
(the bridge cells).  Only used to compute the witnesses below. -/
def unshearAux (dz : ℤ) : C → List C → List C
  | _, [] => []
  | a, t :: r => if adjB a (unshiftZ dz t) then unshiftZ dz t :: unshearAux dz (unshiftZ dz t) r
      else unshearAux dz a r

def unshearL (dz : ℤ) : List C → List C
  | [] => []
  | t :: r => unshiftZ dz t :: unshearAux dz (unshiftZ dz t) r

/-- A list moved `d` along `x`. -/
def sxL (d : ℤ) (l : List C) : List C := l.map (sx d)

/-! ## The unsheared pieces -/

/-- The unsheared station of read (= written) bit `b`, parity `p` (`true` = `o`). -/
def uSt (p b : Bool) : List C := unshearL (-7) (stationCells p b)
/-- The unsheared return prefix (frame of `PassDriverTdnKTables`). -/
def uPre (p : Bool) : List C := unshearL (-7) (prefixCells p)
/-- The unsheared return segment (`east = true`: the first one). -/
def uSeg (p east : Bool) : List C := unshearL (-7) (segCells p east)
/-- The unsheared head, gate last. -/
def uHead (p : Bool) : List C := unshearL (-7) (headCells p)

/-! ## The piece facts (decided) -/

/-- **The TDN tables are the `-7` shears of the unsheared pieces.** -/
theorem tdn_pieces_shear :
    (∀ p b : Bool, shearL (-7) (uSt p b) = stationCells p b) ∧
      (∀ p : Bool, shearL (-7) (uPre p) = prefixCells p) ∧
      (∀ p e : Bool, shearL (-7) (uSeg p e) = segCells p e) ∧
      (∀ p : Bool, shearL (-7) (uHead p) = headCells p) := by
  decide +kernel

/-- **The LIFT tables are the `+7` shears of the same pieces** (copy stations
`(b, b)`; route pieces in the LIFT frames: `+31`, head `-1` along `x`). -/
theorem lift_pieces_shear :
    (∀ p b : Bool, shearL 7 (uSt p b) = liftSt p b b) ∧
      (∀ p : Bool, shearL 7 (uPre p) = sxL 31 (liftPre p)) ∧
      (∀ p : Bool, shearL 7 (uSeg p true) = sxL 31 (liftSegE p)) ∧
      (∀ p : Bool, shearL 7 (uSeg p false) = sxL 31 (liftSegW p)) ∧
      (∀ p : Bool, shearL 7 (uHead p) = sxL (-1) (liftHead p)) := by
  decide +kernel

/-- **OUT's `bterm` return tables are the unsheared route pieces** (same frames). -/
theorem out_pieces_eq :
    (∀ p : Bool, uPre p = sxL 31 (outPre p)) ∧
      (∀ p : Bool, uSeg p true = sxL 31 (outSegE p)) ∧
      (∀ p : Bool, uSeg p false = sxL 31 (outSegW p)) ∧
      (∀ p : Bool, uHead p = sxL (-1) (outHead p)) := by
  decide +kernel

/-- The end cells of the unsheared pieces (all below the cut `y = 13`). -/
theorem u_ends :
    (∀ p b : Bool, (uSt p b).head? = some (-1, 1, 1) ∧ (uSt p b).getLast? = some (31, 1, 0)) ∧
      (∀ p : Bool, (uPre p).head? = some (31, 2, 0) ∧ (uPre p).getLast? = some (31, 8, 5)) ∧
      (∀ p e : Bool, (uSeg p e).head? = some (31, 8, 4) ∧ (uSeg p e).getLast? = some (-1, 8, 5)) ∧
      (∀ p : Bool, (uHead p).head? = some (-1, 8, 6)) := by
  decide +kernel

end Tile.Section4.Round3.R5ChainTableEqsLift

#print axioms Tile.Section4.Round3.R5ChainTableEqsLift.tdn_pieces_shear
#print axioms Tile.Section4.Round3.R5ChainTableEqsLift.lift_pieces_shear
#print axioms Tile.Section4.Round3.R5ChainTableEqsLift.out_pieces_eq
#print axioms Tile.Section4.Round3.R5ChainTableEqsLift.u_ends
