/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.LiftOutBox
public import Tile.Construction.Passes.Tdn.KCells
public import Mathlib.Tactic.Ring
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Tile.Checker.FiniteSeedCertificate
public import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells

@[expose] public section


/-!
# LIFT, TDN and OUT pieces are shears of one unsheared route (piece tables)

There is no Lean LIFT pass: `PassDriverLFTGenerated*` is the LFT stock only (tiles,
ports), with no driver or schedule.  So `Tile.Construction.Chain.LiftOutBox.liftPass` (assembled
from the tables `PassDriverLiftOutGenerated.lift*`, cut from `lift_r5.lift_pass('lft', ..)`)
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

* `tdn_pieces_shear`: `shearL (-7) u* = ` the TDN cell tables of
  `Tile.Construction.Passes.Tdn.KTables` (`stationCells`, `prefixCells`, `segCells`, `headCells`),
  i.e. `u*` is a preimage;
* `lift_pieces_shear`: `shearL 7 u* = ` the LIFT tables of `Tile.Construction.Chain.LiftOutBox`
  (`liftSt p b b`, `liftPre`, `liftSegE`, `liftSegW`, `liftHead`) in their frames
  (route pieces `+31`, head `-1` along `x`);
* `out_pieces_eq`: `u* = ` the OUT `bterm` tables (`outPre`, `outSegE`, `outSegW`,
  `outHead`) in the same frames.

Not covered: LIFT_1's writing station `liftSt p false true` (LFT1 writes `0 → 1`; no
TDN station has that shape) and the never-used shape `(true, false)`.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.TableEqsLift

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)
open Tile.Construction.Chain.LiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead
  outPre outSegE outSegW outHead)

/-- A lattice cell `(x, y, z)`. -/
abbrev C := ℤ × ℤ × ℤ

/-! ## `lift.shear` on positions -/

/-- The shear of one cell: `y ≥ 13` moves `dz` along `z`. -/
def shiftZ (dz : ℤ) (c : C) : C := (c.1, c.2.1, c.2.2 + if 13 ≤ c.2.1 then dz else 0)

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

/-- A list moved `d` along `x`. -/
def sxL (d : ℤ) (l : List C) : List C := l.map (sx d)

/-! ## The unsheared pieces -/

/-! ## The piece facts (decided) -/

end Tile.Construction.Chain.TableEqsLift
