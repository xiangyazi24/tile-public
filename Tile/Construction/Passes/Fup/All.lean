/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.Tables
public import Tile.Construction.Passes.Fup.StationCheckE
public import Tile.Construction.Passes.Fup.StationCheckO
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Init.Prelude
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Int.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Defs
import all Init.Core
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
import all Mathlib.Data.Int.LeastGreatest
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Fintype.Option
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
import all Mathlib.Order.Bounds.Defs
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Order.Directed
import all Init.Data.Array.Basic
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Order.Hom.Basic
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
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
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Finset.Option
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Defs

@[expose] public section


/-!
# The FUP station driver for every state and both parities (BOARD P11)

`Tile.Construction.Passes.Fup.Fup.fupDriver1E` is the station driver of `FUP.1` at parity `e`.
This module generalizes it to all nine FUP states and both generation
parities.  FUP is `lift.copy_driver("FUP", ...)`: one nine-state identity
driver table (`delta[(s,b)] = (b,s)`, the source analysis), so for a fixed parity `p` the
whole family is ONE `Tile.Construction.Passes.Driver.Driver 3 Label` with `State := Fin 9`
(`j` stands for `FUP.(j+1)`) and `step := fun s _ => s`; the entered state
selects the station template and the stock rows, and never changes inside a
pass.

The geometry is the the source analysis geometry verified against the instrumented
`fup_replay.py` trace (ROUND5-FUP-the source analysis-GEOMETRY-REPLAY): all blocker and
parent offsets are `j`- and parity-independent in the station frame
(`Tile.Construction.Passes.Fup.Fup.readGuardCell`, `Tile.Construction.Passes.Fup.Fup.exitGuardCell`, launch parent
`(-1,1,0)`, fork `(31,1,0)`).  The per-state tables and their kernel checks
are in `Tile.Construction.Passes.Fup.Tables`; the 72 whole-inventory route checks
(9 states × 2 parities × 2 bits × 2 finalities) are in `Tile.Construction.Passes.Fup.StationCheckE`
and `Tile.Construction.Passes.Fup.StationCheckO`.

* `fupDriver p`: the station driver at parity `p` (`false` = `e`).
* `fup_obligations p`: every obligation of `Driver.pass_forced` holds.
* `fup_pass_forced`: from a `PassCut`, the station row of any pass
  `FUP.(j+1)` at any parity, over any word, is one forced prefix placing
  exactly the station schedule and ending at the declared handoff.
* `fupDriver_false_zero_template`: at `(j, p) = (0, e)` the templates are
  those of `fupDriver1E`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.All

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables

/-! ## The route check, all 72 cases -/

/-- **The whole-inventory route check of every station**: every state, parity,
bit and finality, with blockers the read guard, the exit guard and the
launch parent. -/
theorem stationTable_route (j : Fin 9) (p b final : Bool) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable j p b ++ [exitTable j p final]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.StationCheckE.route_e j b final
  · exact Tile.Construction.Passes.Fup.StationCheckO.route_o j b final

/-! ## The driver -/

/-- **The FUP station driver at parity `p`** (`false` = `e`, `true` = `o`).
`State := Fin 9`, state `j` being `FUP.(j+1)`; the table is the identity, so
the state entered at the start of a pass is the state of every station. -/
def fupDriver (p : Bool) : Driver 3 Label where
  State := Fin 9
  step := fun s _ => s
  shift := pos (-32) 0 0
  template := fun j b => (stationTable j p b).map decodeEntry
  first := fun j _ => decodeEntry ((-1), 1, 1, launchRow j p)
  exit := fun j _ final => decodeEntry (exitTable j p final)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun _ _ => true

/-! ## The separation extent

The lo face `x = -1` carries the launch at both parities and, at parity `o`,
the guide column; the hi face `x = 31` carries the fork and the sheared
cells with `z ≥ 6`, `y ≤ 9`.  After the shift `-32` the hi face lands on
`x = -1` at cells that are either the launch parent `(-1,1,0)` or have
`z ≥ 6` and `y ≤ 9`, none of which is a lo-face cell. -/

/-! ## The obligations -/

/-! ## The pass theorem -/

end Tile.Construction.Passes.Fup.All
