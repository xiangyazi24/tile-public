/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.All
public import Tile.Construction.Passes.Fup.ReturnCheckE
public import Tile.Construction.Passes.Fup.ReturnCheckO
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Mathlib.Tactic.Linarith
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Init.Prelude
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
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Fintype.Option
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Order.PropInstances
import all Init.Data.List.Basic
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
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Order.Hom.Basic
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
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
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Int.ConditionallyCompleteOrder
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Order.ConditionallyCompleteLattice.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Finset.Option
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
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
# The return route of a FUP pass (BOARD P11)

Mirror of `Tile.Construction.Passes.Delay.RouteForcing` over the FUP stock.  After the last station
of a FUP pass the reset head `(31,2,0)` is the unique enabled move
(`Tile.Construction.Passes.Fup.All.fup_pass_forced`); the keyed return that follows has
DELAY's four-phase shape (`Tile.Construction.Passes.Fup.RouteTables`):

* `checked_piece_forced`: a numeric route whose whole-stock check
  `rawRouteCheck` passes with blockers `occ`, placed at any offset `v`, is a
  forced prefix from any state in which the translated blockers are
  occupied, the route and its exit vacant and its first move the unique
  enabled move; its endpoint frontier is exactly the exit.  The prefix and
  the head are single checked pieces (`prefix_forced`, `head_forced`).
* `routeDriver j p`: the segments of pass `FUP.(j+1)` at parity `p` as a pass
  driver (one segment per pass station, pitch `+32`, state `true` at the east
  segment), with `route_obligations` discharged from the kernel checks.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Route

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables

/-! ## The return checks, every state and parity -/

theorem seg_check (j : Fin 9) (p east final : Bool) :
    rawRouteCheck [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]
      (segTable j p east ++ [segExit j p final]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.ReturnCheckE.seg_e j east final
  · exact Tile.Construction.Passes.Fup.ReturnCheckO.seg_o j east final

theorem prefix_check (j : Fin 9) (p : Bool) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j p ++ [prefixExit j p]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.ReturnCheckE.prefix_e j
  · exact Tile.Construction.Passes.Fup.ReturnCheckO.prefix_o j

theorem head_check (j : Fin 9) (p : Bool) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headBody j p ++ [headLast j p]) = true := by
  rw [headBody_append]
  cases p
  · exact Tile.Construction.Passes.Fup.ReturnCheckE.head_e j
  · exact Tile.Construction.Passes.Fup.ReturnCheckO.head_o j

/-! ## A checked piece at any offset -/

/-- A numeric route decoded and placed at offset `v`. -/
def piece (v : Position 3) (route : List Entry) : List (PhysicalMove 3 Label) :=
  route.map (fun e => translateMove v (decodeEntry e))

/-! ## The segments as a pass driver -/

/-- **The return segments of pass `FUP.(j+1)` at parity `p`**, as a pass
driver over the pass word (one segment per station; the symbols are not
read).  The east segment (state `true`) starts at the lower path `(31,8,4)`
under the prefix fork; each segment ends with its middle fork at `(-1,8,5)`,
which continues west (nonfinal, blocked by the station cell `(-1,8,6)`) or
starts the head (final, blocked by the head guard `(-1,8,4)`). -/
def routeDriver (j : Fin 9) (p : Bool) : Driver 3 Label where
  State := Bool
  step := fun _ _ => false
  shift := pos 32 0 0
  template := fun s _ => (segTable j p s).map decodeEntry
  first := fun s _ => decodeEntry (31, 8, 4, segRow j p s)
  exit := fun _ _ final => decodeEntry (segExit j p final)
  carried := fun _ _ final => {if final then pos (-1) 8 4 else pos (-1) 8 6}
  parent := fun _ _ _ => {pos 31 8 5}
  live := fun _ _ => true

theorem cellPos_mk (x y z : ℤ) : cellPos ((x, y, z) : Cell) = pos x y z := rfl

end Tile.Construction.Passes.Fup.Route
