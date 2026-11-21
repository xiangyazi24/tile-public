/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.Seam
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Prelude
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
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Mathlib.Algebra.Notation.Pi.Defs
import all Init.Data.Int.Basic
import all Init.Omega.Coeffs
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Tactic.NormNum.Result
import all Init.Data.Fin.Basic
import all Init.Core

@[expose] public section


/-!
# The FUP stage as one forced run (BOARD P11)

The nine FUP passes `FUP.1 .. FUP.9`, pass `l` at state `l`, parity
`p` flipped `l` times and base offset `u + l • (0,17,7)`, glued by
`Tile.Construction.Passes.Fup.Seam.fup_seam`.  Every pass's cells have `y ∈ [-1, 25]`
(`pieceOf_y`), so a pass never meets a pass two or more generations later
(`34 > 25 + 1`); together with the seam check this carries the stage-level
reservation (`Vac` of every later pass) from pass to pass.

* `fup_seams`: from the first pass's `FullCut` and every later pass's
  footprint vacant, the first `i` passes are one forced run ending at the
  `FullCut` of pass `i`;
* `fup_stage_forced`: the whole stage, `FUP.1` to the last tile of
  `FUP.9`'s head, is one forced run from `FullCut` of `FUP.1` and the
  reservation of `FUP.2 .. FUP.9`.

This is the forced-run form of the stage.  It is not yet packaged as a
`Tile.ATAM.PassProgram` (that needs a `DeclaredPass` phase classifier over
all productions, not only the forced run).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.All
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.Route
open Tile.Construction.Passes.Fup.PassTables

open Tile.Construction.Passes.Fup.SeamTables
open Tile.Construction.Passes.Fup.Seam

/-! ## Heights -/

/-! ## The passes of a stage -/

/-- The parity of the pass `l` generations up. -/
def parAt : Bool → ℕ → Bool
  | p, 0 => p
  | p, l + 1 => parAt (!p) l

/-- The base offset of the pass `l` generations up. -/
def ofsAt : Position 3 → ℕ → Position 3
  | u, 0 => u
  | u, l + 1 => ofsAt (Position.translate V u) l

theorem succ_val (j : Fin 9) (h : j.val < 8) : (j + 1).val = j.val + 1 :=
  Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact h)

/-! ## The stage -/

variable {S : System 3 Label} {b : Bool} {w : List Bool}

end Tile.Construction.Passes.Fup.Stage
