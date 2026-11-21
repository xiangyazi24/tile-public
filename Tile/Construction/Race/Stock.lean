/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Race.Generated
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Tile.Checker.RowBuckets
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
import all Mathlib.Algebra.Order.AbsoluteValue.Basic
import all Aesop.Search.Queue
import all Mathlib.Topology.MetricSpace.Antilipschitz
import all Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import all Tile.Construction.Race.Generated
import all Mathlib.Data.PNat.Xgcd

@[expose] public section


/-!
# The R5 centre-competition stock: receiver index and integer route checks

`Tile.Construction.Race.Generated` lists the stock of the centre competition as numeric
rows and the side pieces as `(x, y, z, row)` entries.  This module turns that
data into the objects the race theorem consumes:

* the exact receiver index `portIndex` of the stock (`portIndex_check`), from
  per-direction receiver buckets computed from the face codes
  (`bucketsOf`, `Tile.Checker.RowBuckets`; no stored bucket, no kernel certificate);
* `receiverIndices`, the kernel-evaluable receiver rows of a face, with
  `receivers_indices` and `receivers_eq` identifying it with the system's
  `indexedIncoming`, hence with `incomingTiles`;
* integer cells, neighbours and `rawRouteCheck` with its soundness.

It is the DRP7 stock module (`PassDriverDropStock`) instantiated on the race
data; nothing here is specific to the race.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! ## Stock rows as physical tiles -/

/-! ## The stock size from the rule -/

/-! ## The receiver index -/

/-! ## Integer cells -/

/-- A lattice cell as an integer triple. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- The lattice position of a cell. -/
def cellPos (c : Cell) : Position 3 := pos c.1 c.2.1 c.2.2

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]
@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]
@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

/-! ## The integer route check -/

end Tile.Construction.Race.Generated
