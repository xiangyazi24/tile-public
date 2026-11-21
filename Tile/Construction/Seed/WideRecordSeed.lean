/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.CheckedPlacementRun
public import Tile.ATAM.ForcedPrefixAppend
public import Tile.ATAM.GlueLift
public import Tile.ATAM.OriginParametric
public import Tile.ATAM.PointwiseInvariant
public import Tile.ATAM.RegionLanguage
public import Tile.ATAM.SaturatedSeedExtension
public import Tile.ATAM.StepwiseRun
public import Tile.Checker.FiniteSeedMultiRoot
public import Tile.Checker.RelabelInventoryExtension
public import Tile.Construction.Encoding.SelectionAutomaton

@[expose] public section


/-!
# R2 · arbitrary-width record seed (a spine of capped occupancy gadgets)

`R2CappedRecordSeed` stores two Boolean id bits per segment, under the two
publishers of the selector row.  This module stores a record of **arbitrary
fixed width `k + 1`** per segment, readable serially by the same occupancy
probe (`Tile.Construction.Seed.WideRecordReader`), with a stock of tiles that does not depend on the
width.

## Geometry (segment at origin `o`)

* The cap under the *second* publisher becomes a **spine cap**: the same two
  faces as before plus one west face carrying the spine glue.
* A **spine** hangs west of it, at `x = o - 1, z = 0`, from `y = -4` down to
  `yEnd k = -10 - 3k`.
* **Level `i`** (`0 ≤ i ≤ k`) sits at `Y_i = -6 - 3 i`: a side cap at
  `(o, Y_i, 0)` bonded west to the spine, and its blocker at `(o, Y_i, 1)`
  (bit `true`, cap face `z+`) or `(o, Y_i - 1, 0)` (bit `false`, cap face `y-`).
  The two candidate blocker cells share the vacant common neighbour
  `(o, Y_i - 1, 1)`, the reader's probe cell.
* Below the last level the spine ends with a **bridge** `(o, yEnd, 0)` and a
  **terminator** `(o + 1, yEnd, 0)`.  The terminator cell and the cap of a
  (hypothetical) next level are the two cells a reader's end probe compares:
  at every level exactly one of "next cap" `(o, Y_i - 3, 0)` and "terminator
  row" `(o + 1, Y_i - 4, 0)` is occupied.

Every face of every gadget tile is an `idOut` label and is consumed inside
the seed.  The whole extension is a `SaturatedSeed` of the selector row: the
selector dynamics transport exactly, and no gadget tile ever attaches.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.WideRecordSeed

open Tile.Geometry Tile.ATAM Tile.Checker.FiniteSeed
open Tile.Construction.Encoding.SideEncoder






/-! ## Tiles -/

/-! ### Faces -/

/-! ## Level geometry -/

/-- The row of level `i`. -/
def levelY (i : ℕ) : ℤ := -6 - 3 * (i : ℤ)

/-- The bottom row of the spine for width `k + 1`. -/
def yEnd (k : ℕ) : ℤ := levelY k - 4

/-- The level index of a row (meaningful on level rows only). -/
def levelIndex (y : ℤ) : ℕ := ((-6 - y) / 3).toNat

/-- `y` is the row of a level `≤ k`. -/
def IsLevel (k : ℕ) (y : ℤ) : Prop := levelY (levelIndex y) = y ∧ levelIndex y ≤ k

instance (k : ℕ) (y : ℤ) : Decidable (IsLevel k y) :=
  inferInstanceAs (Decidable (levelY (levelIndex y) = y ∧ levelIndex y ≤ k))

/-! ### Positions -/

/-! ## The segment raw assembly -/

/-! ### Linear arithmetic on rows -/

/-- Unfold the row constants and close by `omega`. -/
macro "rows" : tactic =>
  `(tactic| ((try simp only [levelY, yEnd, capPosA, capPosB, blockerPosA, blockerPosB,
      blockerPos, blockerAt, sidePos, sideBlockerPos, spinePos, bridgePos, termPos, pt_eq_pt,
      pt_zero, pt_one, pt_two, Bool.false_eq_true, if_true, if_false, ne_eq, not_and,
      not_false_eq_true, and_true, true_and] at *) <;> omega))

/-! ### Direct lookups -/


/-! ## The row-level raw assembly -/

/-! ## Saturation -/


/-! ## Legality of the combined seed: multi-root walks -/

/-! ### The spine walk -/

variable (m : Mark) (rest : List Mark) (bits : ℕ → Bool × Bool) (k : ℕ) (table : ℕ → ℕ → Bool)

/-! ### The level walks -/

/-! ### The whole gadget walk of one segment -/

/-! ## The saturated seed extension and the wide row system -/

/-! ## The faithful geometric record -/

end Tile.Construction.Seed.WideRecordSeed
