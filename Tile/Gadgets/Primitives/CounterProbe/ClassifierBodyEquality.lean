/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierCore

@[expose] public section


/-!
# Distinctness of cells in coupled columns: the equality half of the body

The contact ledgers answer where two generated columns *touch*. A generated row
also has to know where they *coincide*, because the positions of a placement
plan must be `Nodup`, and an occupied cell can never be placed twice. This
module supplies the two coupled cases of that second question.

**Certified reimplementation, not a transcription.** No coordinate table for the
counter appears in Meunier et al. §4.2.3 or its delegated references. No paper
erratum is claimed.

## The case division, and where each case is closed

For two cells of the generated body the possible relative positions are:

| relative position | distinctness |
| --- | --- |
| one column | `Incidence.columnCell_injective` |
| columns `i`, `i + 1` of one row | `adjacentColumn_ne`, below |
| rows `r`, `r + 1` of one column, coupled by the row handoff | `consecutiveRow_ne`, below |
| either diagonal | `diagonal_ne`, `antidiagonal_ne` in `ClassifierDiagonal` |
| two or more columns or rows apart | the column-gap and row-gap theorems |

Together these exhaust the case division, which is what a global `Nodup` for the
generated plan is assembled from.

## Why the two cases here are structural rather than exhaustive

Neither theorem enumerates phase pairs, and neither needs to.

The adjacent-column case is a pure **window** argument: the four `x` lanes of
column `i` and the four of column `i + 1` are disjoint intervals, so no bit
assignment can bring a cell of one onto a cell of the other.

The consecutive-row case is the one place where the windows do *not* separate
the cells: two consecutive sweeps genuinely share the plane
`sweepPlane (r + 1)`, since that is where one writes its bumps and the next
reads them. The three-plane windows therefore only force a hypothetical shared
cell **into** that plane, and the separation itself comes from the micro-z band
rule of `Geometry.lean`: in the shared plane the writing sweep occupies only
`{σ, 2σ, 3σ}` and the reading sweep only `{0, -σ}`, for the sign `σ` of the bit
that was handed over. This is exactly why the statement builds in the row
handoff instead of quantifying over an independent next input — with independent
signs the two bands overlap and the cells really do collide.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Classifier

open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence

variable (i r : ℕ)

/-- **Adjacent columns share no cell.** For *arbitrary* phases `a` of column `i`
and `b` of column `i + 1` in one row, and for *arbitrary* independent bits in
both columns, the two generated cells are distinct.

This is the adjacent-column half of the equality classification a generated row
needs. Together with `Incidence.columnCell_injective` within one column, the
consecutive-row and diagonal distinctness theorems, and the column and row gap
theorems of `Geometry.lean`, it is what a global `Nodup` for the generated plan
is assembled from.

The proof is the lane window, not a case split: every cell of column `i` has
`x`-coordinate in `[4i, 4i + 3]` and every cell of column `i + 1` has it in
`[4i + 4, 4i + 7]`, so no bit assignment can make them meet. -/
theorem adjacentColumn_ne (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    columnCell i r bIn bOut a ≠ columnCell (i + 1) r bIn' bOut' b := by
  intro h
  have hwest := columnPath_x_bounds i r bIn bOut (columnCell_mem i r bIn bOut a)
  have heast := columnPath_x_bounds (i + 1) r bIn' bOut'
    (columnCell_mem (i + 1) r bIn' bOut' b)
  rw [h] at hwest
  simp only [columnBase] at hwest heast
  omega

/-- **Consecutive rows of one column share no cell.** For *arbitrary* phases `a`
of row `r` and `b` of row `r + 1`, under the row handoff that the next row reads
the bit this row wrote, the two generated cells are distinct.

This is the consecutive-row half of the equality classification a generated row
needs; with `Incidence.columnCell_injective` inside a column, the
adjacent-column and diagonal distinctness theorems, and the gap theorems of
`Geometry.lean`, it is what a global `Nodup` for the generated plan is assembled
from.

The handoff is load-bearing here, not decorative. The two rows share the plane
`sweepPlane (r + 1)`, and it is only because the next row reads the bit this row
wrote that the writing sweep stays in the band `{σ, 2σ, 3σ}` while the reading
sweep stays in `{0, -σ}` for the *same* `σ`. Quantifying over an independent
next input would make the two bands overlap and the cells genuinely collide.

The proof consumes that band rule rather than reproving it: the two three-plane
windows force any shared cell into the plane `sweepPlane (r + 1)`, and
`Geometry.columnPath_shared_plane_disjoint` closes it there. -/
theorem consecutiveRow_ne (bIn bOut bOut' : Bool) (a b : Fin 26) :
    columnCell i r bIn bOut a ≠ columnCell i (r + 1) bOut bOut' b := by
  intro h
  have hthis := columnPath_y_bounds i r bIn bOut (columnCell_mem i r bIn bOut a)
  have hnext := columnPath_y_bounds i (r + 1) bOut bOut'
    (columnCell_mem i (r + 1) bOut bOut' b)
  rw [h] at hthis
  rw [sweepPlane_succ] at hnext
  have hplane : columnCell i (r + 1) bOut bOut' b 1 = sweepPlane r - 2 := by omega
  exact columnPath_shared_plane_disjoint i r bIn
    (columnCell_mem i r bIn bOut a) (by rw [h]; exact hplane)
    (columnCell_mem i (r + 1) bOut bOut' b)
    (by rw [sweepPlane_succ]; exact hplane) h

end Classifier
end CounterProbe
end Gadgets
end Tile
