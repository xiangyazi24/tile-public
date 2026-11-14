/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierCore

@[expose] public section


/-!
# The diagonal case: no contact and no shared cell

The fourth and last of the exhaustive phase ledgers, and the only one whose
answer is empty. A column displaced by **one column and one row
simultaneously** never touches the original, in either diagonal direction, for
arbitrary phases and arbitrary independent bits.

Unlike the other three this module needs no enumeration over phase pairs. Grid
adjacency moves exactly one coordinate, so a diagonal displacement can only be
absorbed if one of the two displacements is already invisible in the
coordinates; the lane window and the plane window rule that out except at a
single corner, where the micro-heights then disagree. The proof is two window
lemmas, four corner lemmas, and linear arithmetic.

Together with the other three ledgers and the gap theorems of `Geometry.lean`,
this exhausts the relative positions two cells of the generated body can
occupy.

**Certified reimplementation, not a transcription.** No coordinate table for
the counter appears in Meunier et al. §4.2.3 or its delegated references. No
paper erratum is claimed.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Classifier

open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence

variable (i r : ℕ)

/-! ## The diagonal case: no contact at all

The fourth and last of the exhaustive statements, and the only one whose answer
is empty. A column displaced by **one column and one row simultaneously** never
touches the original, in either diagonal direction.

Unlike the first three groups this one needs no phase enumeration over pairs.
Grid adjacency moves exactly one coordinate, so a diagonal displacement can
only be absorbed if one of the two displacements is already invisible in the
coordinates — and the lane window and the plane window rule that out except at
a single corner, where the micro-heights then disagree. The proof is therefore:
two window lemmas, **four** corner lemmas, and linear arithmetic. The two
diagonals reach opposite corners and so consume one pair of corner lemmas each:
the south-east diagonal uses `east_deep` against `west_shallow`, and the
south-west diagonal uses `west_deep` against `east_shallow`.

This is what makes the first three groups a complete audit of a generated row
and its successor: any two cells of the construction lie in the same column,
in adjacent columns of one row, in one column of consecutive rows, in a
diagonal position, or far enough apart that `Geometry.lean`'s gap theorems
apply. -/

/-- **The lane window, in offset form.** Every phase of a column lies in the
four `x` lanes the column owns. -/
theorem phaseOffset_x_window (bIn bOut : Bool) (k : Fin 26) :
    0 ≤ (phaseOffset bIn bOut k).1 ∧ (phaseOffset bIn bOut k).1 ≤ 3 := by
  fin_cases k <;> simp [phaseOffset, columnOffsets]

/-- **The plane window, in offset form.** Every phase of a column lies in the
sweep plane, the rail plane below it, or the bump plane below that. -/
theorem phaseOffset_y_window (bIn bOut : Bool) (k : Fin 26) :
    -2 ≤ (phaseOffset bIn bOut k).2.1 ∧ (phaseOffset bIn bOut k).2.1 ≤ 0 := by
  fin_cases k <;> simp [phaseOffset, columnOffsets]

/-! ### Corner lemmas

Four private lemmas naming the micro-height of the phases that sit in each of
the two corners a diagonal displacement can reach, together with the fact that a
bit sign is a unit. Their role is uniform and described here, so they carry no
individual docstrings. -/

private theorem signOf_eq_one_or_neg_one (b : Bool) :
    signOf b = 1 ∨ signOf b = -1 := by
  cases b <;> simp

private theorem phaseOffset_corner_east_deep (bIn bOut : Bool) (k : Fin 26)
    (hx : (phaseOffset bIn bOut k).1 = 3)
    (hy : (phaseOffset bIn bOut k).2.1 = -2) :
    (phaseOffset bIn bOut k).2.2 = 2 * signOf bOut := by
  fin_cases k <;> simp_all [phaseOffset, columnOffsets]

private theorem phaseOffset_corner_west_shallow (bIn bOut : Bool) (k : Fin 26)
    (hx : (phaseOffset bIn bOut k).1 = 0)
    (hy : (phaseOffset bIn bOut k).2.1 = 0) :
    (phaseOffset bIn bOut k).2.2 = 0 ∨
      (phaseOffset bIn bOut k).2.2 = -signOf bIn := by
  fin_cases k <;> simp_all [phaseOffset, columnOffsets]

private theorem phaseOffset_corner_west_deep (bIn bOut : Bool) (k : Fin 26)
    (hx : (phaseOffset bIn bOut k).1 = 0)
    (hy : (phaseOffset bIn bOut k).2.1 = -2) :
    (phaseOffset bIn bOut k).2.2 = 3 * signOf bOut ∨
      (phaseOffset bIn bOut k).2.2 = 2 * signOf bOut ∨
      (phaseOffset bIn bOut k).2.2 = signOf bOut := by
  fin_cases k <;> simp_all [phaseOffset, columnOffsets]

private theorem phaseOffset_corner_east_shallow (bIn bOut : Bool) (k : Fin 26)
    (hx : (phaseOffset bIn bOut k).1 = 3)
    (hy : (phaseOffset bIn bOut k).2.1 = 0) :
    (phaseOffset bIn bOut k).2.2 = 0 := by
  fin_cases k <;> simp_all [phaseOffset, columnOffsets]

/-- Contact across a south-east diagonal displacement, reduced to offsets in the
frame of the north-west column. -/
theorem diagonal_contact_reduce (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    Tile.Geometry.Adjacent (columnCell i r bIn bOut a)
        (columnCell (i + 1) (r + 1) bIn' bOut' b) ↔
      OffContact (phaseOffset bIn bOut a)
        ((phaseOffset bIn' bOut' b).1 + 4,
         (phaseOffset bIn' bOut' b).2.1 - 2,
         (phaseOffset bIn' bOut' b).2.2) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    placeOffset_succ_column, placeOffset_succ_row, sameColumn_adjacent_iff]
  exact offsetAdjacent_iff _ _

/-- Contact across a south-west diagonal displacement, reduced to offsets in the
frame of the north-west column. -/
theorem antidiagonal_contact_reduce (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    Tile.Geometry.Adjacent (columnCell (i + 1) r bIn bOut a)
        (columnCell i (r + 1) bIn' bOut' b) ↔
      OffContact (eastShift (phaseOffset bIn bOut a))
        (inwardShift (phaseOffset bIn' bOut' b)) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    placeOffset_succ_column, placeOffset_succ_row, sameColumn_adjacent_iff]
  exact offsetAdjacent_iff _ _

/-- **No contact on the south-east diagonal.** For *arbitrary* phases and
*arbitrary* independent bits, a cell of column `i` in row `r` is never
grid-adjacent to a cell of column `i + 1` in row `r + 1`.

The bits are independent here because a diagonal pair shares no handoff: the
next row's bit at the next column is written by a different column. The proof
does not depend on them, which is why the statement may quantify freely. -/
theorem diagonal_no_contact (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    ¬ Tile.Geometry.Adjacent (columnCell i r bIn bOut a)
        (columnCell (i + 1) (r + 1) bIn' bOut' b) := by
  rw [diagonal_contact_reduce]
  intro h
  simp only [OffContact] at h
  have hxa := phaseOffset_x_window bIn bOut a
  have hxb := phaseOffset_x_window bIn' bOut' b
  have hya := phaseOffset_y_window bIn bOut a
  have hyb := phaseOffset_y_window bIn' bOut' b
  have hx3 : (phaseOffset bIn bOut a).1 = 3 := by omega
  have hy2 : (phaseOffset bIn bOut a).2.1 = -2 := by omega
  have hx0 : (phaseOffset bIn' bOut' b).1 = 0 := by omega
  have hy0 : (phaseOffset bIn' bOut' b).2.1 = 0 := by omega
  have hza := phaseOffset_corner_east_deep bIn bOut a hx3 hy2
  have hzb := phaseOffset_corner_west_shallow bIn' bOut' b hx0 hy0
  have hsa := signOf_eq_one_or_neg_one bOut
  have hsb := signOf_eq_one_or_neg_one bIn'
  omega

/-- **No contact on the south-west diagonal.** The mirror statement: a cell of
column `i + 1` in row `r` is never grid-adjacent to a cell of column `i` in row
`r + 1`, for arbitrary phases and arbitrary independent bits. -/
theorem antidiagonal_no_contact (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    ¬ Tile.Geometry.Adjacent (columnCell (i + 1) r bIn bOut a)
        (columnCell i (r + 1) bIn' bOut' b) := by
  rw [antidiagonal_contact_reduce]
  intro h
  simp only [OffContact, eastShift, inwardShift] at h
  have hxa := phaseOffset_x_window bIn bOut a
  have hxb := phaseOffset_x_window bIn' bOut' b
  have hya := phaseOffset_y_window bIn bOut a
  have hyb := phaseOffset_y_window bIn' bOut' b
  have hx0 : (phaseOffset bIn bOut a).1 = 0 := by omega
  have hy2 : (phaseOffset bIn bOut a).2.1 = -2 := by omega
  have hx3 : (phaseOffset bIn' bOut' b).1 = 3 := by omega
  have hy0 : (phaseOffset bIn' bOut' b).2.1 = 0 := by omega
  have hza := phaseOffset_corner_west_deep bIn bOut a hx0 hy2
  have hzb := phaseOffset_corner_east_shallow bIn' bOut' b hx3 hy0
  have hsa := signOf_eq_one_or_neg_one bOut
  omega

/-- **Diagonally displaced columns share no cell.** The companion distinctness
statement: a south-east diagonal displacement is separated in the lane
coordinate alone, so no phase of one column is any phase of the other. -/
theorem diagonal_ne (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    columnCell i r bIn bOut a ≠ columnCell (i + 1) (r + 1) bIn' bOut' b := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    placeOffset_succ_column, placeOffset_succ_row]
  intro h
  have heq := (sameColumn_eq_iff i r _ _).mp h
  simp only [Prod.ext_iff] at heq
  have hxa := phaseOffset_x_window bIn bOut a
  have hxb := phaseOffset_x_window bIn' bOut' b
  omega

/-- **Antidiagonally displaced columns share no cell.** The mirror of
`diagonal_ne`: for *arbitrary* phases and *arbitrary* independent bits, no phase
of column `i + 1` in row `r` is any phase of column `i` in row `r + 1`. A
south-west displacement is likewise separated in the lane coordinate alone, the
eastern column's lanes lying strictly east of the western column's. -/
theorem antidiagonal_ne (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    columnCell (i + 1) r bIn bOut a ≠ columnCell i (r + 1) bIn' bOut' b := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    placeOffset_succ_column, placeOffset_succ_row]
  intro h
  have heq := (sameColumn_eq_iff i r _ _).mp h
  simp only [Prod.ext_iff] at heq
  have hxa := phaseOffset_x_window bIn bOut a
  have hxb := phaseOffset_x_window bIn' bOut' b
  omega


end Classifier
end CounterProbe
end Gadgets
end Tile
