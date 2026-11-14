/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Incidence

@[expose] public section


/-!
# Reducing contact classification to a fixed finite offset problem

The contact ledgers of the counter are stated for arbitrary columns `i` and
rows `r`, but they must not *depend* on `i` and `r`. This module proves that
they do not: placement at a column and row is a lattice **translation**, and
grid adjacency is exactly translation-invariant, so every same-column,
adjacent-column and consecutive-row contact question is equivalent to the same
question about the fixed twenty-six-entry offset table of `Incidence.lean`.

This is the **core** of the classifier: the placement-invariance reductions, the
arithmetic contact kernel, and the phase-offset interface. The four exhaustive
phase ledgers built on it live in one module each, and
`CounterProbe/Classifier.lean` is the facade that gathers them.

**Certified reimplementation, not a transcription.** No coordinate table for
the counter appears in Meunier et al. §4.2.3 or its delegated references. No
paper erratum is claimed.

## Why this layer exists

Without it, the classifier would be an unbounded family of statements — one per
`(i, r)` — and each would have to redo the same arithmetic. With it there is
one finite problem, and the parametric content is discharged once and for all
by `Tile.Geometry.Adjacent.translate_iff`.

Three shifts cover the three coupled cases, and each is a *pure offset*
adjustment:

| case | reduction |
| --- | --- |
| same column | offsets compared unchanged |
| next column, same row | the second offset's `dx` is shifted by `+4` |
| next row, same column | the second offset's `dy` is shifted by `-2` |

The `+4` is the column pitch and the `-2` is the two planes a logical counter
row occupies; both are read off `columnBase` and `sweepPlane`, not assumed. A
diagonal displacement is the composite of the last two and is handled in the
diagonal module.

## Direction is preserved, not merely existence

A port audit needs the *oriented* statement, so each reduction is proved in
oriented form first: the direction witnessing a contact between placed cells is
literally the same `Direction 3` that witnesses it between offsets. Uniqueness
of that direction is then supplied by the existing
`Tile.Geometry.Adjacent.existsUnique_direction`; no duplicate uniqueness lemma
is introduced here.

## The arithmetic kernel

Section 5 proves `offsetAdjacent_iff`: contact between two offsets holds
exactly when one coordinate differs by one and the other two agree. Both
directions are proved; the reverse direction exhibits the witnessing direction
explicitly in each of the six sign-and-axis cases.

This is an **arithmetic kernel**, not by itself a classifier of the counter's
phases: it decides one pair of offsets once they are given. Instantiating it at
a listed phase pair proves that pair is a contact — soundness — and says
nothing about the pairs not listed. Completeness over arbitrary phases is what
the four ledger modules add.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Classifier

open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence

variable (i r : ℕ)

/-! ## 1. Placement is a translation -/

/-- The lattice vector that carries the offset frame of column `i`, row `r`
onto absolute coordinates. -/
def frameShift : Tile.Geometry.Position 3 :=
  pt (columnBase i) (sweepPlane r) 0

/-- The offset triple, read as a lattice point in the offset frame. -/
def offsetPoint (t : ℤ × ℤ × ℤ) : Tile.Geometry.Position 3 :=
  pt t.1 t.2.1 t.2.2

/-- **Placement is exactly translation by the frame shift.** This is the single
fact the whole module rests on. -/
theorem placeOffset_eq_translate (t : ℤ × ℤ × ℤ) :
    placeOffset i r t =
      Tile.Geometry.Position.translate (frameShift i r) (offsetPoint t) := by
  funext k
  fin_cases k <;>
    simp [placeOffset, frameShift, offsetPoint, pt,
      Tile.Geometry.Position.translate]

/-! ## 2. The three reductions, oriented and unoriented -/

/-- **Same column, oriented.** A direction witnesses a contact between two
placed cells of one column exactly when it witnesses the corresponding contact
between their offsets. -/
theorem oriented_sameColumn_iff (t u : ℤ × ℤ × ℤ)
    (e : Tile.Geometry.Direction 3) :
    placeOffset i r u =
        Tile.Geometry.Position.translate e.step (placeOffset i r t) ↔
      offsetPoint u =
        Tile.Geometry.Position.translate e.step (offsetPoint t) := by
  rw [placeOffset_eq_translate, placeOffset_eq_translate,
    Tile.Geometry.Position.translate_commute]
  constructor
  · intro h
    exact Tile.Geometry.Position.translate_injective (frameShift i r) h
  · intro h
    exact congrArg (Tile.Geometry.Position.translate (frameShift i r)) h

/-- **Same column, unoriented.** Contact between two cells of one column is a
property of their offsets alone: it does not depend on `i` or `r`. -/
theorem sameColumn_adjacent_iff (t u : ℤ × ℤ × ℤ) :
    Tile.Geometry.Adjacent (placeOffset i r t) (placeOffset i r u) ↔
      Tile.Geometry.Adjacent (offsetPoint t) (offsetPoint u) := by
  rw [placeOffset_eq_translate, placeOffset_eq_translate]
  exact Tile.Geometry.Adjacent.translate_iff _ _ _

/-- Placing an offset one column to the east is placing the `+4`-shifted offset
in the original frame. The `4` is the column pitch, read off `columnBase`. -/
theorem placeOffset_succ_column (t : ℤ × ℤ × ℤ) :
    placeOffset (i + 1) r t = placeOffset i r (t.1 + 4, t.2.1, t.2.2) := by
  funext k
  fin_cases k <;>
    simp [placeOffset, pt, columnBase]
  all_goals ring

/-- **Adjacent columns, oriented.** The same direction witnesses the placed
contact and the `+4`-shifted offset contact. -/
theorem oriented_adjacentColumn_iff (t u : ℤ × ℤ × ℤ)
    (e : Tile.Geometry.Direction 3) :
    placeOffset (i + 1) r u =
        Tile.Geometry.Position.translate e.step (placeOffset i r t) ↔
      offsetPoint (u.1 + 4, u.2.1, u.2.2) =
        Tile.Geometry.Position.translate e.step (offsetPoint t) := by
  rw [placeOffset_succ_column]
  exact oriented_sameColumn_iff i r t _ e

/-- **Adjacent columns.** A contact between column `i` and column `i + 1` of
the same row is a contact between the first offset and the `+4`-shifted second
offset — again independent of `i` and `r`. Derived from the oriented form. -/
theorem adjacentColumn_adjacent_iff (t u : ℤ × ℤ × ℤ) :
    Tile.Geometry.Adjacent (placeOffset i r t) (placeOffset (i + 1) r u) ↔
      Tile.Geometry.Adjacent (offsetPoint t)
        (offsetPoint (u.1 + 4, u.2.1, u.2.2)) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (oriented_adjacentColumn_iff i r t u e).mp he⟩
  · rintro ⟨e, he⟩
    exact ⟨e, (oriented_adjacentColumn_iff i r t u e).mpr he⟩

/-- Placing an offset one row inward is placing the `-2`-shifted offset in the
original frame. The `2` is the number of planes a logical counter row occupies,
read off `sweepPlane`. -/
theorem placeOffset_succ_row (t : ℤ × ℤ × ℤ) :
    placeOffset i (r + 1) t = placeOffset i r (t.1, t.2.1 - 2, t.2.2) := by
  funext k
  fin_cases k <;>
    simp [placeOffset, pt, sweepPlane]
  all_goals ring

/-- **Consecutive rows, oriented.** The same direction witnesses the placed
contact and the `-2`-shifted offset contact. -/
theorem oriented_consecutiveRow_iff (t u : ℤ × ℤ × ℤ)
    (e : Tile.Geometry.Direction 3) :
    placeOffset i (r + 1) u =
        Tile.Geometry.Position.translate e.step (placeOffset i r t) ↔
      offsetPoint (u.1, u.2.1 - 2, u.2.2) =
        Tile.Geometry.Position.translate e.step (offsetPoint t) := by
  rw [placeOffset_succ_row]
  exact oriented_sameColumn_iff i r t _ e

/-- **Consecutive rows.** A contact between row `r` and row `r + 1` of the same
column is a contact between the first offset and the `-2`-shifted second
offset. This is the case in which the two rows genuinely share a plane.
Derived from the oriented form. -/
theorem consecutiveRow_adjacent_iff (t u : ℤ × ℤ × ℤ) :
    Tile.Geometry.Adjacent (placeOffset i r t) (placeOffset i (r + 1) u) ↔
      Tile.Geometry.Adjacent (offsetPoint t)
        (offsetPoint (u.1, u.2.1 - 2, u.2.2)) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, (oriented_consecutiveRow_iff i r t u e).mp he⟩
  · rintro ⟨e, he⟩
    exact ⟨e, (oriented_consecutiveRow_iff i r t u e).mpr he⟩

/-! ## 3. Equality reduces the same way

Equality classification is the companion of contact classification, and it
reduces by the same translation. -/

/-- **Same column, equality.** Two placed cells of one column coincide exactly
when their offsets do. -/
theorem sameColumn_eq_iff (t u : ℤ × ℤ × ℤ) :
    placeOffset i r t = placeOffset i r u ↔ t = u := by
  constructor
  · exact fun h => placeOffset_injective i r h
  · rintro rfl; rfl

/-- **Adjacent columns, equality.** Column `i` and column `i + 1` share a cell
exactly when the offsets differ by the pitch. -/
theorem adjacentColumn_eq_iff (t u : ℤ × ℤ × ℤ) :
    placeOffset i r t = placeOffset (i + 1) r u ↔
      t = (u.1 + 4, u.2.1, u.2.2) := by
  rw [placeOffset_succ_column]
  exact sameColumn_eq_iff i r t _

/-- **Consecutive rows, equality.** Row `r` and row `r + 1` share a cell
exactly when the offsets differ by the two-plane row step. -/
theorem consecutiveRow_eq_iff (t u : ℤ × ℤ × ℤ) :
    placeOffset i r t = placeOffset i (r + 1) u ↔
      t = (u.1, u.2.1 - 2, u.2.2) := by
  rw [placeOffset_succ_row]
  exact sameColumn_eq_iff i r t _

/-! ## 4. Uniqueness of the witnessing direction

Supplied by the existing library theorem
`Tile.Geometry.Adjacent.existsUnique_direction`, which already applies verbatim
to placed cells; no local alias and no duplicate uniqueness lemma is
introduced. What this section adds is the transport in the other direction:
having classified a contact in the offset frame, one may carry the *same*
direction back to the placed cells. -/

/-- A direction witnessing the offset contact witnesses the placed contact with
the same direction: classification may be carried out entirely in the offset
frame and then transported, with the direction unchanged.

This transports one given witness; it asserts no uniqueness of its own.
Uniqueness of the witnessing direction is separately supplied by
`Tile.Geometry.Adjacent.existsUnique_direction`, which applies verbatim to
placed cells. -/
theorem direction_transfer {t u : ℤ × ℤ × ℤ}
    {e : Tile.Geometry.Direction 3}
    (h : offsetPoint u =
      Tile.Geometry.Position.translate e.step (offsetPoint t)) :
    placeOffset i r u =
      Tile.Geometry.Position.translate e.step (placeOffset i r t) :=
  (oriented_sameColumn_iff i r t u e).mpr h

/-! ## 5. The arithmetic contact kernel on offsets

Contact between two *given* offsets, characterised arithmetically in both
directions, with every case naming its direction. This is the kernel the four
ledger modules are built on; on its own it decides a pair once the pair is
supplied, and is not a classification of the counter's phases. -/

/-- **The arithmetic contact relation on offset triples.** Two offsets are in
contact exactly when one coordinate differs by one and the other two agree.

There are exactly **three** alternatives, one per axis: `x`, then `y`, then
`z`. The two-sided choice inside an alternative is the sign of the step, not a
fourth axis; in particular the `y` alternative occurs once, so the relation is
not a four-way disjunction. Written as an explicit disjunction rather than an
`L1`-norm equation so that instantiating it at two concrete offsets is a linear
arithmetic step, not a decision procedure. -/
def OffContact (t u : ℤ × ℤ × ℤ) : Prop :=
  ((u.1 = t.1 + 1 ∨ u.1 = t.1 - 1) ∧ u.2.1 = t.2.1 ∧ u.2.2 = t.2.2) ∨
  (u.1 = t.1 ∧ (u.2.1 = t.2.1 + 1 ∨ u.2.1 = t.2.1 - 1) ∧ u.2.2 = t.2.2) ∨
  (u.1 = t.1 ∧ u.2.1 = t.2.1 ∧ (u.2.2 = t.2.2 + 1 ∨ u.2.2 = t.2.2 - 1))

/-- **The exact contact relation.** Grid adjacency between two offsets read as
lattice points is exactly `OffContact`. Both directions are proved; the reverse
direction exhibits the witnessing direction explicitly in each of the six
sign-and-axis cases. -/
theorem offsetAdjacent_iff (t u : ℤ × ℤ × ℤ) :
    Tile.Geometry.Adjacent (offsetPoint t) (offsetPoint u) ↔ OffContact t u := by
  simp only [OffContact]
  constructor
  · rintro ⟨e, he⟩
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    simp only [offsetPoint, Layout.pt_zero, Layout.pt_one, Layout.pt_two,
      Tile.Geometry.Position.translate_apply] at h0 h1 h2
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient] at h0 h1 h2 <;> omega
  · -- the three disjuncts move `x`, `y`, `z` respectively; the binder marked
    -- `d` is the disjunction in each, the other two are equalities
    rintro (⟨hxd, hy, hz⟩ | ⟨hx, hyd, hz⟩ | ⟨hx, hy, hzd⟩)
    · rcases hxd with hx | hx
      · exact ⟨⟨0, .positive⟩, by
          funext k; fin_cases k <;>
            simp [offsetPoint, pt, Tile.Geometry.Position.translate,
              Tile.Geometry.Direction.step,
              Tile.Geometry.AxisSign.coefficient] <;> omega⟩
      · exact ⟨⟨0, .negative⟩, by
          funext k; fin_cases k <;>
            simp [offsetPoint, pt, Tile.Geometry.Position.translate,
              Tile.Geometry.Direction.step,
              Tile.Geometry.AxisSign.coefficient] <;> omega⟩
    · rcases hyd with hy | hy
      · exact ⟨⟨1, .positive⟩, by
          funext k; fin_cases k <;>
            simp [offsetPoint, pt, Tile.Geometry.Position.translate,
              Tile.Geometry.Direction.step,
              Tile.Geometry.AxisSign.coefficient] <;> omega⟩
      · exact ⟨⟨1, .negative⟩, by
          funext k; fin_cases k <;>
            simp [offsetPoint, pt, Tile.Geometry.Position.translate,
              Tile.Geometry.Direction.step,
              Tile.Geometry.AxisSign.coefficient] <;> omega⟩
    · rcases hzd with hz | hz
      · exact ⟨⟨2, .positive⟩, by
          funext k; fin_cases k <;>
            simp [offsetPoint, pt, Tile.Geometry.Position.translate,
              Tile.Geometry.Direction.step,
              Tile.Geometry.AxisSign.coefficient] <;> omega⟩
      · exact ⟨⟨2, .negative⟩, by
          funext k; fin_cases k <;>
            simp [offsetPoint, pt, Tile.Geometry.Position.translate,
              Tile.Geometry.Direction.step,
              Tile.Geometry.AxisSign.coefficient] <;> omega⟩

/-! ## 6. The phase interface used by the ledgers

The ledgers quantify over *phase indices*, so the classifier needs the offset of
a phase as a function of the phase, obtained by indexing the generated table of
`Incidence.lean` rather than by writing a second table. Placement into a column
and row is then the translation of section 1, and the three coupling shifts of
section 2 become three fixed offset displacements. -/

/-- A column's offset table has twenty-six entries, one per phase. -/
theorem length_columnOffsets (bIn bOut : Bool) :
    (columnOffsets bIn bOut).length = 26 := by
  cases bIn <;> cases bOut <;> rfl

/-- **The offset of a phase.** A lookup into the generated offset table, not a
second definition of the coordinates, so no entry can drift away from the route
that `Geometry.lean` generates. -/
def phaseOffset (bIn bOut : Bool) (k : Fin 26) : ℤ × ℤ × ℤ :=
  (columnOffsets bIn bOut)[(k : ℕ)]'(by rw [length_columnOffsets]; exact k.isLt)

/-- Every generated cell is its phase offset placed at the column and row: the
bridge between the phase interface of `Incidence.lean` and this offset frame. -/
theorem columnCell_eq_placeOffset (bIn bOut : Bool) (k : Fin 26) :
    columnCell i r bIn bOut k = placeOffset i r (phaseOffset bIn bOut k) := by
  simp [columnCell, phaseOffset, columnPath_eq_map]

/-- The offset of a cell of the next column east, read in the current column's
frame: the column pitch `4` added to the lane. -/
def eastShift (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.1 + 4, t.2.1, t.2.2)

/-- The offset of a cell of the next counter row, read in the current row's
frame: the two planes a logical row occupies, subtracted from the plane. -/
def inwardShift (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.1, t.2.1 - 2, t.2.2)

/-- Contact between two cells of one column, reduced to their offsets. -/
theorem sameColumn_contact_reduce (bIn bOut : Bool) (a b : Fin 26) :
    Tile.Geometry.Adjacent (columnCell i r bIn bOut a) (columnCell i r bIn bOut b) ↔
      OffContact (phaseOffset bIn bOut a) (phaseOffset bIn bOut b) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    sameColumn_adjacent_iff]
  exact offsetAdjacent_iff _ _

/-- Contact between a cell of column `i` and a cell of column `i + 1` in the
same row, reduced to their offsets with the east shift applied. -/
theorem adjacentColumn_contact_reduce (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    Tile.Geometry.Adjacent (columnCell i r bIn bOut a)
        (columnCell (i + 1) r bIn' bOut' b) ↔
      OffContact (phaseOffset bIn bOut a) (eastShift (phaseOffset bIn' bOut' b)) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    adjacentColumn_adjacent_iff]
  exact offsetAdjacent_iff _ _

/-- Contact between a cell of row `r` and a cell of row `r + 1` in the same
column, reduced to their offsets with the inward shift applied. The next row's
input bit is the bit this row wrote, which is the semantic row handoff; without
it the two rows would genuinely collide. -/
theorem consecutiveRow_contact_reduce (bIn bOut bOut' : Bool) (a b : Fin 26) :
    Tile.Geometry.Adjacent (columnCell i r bIn bOut a)
        (columnCell i (r + 1) bOut bOut' b) ↔
      OffContact (phaseOffset bIn bOut a) (inwardShift (phaseOffset bOut bOut' b)) := by
  rw [columnCell_eq_placeOffset, columnCell_eq_placeOffset,
    consecutiveRow_adjacent_iff]
  exact offsetAdjacent_iff _ _


end Classifier
end CounterProbe
end Gadgets
end Tile
