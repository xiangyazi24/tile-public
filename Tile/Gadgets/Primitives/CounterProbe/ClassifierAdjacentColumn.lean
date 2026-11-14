/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierCore

@[expose] public section


/-!
# The adjacent-column contact ledger

The second of the four exhaustive phase ledgers. It decides grid adjacency
between a phase of column `i` and a phase of column `i + 1` in **one row**, for
arbitrary phases and arbitrary independent bits in the two columns.

There is no ordering hypothesis here, because the two phases live in different
columns: all six hundred and seventy-six ordered phase pairs are decided. The
bits are independent because a row holds an arbitrary word, so the theorem may
not assume any relation between what the two columns read or wrote.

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

/-! ## The adjacent-column ledger

The second exhaustive statement. Here the two phases live in **different**
columns of the same row, so there is no ordering hypothesis: all six hundred
and seventy-six ordered phase pairs are decided.

The bits of the two columns are independent — a row is an arbitrary word, and
this theorem must not assume otherwise — so the statement quantifies over all
four bits. Only the two written bits appear in the ledger, because the two
conditional contacts are cells at the written sign of each column; the bits
*read* by the two columns cannot produce a contact at all.

Each slice splits only the two written bits: the bit read enters an offset
solely at phases `1` and `2`, whose lanes are too far west to reach the next
column, so those cases are already refuted by the lane arithmetic. -/

/-- **The adjacent-column contact ledger.** Between column `i` and column
`i + 1` of one row, the exit-to-hub handoff `25–0`, the unconditional
guard contact `24–15`, and the two contacts `21–12` and `23–14`, which occur
exactly when the two columns wrote the same bit.

`25–0` is the intended positive route edge; the other three are contacts whose
facing ports the tile layer must leave nonbinding. -/
def AdjacentColumnLedger (bOut bOut' : Bool) (a b : Fin 26) : Prop :=
  ((a : ℕ) = 25 ∧ (b : ℕ) = 0) ∨ ((a : ℕ) = 24 ∧ (b : ℕ) = 15) ∨
  ((a : ℕ) = 21 ∧ (b : ℕ) = 12 ∧ bOut = bOut') ∨
  ((a : ℕ) = 23 ∧ (b : ℕ) = 14 ∧ bOut = bOut')

/-! ### Adjacent-column slices

One private lemma per phase of the western column, each deciding all twenty-six
phases of the eastern column. Their role is uniform and described here, so they
carry no individual docstrings; only the assembly is public. -/

private theorem adjacentColumn_slice0 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 0) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice1 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 1) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice2 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 2) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice3 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 3) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice4 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 4) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice5 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 5) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice6 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 6) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice7 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 7) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice8 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 8) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice9 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 9) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice10 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 10) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice11 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 11) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice12 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 12) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice13 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 13) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice14 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 14) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice15 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 15) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice16 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 16) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice17 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 17) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice18 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 18) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice19 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 19) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice20 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 20) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice21 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 21) (eastShift (phaseOffset bIn' bOut' b)) ↔
      ((b : ℕ) = 12 ∧ bOut = bOut') := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice22 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 22) (eastShift (phaseOffset bIn' bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice23 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 23) (eastShift (phaseOffset bIn' bOut' b)) ↔
      ((b : ℕ) = 14 ∧ bOut = bOut') := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice24 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 24) (eastShift (phaseOffset bIn' bOut' b)) ↔
      (b : ℕ) = 15 := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets]

private theorem adjacentColumn_slice25 (bIn bOut bIn' bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 25) (eastShift (phaseOffset bIn' bOut' b)) ↔
      (b : ℕ) = 0 := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, eastShift, phaseOffset, columnOffsets, signOf_ne_zero]

/-- **The exhaustive adjacent-column contact classifier.** For *arbitrary*
phases `a` of column `i` and `b` of column `i + 1` in one row, and for
arbitrary bits in both columns, the two cells are grid-adjacent exactly when
the pair is on the audited ledger.

Completeness over all six hundred and seventy-six ordered pairs is the point:
whatever word the row holds, two adjacent columns touch only at the handoff and
among the three listed contacts, and each of those occurs precisely when its
ledger condition holds — `24–15` always, `21–12` and `23–14` exactly when the
two columns wrote the same bit. -/
theorem adjacentColumn_contact_iff (bIn bOut bIn' bOut' : Bool) (a b : Fin 26) :
    Tile.Geometry.Adjacent (columnCell i r bIn bOut a)
        (columnCell (i + 1) r bIn' bOut' b) ↔
      AdjacentColumnLedger bOut bOut' a b := by
  rw [adjacentColumn_contact_reduce]
  fin_cases a
  · exact (adjacentColumn_slice0 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice1 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice2 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice3 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice4 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice5 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice6 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice7 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice8 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice9 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice10 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice11 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice12 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice13 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice14 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice15 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice16 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice17 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice18 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice19 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice20 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice21 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice22 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice23 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice24 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])
  · exact (adjacentColumn_slice25 bIn bOut bIn' bOut' b).trans
      (by simp [AdjacentColumnLedger])


end Classifier
end CounterProbe
end Gadgets
end Tile
