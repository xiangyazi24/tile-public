/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierCore

@[expose] public section


/-!
# The coupled consecutive-row contact ledger

The third of the four exhaustive phase ledgers, and the only one whose two
columns genuinely share a lattice plane: row `r` writes its bumps in the plane
that row `r + 1` reads and works in. This is where the micro-z band rule of
`Geometry.lean` earns its keep.

The two rows are **coupled** by the semantic row handoff — the next row's input
bit at this logical bit is the bit this row wrote there — and the statement
builds that in rather than quantifying over an independent next input. The
coupling is load-bearing, not cosmetic: without it the two rows genuinely
collide, so no theorem here may be read as covering independent signs.

All six hundred and seventy-six ordered phase pairs are decided.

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

/-! ## The coupled consecutive-row ledger

The third exhaustive statement, and the only one whose two columns genuinely
share a plane. Row `r` writes its bumps in the plane that row `r + 1` reads and
works in, so this is where the micro-z band rule of `Geometry.lean` earns its
keep.

The two rows are **coupled**: the input bit of row `r + 1` at this logical bit
is the bit row `r` wrote there. That is the semantic row handoff, and the
statement builds it in by naming the same `bOut` in both cells rather than
quantifying over an independent next input. The coupling is not cosmetic —
dropping it produces genuine coordinate collisions — so no theorem here may be
read as covering independent signs.

Each slice splits the shared bit `bOut` and the next row's written bit `bOut'`.
The bit read by row `r` enters only at phases `1` and `2`, which lie in row
`r`'s own sweep plane, two planes away from anything the next row occupies, so
those cases are refuted by the plane arithmetic alone. -/

/-- **The coupled consecutive-row contact ledger.** Between row `r` and row
`r + 1` of one column, under the row handoff, the six unconditional pairs

`5–4`, `13–0`, `15–0`, `16–3`, `18–3`, `24–25`,

together with `9–8`, `13–14`, `18–17`, `20–7` and `21–22`, which occur exactly
when the next row's written bit equals the shared bit.

`13–0` and `15–0` are the two occupancy selectors the counter depends on: the
written bump blocks one `z` door of the hub that reads it, and the guard blocks
that hub's outward end-of-word door. -/
def ConsecutiveRowLedger (bOut bOut' : Bool) (a b : Fin 26) : Prop :=
  ((a : ℕ) = 5 ∧ (b : ℕ) = 4) ∨ ((a : ℕ) = 13 ∧ (b : ℕ) = 0) ∨
  ((a : ℕ) = 15 ∧ (b : ℕ) = 0) ∨ ((a : ℕ) = 16 ∧ (b : ℕ) = 3) ∨
  ((a : ℕ) = 18 ∧ (b : ℕ) = 3) ∨ ((a : ℕ) = 24 ∧ (b : ℕ) = 25) ∨
  ((a : ℕ) = 9 ∧ (b : ℕ) = 8 ∧ bOut' = bOut) ∨
  ((a : ℕ) = 13 ∧ (b : ℕ) = 14 ∧ bOut' = bOut) ∨
  ((a : ℕ) = 18 ∧ (b : ℕ) = 17 ∧ bOut' = bOut) ∨
  ((a : ℕ) = 20 ∧ (b : ℕ) = 7 ∧ bOut' = bOut) ∨
  ((a : ℕ) = 21 ∧ (b : ℕ) = 22 ∧ bOut' = bOut)

/-! ### Consecutive-row slices

One private lemma per phase of the earlier row, each deciding all twenty-six
phases of the next row. Their role is uniform and described here, so they carry
no individual docstrings; only the assembly is public. -/

private theorem consecutiveRow_slice0 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 0) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice1 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 1) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice2 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 2) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice3 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 3) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice4 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 4) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice5 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 5) (inwardShift (phaseOffset bOut bOut' b)) ↔
      (b : ℕ) = 4 := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice6 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 6) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice7 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 7) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice8 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 8) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice9 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 9) (inwardShift (phaseOffset bOut bOut' b)) ↔
      ((b : ℕ) = 8 ∧ bOut' = bOut) := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice10 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 10) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice11 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 11) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice12 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 12) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice13 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 13) (inwardShift (phaseOffset bOut bOut' b)) ↔
      ((b : ℕ) = 0 ∨ ((b : ℕ) = 14 ∧ bOut' = bOut)) := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice14 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 14) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice15 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 15) (inwardShift (phaseOffset bOut bOut' b)) ↔
      (b : ℕ) = 0 := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice16 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 16) (inwardShift (phaseOffset bOut bOut' b)) ↔
      (b : ℕ) = 3 := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice17 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 17) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice18 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 18) (inwardShift (phaseOffset bOut bOut' b)) ↔
      ((b : ℕ) = 3 ∨ ((b : ℕ) = 17 ∧ bOut' = bOut)) := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice19 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 19) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice20 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 20) (inwardShift (phaseOffset bOut bOut' b)) ↔
      ((b : ℕ) = 7 ∧ bOut' = bOut) := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice21 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 21) (inwardShift (phaseOffset bOut bOut' b)) ↔
      ((b : ℕ) = 22 ∧ bOut' = bOut) := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice22 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 22) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice23 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 23) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice24 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 24) (inwardShift (phaseOffset bOut bOut' b)) ↔
      (b : ℕ) = 25 := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

private theorem consecutiveRow_slice25 (bIn bOut bOut' : Bool) (b : Fin 26) :
    OffContact (phaseOffset bIn bOut 25) (inwardShift (phaseOffset bOut bOut' b)) ↔
      False := by
  cases bOut <;> cases bOut' <;> fin_cases b <;>
    simp [OffContact, inwardShift, phaseOffset, columnOffsets]

/-- **The exhaustive coupled consecutive-row contact classifier.** For
*arbitrary* phases `a` of row `r` and `b` of row `r + 1` in one column, under
the row handoff that the next row reads the bit this row wrote, the two cells
are grid-adjacent exactly when the pair is on the audited ledger.

This is the completeness statement for the shared plane. Together with the
band rule it shows that two consecutive sweeps meet only at the eleven listed
places, of which exactly two are the occupancy selectors the construction
needs. -/
theorem consecutiveRow_contact_iff (bIn bOut bOut' : Bool) (a b : Fin 26) :
    Tile.Geometry.Adjacent (columnCell i r bIn bOut a)
        (columnCell i (r + 1) bOut bOut' b) ↔
      ConsecutiveRowLedger bOut bOut' a b := by
  rw [consecutiveRow_contact_reduce]
  fin_cases a
  · exact (consecutiveRow_slice0 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice1 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice2 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice3 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice4 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice5 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice6 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice7 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice8 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice9 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice10 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice11 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice12 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice13 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice14 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice15 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice16 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice17 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice18 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice19 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice20 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice21 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice22 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice23 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice24 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])
  · exact (consecutiveRow_slice25 bIn bOut bOut' b).trans
      (by simp [ConsecutiveRowLedger])


end Classifier
end CounterProbe
end Gadgets
end Tile
