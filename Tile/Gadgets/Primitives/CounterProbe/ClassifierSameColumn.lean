/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.ClassifierCore

@[expose] public section


/-!
# The same-column contact ledger

The first of the four exhaustive phase ledgers of the counter column. It decides
grid adjacency between two phases of **one** generated column, for arbitrary
phases under the ordered nonconsecutive hypothesis `a + 1 < b`.

Completeness is the point. A soundness lemma for each listed pair would leave
open the possibility of an unlisted contact, and at temperature one an unlisted
contact is exactly how a schedule could skip part of the route. Because the
statement is an `iff` quantified over all phase pairs, sealing the listed pairs
seals all of them.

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

/-! ## The same-column ledger

The first of the four exhaustive statements. It quantifies over **arbitrary**
phases `a b : Fin 26` under the ordered nonconsecutive hypothesis
`a + 1 < b`, and its right-hand side is the audited ledger. Because the
statement is an `iff` over all phase pairs it certifies completeness: no
unlisted contact exists, so no schedule can find an unaudited shortcut.

Consecutive phases `b = a + 1` are excluded because they are the route's own
edges, which are already classified by `Geometry.columnPath_isChain`; the
ledger is about the *extra* contacts a port audit must seal.

The proof is organised as one private slice per first phase. Each slice fixes
`a`, keeps the second phase and the two bits universally quantified, splits on
the bits so that `signOf` becomes a lattice sign, and reduces every one of the
twenty-six second-phase cases to the generated coordinates of `columnOffsets`.
The proof term depends on no generated table, no external certificate and no
decision procedure over phase pairs, and the public theorem below is nothing
but the twenty-six slices assembled. -/

/-- **The same-column contact ledger.** For phases `a + 1 < b` of one column,
the fifteen unconditional pairs, together with `1–14` and `2–17`, which are in
contact exactly when the bit read differs from the bit written.

The two conditional pairs are the places where the **probe branch** meets a cell
carrying the written sign. The probe branch is the *free* neighbour of the hub,
so it sits at `-signOf bIn`, opposite the bump it read; phases `14` and `17` sit
at `signOf bOut`. The two micro-heights agree exactly when
`-signOf bIn = signOf bOut`, that is, exactly when the bit read differs from the
bit written. -/
def SameColumnLedger (bIn bOut : Bool) (a b : Fin 26) : Prop :=
  ((a : ℕ) = 0 ∧ (b : ℕ) = 3) ∨ ((a : ℕ) = 0 ∧ (b : ℕ) = 15) ∨
  ((a : ℕ) = 3 ∧ (b : ℕ) = 16) ∨ ((a : ℕ) = 4 ∧ (b : ℕ) = 25) ∨
  ((a : ℕ) = 5 ∧ (b : ℕ) = 16) ∨ ((a : ℕ) = 5 ∧ (b : ℕ) = 24) ∨
  ((a : ℕ) = 6 ∧ (b : ℕ) = 17) ∨ ((a : ℕ) = 6 ∧ (b : ℕ) = 23) ∨
  ((a : ℕ) = 7 ∧ (b : ℕ) = 20) ∨ ((a : ℕ) = 7 ∧ (b : ℕ) = 22) ∨
  ((a : ℕ) = 9 ∧ (b : ℕ) = 20) ∨ ((a : ℕ) = 10 ∧ (b : ℕ) = 19) ∨
  ((a : ℕ) = 12 ∧ (b : ℕ) = 19) ∨ ((a : ℕ) = 13 ∧ (b : ℕ) = 18) ∨
  ((a : ℕ) = 14 ∧ (b : ℕ) = 17) ∨
  ((a : ℕ) = 1 ∧ (b : ℕ) = 14 ∧ bIn ≠ bOut) ∨
  ((a : ℕ) = 2 ∧ (b : ℕ) = 17 ∧ bIn ≠ bOut)

/-! ### Same-column slices

Twenty-six private lemmas, one per first phase. Each states the contact set of
that phase among the strictly later nonconsecutive phases, and each is proved by
splitting the two bits and reducing all twenty-six second phases to the
generated coordinates. They carry no individual docstrings because their role is
uniform and is described by this section comment; only their assembly,
`sameColumn_contact_iff`, is public. -/

private theorem sameColumn_slice0 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 0 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 0) (phaseOffset bIn bOut b) ↔
      ((b : ℕ) = 3 ∨ (b : ℕ) = 15) := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice1 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 1 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 1) (phaseOffset bIn bOut b) ↔
      ((b : ℕ) = 14 ∧ bIn ≠ bOut) := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice2 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 2 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 2) (phaseOffset bIn bOut b) ↔
      ((b : ℕ) = 17 ∧ bIn ≠ bOut) := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice3 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 3 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 3) (phaseOffset bIn bOut b) ↔
      (b : ℕ) = 16 := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice4 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 4 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 4) (phaseOffset bIn bOut b) ↔
      (b : ℕ) = 25 := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice5 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 5 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 5) (phaseOffset bIn bOut b) ↔
      ((b : ℕ) = 16 ∨ (b : ℕ) = 24) := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice6 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 6 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 6) (phaseOffset bIn bOut b) ↔
      ((b : ℕ) = 17 ∨ (b : ℕ) = 23) := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice7 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 7 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 7) (phaseOffset bIn bOut b) ↔
      ((b : ℕ) = 20 ∨ (b : ℕ) = 22) := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice8 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 8 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 8) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice9 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 9 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 9) (phaseOffset bIn bOut b) ↔
      (b : ℕ) = 20 := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice10 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 10 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 10) (phaseOffset bIn bOut b) ↔
      (b : ℕ) = 19 := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice11 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 11 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 11) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice12 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 12 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 12) (phaseOffset bIn bOut b) ↔
      (b : ℕ) = 19 := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice13 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 13 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 13) (phaseOffset bIn bOut b) ↔
      (b : ℕ) = 18 := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice14 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 14 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 14) (phaseOffset bIn bOut b) ↔
      (b : ℕ) = 17 := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice15 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 15 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 15) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice16 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 16 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 16) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice17 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 17 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 17) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice18 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 18 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 18) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice19 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 19 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 19) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice20 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 20 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 20) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice21 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 21 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 21) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice22 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 22 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 22) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

private theorem sameColumn_slice23 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 23 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 23) (phaseOffset bIn bOut b) ↔ False := by
  cases bIn <;> cases bOut <;> fin_cases b <;>
    simp [OffContact, phaseOffset, columnOffsets] at hgap ⊢

-- The last two phases have no strictly later nonconsecutive phase at all, so
-- these two slices are vacuous: the gap hypothesis already exceeds `Fin 26`.
private theorem sameColumn_slice24 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 24 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 24) (phaseOffset bIn bOut b) ↔ False :=
  absurd hgap (by omega)

private theorem sameColumn_slice25 (bIn bOut : Bool) (b : Fin 26)
    (hgap : 25 + 1 < (b : ℕ)) :
    OffContact (phaseOffset bIn bOut 25) (phaseOffset bIn bOut b) ↔ False :=
  absurd hgap (by omega)

/-- **The exhaustive same-column contact classifier.** For *arbitrary* phases
`a` and `b` of one column with `a + 1 < b`, the two cells are grid-adjacent
exactly when the pair is on the audited ledger.

This is a completeness statement, not a collection of soundness lemmas. The
hypothesis `a + 1 < b` selects the ordered nonconsecutive pairs: of the
`C(26,2) = 325` strictly increasing pairs, the `25` consecutive ones are
excluded, so exactly `300` pairs are decided here, and the `25` excluded are the
route's own edges. A tile-face audit that seals the listed pairs has therefore
sealed every nonconsecutive contact. It holds for every column `i` and row `r`
because placement is a translation and grid adjacency is translation
invariant. -/
theorem sameColumn_contact_iff (bIn bOut : Bool) (a b : Fin 26)
    (hgap : (a : ℕ) + 1 < (b : ℕ)) :
    Tile.Geometry.Adjacent (columnCell i r bIn bOut a) (columnCell i r bIn bOut b) ↔
      SameColumnLedger bIn bOut a b := by
  rw [sameColumn_contact_reduce]
  fin_cases a
  · exact (sameColumn_slice0 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice1 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice2 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice3 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice4 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice5 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice6 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice7 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice8 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice9 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice10 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice11 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice12 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice13 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice14 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice15 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice16 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice17 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice18 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice19 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice20 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice21 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice22 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice23 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice24 bIn bOut b hgap).trans (by simp [SameColumnLedger])
  · exact (sameColumn_slice25 bIn bOut b hgap).trans (by simp [SameColumnLedger])


end Classifier
end CounterProbe
end Gadgets
end Tile
