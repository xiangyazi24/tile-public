/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Dimension-correct flat-arm movie counting

The paper's `6m` count is correct for a two-dimensional arm but cannot be
reused in three dimensions.  A face-only clean neighborhood has one central
arm block and two transverse neighbors per transverse axis.  Each physical
crossing may be observed from either owner face.

The finite code types below intentionally overapproximate actual bond movies.
This is safe for pigeonhole selection and keeps the bound independent of the
chosen arm length.  `FlatMovieCode` is available after proving singleton
batches; `BatchedMovieCode` retains an explicit delimiter bit at every slot.
-/

namespace Tile
namespace Negative

/-- Number of macroblocks in the transverse face-neighborhood cross. -/
def transverseCrossBlocks (dimension : ℕ) : ℕ :=
  1 + 2 * (dimension - 1)

/-- Safe number of oriented physical owner-face slots across one flat arm
cut at positive scale `m`. -/
def flatArmSlotCapacity (dimension scale : ℕ) : ℕ :=
  2 * transverseCrossBlocks dimension * scale ^ (dimension - 1)

@[simp]
theorem flatArmSlotCapacity_two (scale : ℕ) :
    flatArmSlotCapacity 2 scale = 6 * scale := by
  simp [flatArmSlotCapacity, transverseCrossBlocks]

@[simp]
theorem flatArmSlotCapacity_three (scale : ℕ) :
    flatArmSlotCapacity 3 scale = 10 * scale ^ 2 := by
  simp [flatArmSlotCapacity, transverseCrossBlocks]

/-- Glue assignment plus a total slot ordering.  Empty slots carry `none`;
the permutation over all slots overcounts shorter movies and therefore yields
the paper's convenient factorial bound. -/
structure FlatMovieCode (slots : ℕ) (Label : Type*) where
  labels : Fin slots → Option Label
  order : Equiv.Perm (Fin slots)

/-- Conservative code retaining possible simultaneous-batch delimiters. -/
structure BatchedMovieCode (slots : ℕ) (Label : Type*) where
  labels : Fin slots → Option Label
  order : Equiv.Perm (Fin slots)
  delimiter : Fin slots → Bool

/-- A simpler proof-oriented overapproximation: each chronological position
stores either no event or one `(slot, glue)` pair.  It is larger than the
factorial code but has a transparent injective padding map, which is useful
for connecting real movies to pigeonhole without trusting a serializer. -/
abbrev PaddedFlatMovieCode (slots : ℕ) (Label : Type*) :=
  Fin slots → Option (Fin slots × Label)

def flatMovieCodeEquiv (slots : ℕ) (Label : Type*) :
    FlatMovieCode slots Label ≃
      (Fin slots → Option Label) × Equiv.Perm (Fin slots) where
  toFun code := (code.labels, code.order)
  invFun data := ⟨data.1, data.2⟩
  left_inv code := by cases code; rfl
  right_inv data := by cases data; rfl

def batchedMovieCodeEquiv (slots : ℕ) (Label : Type*) :
    BatchedMovieCode slots Label ≃
      ((Fin slots → Option Label) × Equiv.Perm (Fin slots)) ×
        (Fin slots → Bool) where
  toFun code := ((code.labels, code.order), code.delimiter)
  invFun data := ⟨data.1.1, data.1.2, data.2⟩
  left_inv code := by cases code; rfl
  right_inv data := by cases data; rfl

noncomputable instance flatMovieCodeFintype (slots : ℕ) (Label : Type*)
    [Fintype Label] [DecidableEq Label] : Fintype (FlatMovieCode slots Label) :=
  Fintype.ofEquiv
    ((Fin slots → Option Label) × Equiv.Perm (Fin slots))
    (flatMovieCodeEquiv slots Label).symm

noncomputable instance batchedMovieCodeFintype (slots : ℕ) (Label : Type*)
    [Fintype Label] [DecidableEq Label] : Fintype (BatchedMovieCode slots Label) :=
  Fintype.ofEquiv
    (((Fin slots → Option Label) × Equiv.Perm (Fin slots)) ×
      (Fin slots → Bool))
    (batchedMovieCodeEquiv slots Label).symm

/-- Exact cardinality of the singleton-batch overapproximation. -/
theorem card_flatMovieCode (slots : ℕ) (Label : Type*) [Fintype Label]
    [DecidableEq Label] :
    Fintype.card (FlatMovieCode slots Label) =
      (Fintype.card Label + 1) ^ slots * slots.factorial := by
  rw [Fintype.card_congr (flatMovieCodeEquiv slots Label)]
  simp [Fintype.card_prod, Fintype.card_option,
    Fintype.card_perm]

/-- Exact cardinality of the batch-safe overapproximation. -/
theorem card_batchedMovieCode (slots : ℕ) (Label : Type*) [Fintype Label]
    [DecidableEq Label] :
    Fintype.card (BatchedMovieCode slots Label) =
      (Fintype.card Label + 1) ^ slots * slots.factorial * 2 ^ slots := by
  rw [Fintype.card_congr (batchedMovieCodeEquiv slots Label)]
  simp [Fintype.card_prod, Fintype.card_option,
    Fintype.card_perm]

/-- Exact size of the padded chronological code.  This conservative bound is
still independent of the arm length and therefore suffices for pumping. -/
theorem card_paddedFlatMovieCode (slots : ℕ) (Label : Type*) [Fintype Label] :
    Fintype.card (PaddedFlatMovieCode slots Label) =
      (slots * Fintype.card Label + 1) ^ slots := by
  simp [PaddedFlatMovieCode, Fintype.card_option, Fintype.card_prod]

/-- Pad a chronological event list with `none` after its last entry. -/
def padMovieEntries {slots : ℕ} {Label : Type*}
    (entries : List (Fin slots × Label)) : PaddedFlatMovieCode slots Label :=
  fun index => entries[index]?

/-- Padding is injective on lists that fit in the declared capacity. -/
theorem padMovieEntries_injective_of_length_le
    {slots : ℕ} {Label : Type*}
    {first second : List (Fin slots × Label)}
    (hfirst : first.length ≤ slots) (hsecond : second.length ≤ slots)
    (heq : padMovieEntries first = padMovieEntries second) :
    first = second := by
  apply List.ext_getElem?
  intro index
  by_cases hindex : index < slots
  · exact congrFun heq ⟨index, hindex⟩
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]

/-- Any `card(code)+1` sampled cuts contain two with equal codes. -/
theorem repeated_code {Code : Type*} [Fintype Code]
    (signature : Fin (Fintype.card Code + 1) → Code) :
    ∃ first second,
      first ≠ second ∧ signature first = signature second := by
  have hcard : Fintype.card Code <
      Fintype.card (Fin (Fintype.card Code + 1)) := by simp
  exact Fintype.exists_ne_map_eq_of_card_lt signature hcard

/-- Orient the repeated pair and place samples every third macroblock.  The
resulting displacement is at least three and remains in the same congruence
class, exactly the margins needed by the double-window construction. -/
theorem repeated_every_third {Code : Type*} [Fintype Code]
    (signature : Fin (Fintype.card Code + 1) → Code) (base : ℤ) :
    ∃ first second : Fin (Fintype.card Code + 1),
      first < second ∧ signature first = signature second ∧
        3 ≤ (base + 3 * (second : ℕ)) - (base + 3 * (first : ℕ)) ∧
          (base + 3 * (second : ℕ)) - (base + 3 * (first : ℕ)) =
            3 * ((second : ℕ) - (first : ℕ)) := by
  rcases repeated_code signature with ⟨first, second, hne, heq⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨first, second, hlt, heq, ?_, ?_⟩ <;> omega
  · refine ⟨second, first, hgt, heq.symm, ?_, ?_⟩ <;> omega

end Negative
end Tile
