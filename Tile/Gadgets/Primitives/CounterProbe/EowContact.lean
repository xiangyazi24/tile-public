/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.EowRoute

@[expose] public section


/-!
# Contacts inside one end-of-word route

`EowRoute.lean` fixes the coordinates of the end-of-word route and proves it is
a `Nodup` grid path. This module classifies the contacts *inside* one such
route: which pairs of its cells are grid-adjacent without being consecutive on
the route.

**Certified reimplementation, not a transcription.** No coordinate table for the
counter appears in Meunier et al. §4.2.3 or its delegated references, and no
paper erratum is claimed.

## Why the width drops out

The route is width-dependent, but its contact structure is not, and the module
is organised to make that a theorem rather than an observation:

* the **rail** is a straight line, so it has no nonconsecutive self-contact at
  all — that is one lemma about a monotone lane coordinate, not an enumeration;
* the **head** and the **arrival block** are constant offset tables;
* the three blocks are separated by *different* coordinates, so no cross-block
  pair is in contact except the two consecutive block boundaries.

Every nonconsecutive contact therefore lives inside the thirty-eight-cell head,
where there is no width and no bit left to quantify over. That is what makes the
classification finite without any width-dependent case split.

## Oriented and undirected, and which one depends on which

A port audit has to know **which** two faces to seal, so the oriented statement
is what this module exports as its primary interface: `InternalLedger` names
every contact together with the `Direction 3` that witnesses it, and
`internal_oriented_iff` decides the oriented equation for arbitrary phases and
an arbitrary direction.

The *proof* dependency runs the other way, and this comment says so rather than
suggesting an elegance the development does not have. `internal_contact_iff`,
the exact undirected pair classifier, is proved first, from the thirty-eight
head slices. `internal_oriented_iff` is then assembled from it: the undirected
classifier supplies the pair, `internal_ledger_dir` supplies the direction the
ledger names for that pair, and the existing
`Tile.Geometry.Adjacent.direction_unique` forces the witnessing direction to be
that one. So the undirected theorem is **not** a corollary of the oriented one;
it is an ingredient of it. Neither a second direction table nor a second
uniqueness result is introduced.

The reduction from placed cells to offsets is
`Classifier.oriented_sameColumn_iff` in its oriented form and
`Classifier.offsetAdjacent_iff` for the arithmetic, both already accepted.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace EowContact

open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence
open Tile.Gadgets.CounterProbe.Classifier
open Tile.Gadgets.CounterProbe.EowRoute

/-! ## 1. The phase interface of the head block

A lookup into the constant offset table, so that the classifier can quantify
over an index rather than over a cell, and so that no coordinate can drift from
`EowRoute.eowHeadOffsets`. -/

/-- The offset of head phase `k`.

Deliberately **non-dependent**: a total `getD` lookup with a default that is
never reached, rather than a `getElem` carrying a bound proof. The dependent
form makes every downstream `simp` carry and re-check that proof term, which is
both fragile under `Fin` normalisation and expensive; `Binary.bitAt` uses the
same `getD` shape for the same reason. The bridge to list indexing is
`headOffset_eq_getElem`, and it is stated only under an explicit bound. -/
def headOffset (k : Fin 38) : ℤ × ℤ × ℤ :=
  eowHeadOffsets.getD (k : ℕ) (0, 0, 0)

/-- **The bridge to list indexing**, under the bound the `Fin` index supplies.
This is the only place the dependent form appears. -/
theorem headOffset_eq_getElem (k : Fin 38) :
    headOffset k = eowHeadOffsets[(k : ℕ)]'(by simp) :=
  List.getD_eq_getElem eowHeadOffsets (0, 0, 0) (by simp)

/-- The cell of the head block at phase `k`, placed at the end-of-word lane and
the row's plane. -/
def headCell (width r : ℕ) (k : Fin 38) : Tile.Geometry.Position 3 :=
  placeOffset width r (headOffset k)

/-- The head block is exactly its thirty-eight phases. -/
theorem mem_eowHead_iff (width r : ℕ) (p : Tile.Geometry.Position 3) :
    p ∈ eowHead width r ↔ ∃ k : Fin 38, headCell width r k = p := by
  simp only [eowHead, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨n, hn, hp⟩ := List.mem_iff_getElem.mp ht
    have hn' : n < 38 := by simpa using hn
    exact ⟨⟨n, hn'⟩, by rw [headCell, headOffset_eq_getElem]; exact congrArg _ hp⟩
  · rintro ⟨k, rfl⟩
    refine ⟨headOffset k, ?_, rfl⟩
    rw [headOffset_eq_getElem]
    exact List.getElem_mem _

/-- Distinct phases are distinct offsets, straight from `Nodup` of the constant
table. Stated on the non-dependent lookup, so no bound proof is carried. -/
theorem headOffset_injective : Function.Injective headOffset := by
  intro a b h
  rw [headOffset, headOffset] at h
  exact Fin.ext ((List.getD_inj (by simp) (by simp) nodup_eowHeadOffsets).mp h)

/-- Distinct phases are distinct cells: the head places no cell twice. -/
theorem headCell_injective (width r : ℕ) :
    Function.Injective (headCell width r) := fun _ _ hab =>
  headOffset_injective (placeOffset_injective width r hab)

/-- **The oriented reduction to offsets.** A direction witnesses a contact
between two head cells exactly when it witnesses the corresponding contact
between their offsets. This is `Classifier.oriented_sameColumn_iff` at the
end-of-word lane; nothing new is proved about translations here. -/
theorem headCell_oriented_iff (width r : ℕ) (a b : Fin 38)
    (e : Tile.Geometry.Direction 3) :
    headCell width r b = Tile.Geometry.Position.translate e.step (headCell width r a) ↔
      offsetPoint (headOffset b) =
        Tile.Geometry.Position.translate e.step (offsetPoint (headOffset a)) :=
  oriented_sameColumn_iff width r (headOffset a) (headOffset b) e

/-- The undirected reduction to offsets. -/
theorem headCell_contact_iff (width r : ℕ) (a b : Fin 38) :
    Tile.Geometry.Adjacent (headCell width r a) (headCell width r b) ↔
      OffContact (headOffset a) (headOffset b) :=
  (sameColumn_adjacent_iff width r (headOffset a) (headOffset b)).trans
    (offsetAdjacent_iff _ _)

/-- **Adjacency in coordinates, for arbitrary lattice positions.** The
`Classifier` kernel is stated for offset triples; this is the same statement for
a bare `Position 3`, obtained by reading a position as its own coordinate
triple. It is what lets the arguments below reason about `p 0`, `p 1`, `p 2`
directly instead of case-splitting on a `Direction` every time. -/
theorem position_adjacent_iff (p q : Tile.Geometry.Position 3) :
    Tile.Geometry.Adjacent p q ↔ OffContact (p 0, p 1, p 2) (q 0, q 1, q 2) := by
  have hp : offsetPoint (p 0, p 1, p 2) = p := by funext k; fin_cases k <;> rfl
  have hq : offsetPoint (q 0, q 1, q 2) = q := by funext k; fin_cases k <;> rfl
  have h := offsetAdjacent_iff (p 0, p 1, p 2) (q 0, q 1, q 2)
  rw [hp, hq] at h
  exact h

/-! ## 2. The internal ledger

The audited contact set of the head block, under the ordered nonconsecutive
hypothesis `a + 1 < b`. Consecutive pairs are excluded because they are the
route's own edges, already covered by `EowRoute.isChain_eowRoute`; the ledger is
about the *extra* contacts a face audit must seal.

Fifteen pairs, and every one of them is width- and bit-independent. -/

/-- **The internal contact pairs of the head block.** -/
def InternalPairs (a b : Fin 38) : Prop :=
  ((a : ℕ) = 1 ∧ (b : ℕ) = 4) ∨ ((a : ℕ) = 8 ∧ (b : ℕ) = 19) ∨
  ((a : ℕ) = 8 ∧ (b : ℕ) = 21) ∨ ((a : ℕ) = 9 ∧ (b : ℕ) = 16) ∨
  ((a : ℕ) = 9 ∧ (b : ℕ) = 18) ∨ ((a : ℕ) = 10 ∧ (b : ℕ) = 15) ∨
  ((a : ℕ) = 11 ∧ (b : ℕ) = 14) ∨ ((a : ℕ) = 17 ∧ (b : ℕ) = 34) ∨
  ((a : ℕ) = 18 ∧ (b : ℕ) = 33) ∨ ((a : ℕ) = 19 ∧ (b : ℕ) = 32) ∨
  ((a : ℕ) = 20 ∧ (b : ℕ) = 29) ∨ ((a : ℕ) = 20 ∧ (b : ℕ) = 31) ∨
  ((a : ℕ) = 21 ∧ (b : ℕ) = 28) ∨ ((a : ℕ) = 22 ∧ (b : ℕ) = 27) ∨
  ((a : ℕ) = 23 ∧ (b : ℕ) = 26)

/-! ### Directions

Aliases for the canonical frame directions of `Layout.lean` and their opposites.
They are `abbrev`s rather than fresh constructors so that they cannot drift from
the frame the rest of the development uses: `eastStep` *is* `Layout.rowAxis`,
`upStep` *is* `Layout.microAxis`, `inStep` *is* `Layout.inward`, and the other
two are their opposites. -/

/-- The audited pairs, addressed by bare naturals: a **thin wrapper** over the
single `InternalPairs` definition rather than a second copy of the fifteen
clauses, so there is exactly one visual ledger in the development and nothing to
drift. The route-indexed theorem of section 10 uses this form because the
`Fin 38` bounds are not available inside its conjunction; the bounds come back
out of the witness. -/
def InternalPairsIdx (i j : ℕ) : Prop :=
  ∃ a b : Fin 38, (a : ℕ) = i ∧ (b : ℕ) = j ∧ InternalPairs a b

/-- A listed pair is nonconsecutive and lies inside the head; both facts are
read off the witness rather than restated. -/
theorem internalPairsIdx_gap {i j : ℕ} (h : InternalPairsIdx i j) :
    i + 1 < j ∧ j < 38 := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  refine ⟨?_, b.isLt⟩
  simp only [InternalPairs] at hab
  omega

/-- Introducing the indexed form from the `Fin`-indexed one. -/
theorem internalPairsIdx_of {a b : Fin 38} (h : InternalPairs a b) :
    InternalPairsIdx (a : ℕ) (b : ℕ) := ⟨a, b, rfl, rfl, h⟩

/-- Eliminating the indexed form back to the `Fin`-indexed one. -/
theorem internalPairs_of_idx {i j : ℕ} (hi : i < 38) (hj : j < 38)
    (h : InternalPairsIdx i j) : InternalPairs ⟨i, hi⟩ ⟨j, hj⟩ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain rfl : a = ⟨i, hi⟩ := Fin.ext ha
  obtain rfl : b = ⟨j, hj⟩ := Fin.ext hb
  exact hab

/-- The east step, `+x`: `Layout.rowAxis`. -/
abbrev eastStep : Tile.Geometry.Direction 3 := Layout.rowAxis

/-- The west step, `-x`: the opposite of `Layout.rowAxis`. -/
abbrev westStep : Tile.Geometry.Direction 3 := Layout.rowAxis.opposite

/-- The upward micro-step, `+z`: `Layout.microAxis`. -/
abbrev upStep : Tile.Geometry.Direction 3 := Layout.microAxis

/-- The downward micro-step, `-z`: the opposite of `Layout.microAxis`. -/
abbrev downStep : Tile.Geometry.Direction 3 := Layout.microAxis.opposite

/-- The inward step, `-y`: `Layout.inward`, one counter row deeper. -/
abbrev inStep : Tile.Geometry.Direction 3 := Layout.inward

/-- The east step as a lattice vector, from `Layout`. -/
theorem eastStep_step : eastStep.step = pt 1 0 0 := Layout.rowAxis_step

/-- The upward micro-step as a lattice vector, from `Layout`. -/
theorem upStep_step : upStep.step = pt 0 0 1 := Layout.microAxis_step

/-- The inward step as a lattice vector, from `Layout`. -/
theorem inStep_step : inStep.step = pt 0 (-1) 0 := Layout.inward_step

/-- The west step as a lattice vector: the negation of the east step. -/
theorem westStep_step : westStep.step = pt (-1) 0 0 := by
  rw [westStep, Tile.Geometry.Direction.step_opposite, Layout.rowAxis_step]
  funext k
  fin_cases k <;> simp [pt]

/-- The downward micro-step as a lattice vector: the negation of the upward one. -/
theorem downStep_step : downStep.step = pt 0 0 (-1) := by
  rw [downStep, Tile.Geometry.Direction.step_opposite, Layout.microAxis_step]
  funext k
  fin_cases k <;> simp [pt]

/-- **The oriented internal ledger.** Each audited contact together with the
direction that carries the earlier phase to the later one. The three directions
that occur are `+x`, `+z` and `-z`; no contact of the head is an inward or
outward step, because everything from phase `9` onward lies in a single plane. -/
def InternalLedger (a b : Fin 38) (d : Tile.Geometry.Direction 3) : Prop :=
  ((a : ℕ) = 1 ∧ (b : ℕ) = 4 ∧ d = eastStep) ∨
  ((a : ℕ) = 8 ∧ (b : ℕ) = 19 ∧ d = eastStep) ∨
  ((a : ℕ) = 8 ∧ (b : ℕ) = 21 ∧ d = downStep) ∨
  ((a : ℕ) = 9 ∧ (b : ℕ) = 16 ∧ d = upStep) ∨
  ((a : ℕ) = 9 ∧ (b : ℕ) = 18 ∧ d = eastStep) ∨
  ((a : ℕ) = 10 ∧ (b : ℕ) = 15 ∧ d = upStep) ∨
  ((a : ℕ) = 11 ∧ (b : ℕ) = 14 ∧ d = upStep) ∨
  ((a : ℕ) = 17 ∧ (b : ℕ) = 34 ∧ d = eastStep) ∨
  ((a : ℕ) = 18 ∧ (b : ℕ) = 33 ∧ d = eastStep) ∨
  ((a : ℕ) = 19 ∧ (b : ℕ) = 32 ∧ d = eastStep) ∨
  ((a : ℕ) = 20 ∧ (b : ℕ) = 29 ∧ d = downStep) ∨
  ((a : ℕ) = 20 ∧ (b : ℕ) = 31 ∧ d = eastStep) ∨
  ((a : ℕ) = 21 ∧ (b : ℕ) = 28 ∧ d = downStep) ∨
  ((a : ℕ) = 22 ∧ (b : ℕ) = 27 ∧ d = downStep) ∨
  ((a : ℕ) = 23 ∧ (b : ℕ) = 26 ∧ d = downStep)

/-- **The pair-to-direction theorem.** Every entry of the oriented ledger really
is realised by its named direction: the later phase is one step of that
direction from the earlier one. Uniqueness of the direction is
`Tile.Geometry.Adjacent.existsUnique_direction` and is not restated here. -/
theorem internal_ledger_dir (width r : ℕ) {a b : Fin 38}
    {d : Tile.Geometry.Direction 3} (h : InternalLedger a b d) :
    headCell width r b = Tile.Geometry.Position.translate d.step (headCell width r a) := by
  simp only [InternalLedger] at h
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
    ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
    ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
    ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · obtain rfl : a = 1 := Fin.ext h1
    obtain rfl : b = 4 := Fin.ext h2
    rw [headCell_oriented_iff, eastStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 8 := Fin.ext h1
    obtain rfl : b = 19 := Fin.ext h2
    rw [headCell_oriented_iff, eastStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 8 := Fin.ext h1
    obtain rfl : b = 21 := Fin.ext h2
    rw [headCell_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 9 := Fin.ext h1
    obtain rfl : b = 16 := Fin.ext h2
    rw [headCell_oriented_iff, upStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 9 := Fin.ext h1
    obtain rfl : b = 18 := Fin.ext h2
    rw [headCell_oriented_iff, eastStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 10 := Fin.ext h1
    obtain rfl : b = 15 := Fin.ext h2
    rw [headCell_oriented_iff, upStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 11 := Fin.ext h1
    obtain rfl : b = 14 := Fin.ext h2
    rw [headCell_oriented_iff, upStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 17 := Fin.ext h1
    obtain rfl : b = 34 := Fin.ext h2
    rw [headCell_oriented_iff, eastStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 18 := Fin.ext h1
    obtain rfl : b = 33 := Fin.ext h2
    rw [headCell_oriented_iff, eastStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 19 := Fin.ext h1
    obtain rfl : b = 32 := Fin.ext h2
    rw [headCell_oriented_iff, eastStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 20 := Fin.ext h1
    obtain rfl : b = 29 := Fin.ext h2
    rw [headCell_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 20 := Fin.ext h1
    obtain rfl : b = 31 := Fin.ext h2
    rw [headCell_oriented_iff, eastStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 21 := Fin.ext h1
    obtain rfl : b = 28 := Fin.ext h2
    rw [headCell_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 22 := Fin.ext h1
    obtain rfl : b = 27 := Fin.ext h2
    rw [headCell_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 23 := Fin.ext h1
    obtain rfl : b = 26 := Fin.ext h2
    rw [headCell_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]

/-! ### Head slices

One private lemma per first phase, each deciding all thirty-eight second phases
against the generated offsets. There is no width, no row and no bit left at this
point — the head is a constant table — so each slice is pure integer arithmetic.
Their role is uniform and described here, so they carry no individual
docstrings; only the assembly `internal_contact_iff` is public.

The last two phases have no strictly later nonconsecutive phase, so those two
slices are vacuous: the gap hypothesis already exceeds `Fin 38`. -/

private theorem hs0 (b : Fin 38) (hgap : 0 + 1 < (b : ℕ)) :
    OffContact (headOffset 0) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs1 (b : Fin 38) (hgap : 1 + 1 < (b : ℕ)) :
    OffContact (headOffset 1) (headOffset b) ↔ (b : ℕ) = 4 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs2 (b : Fin 38) (hgap : 2 + 1 < (b : ℕ)) :
    OffContact (headOffset 2) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs3 (b : Fin 38) (hgap : 3 + 1 < (b : ℕ)) :
    OffContact (headOffset 3) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs4 (b : Fin 38) (hgap : 4 + 1 < (b : ℕ)) :
    OffContact (headOffset 4) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs5 (b : Fin 38) (hgap : 5 + 1 < (b : ℕ)) :
    OffContact (headOffset 5) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs6 (b : Fin 38) (hgap : 6 + 1 < (b : ℕ)) :
    OffContact (headOffset 6) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs7 (b : Fin 38) (hgap : 7 + 1 < (b : ℕ)) :
    OffContact (headOffset 7) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs8 (b : Fin 38) (hgap : 8 + 1 < (b : ℕ)) :
    OffContact (headOffset 8) (headOffset b) ↔ ((b : ℕ) = 19 ∨ (b : ℕ) = 21) := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs9 (b : Fin 38) (hgap : 9 + 1 < (b : ℕ)) :
    OffContact (headOffset 9) (headOffset b) ↔ ((b : ℕ) = 16 ∨ (b : ℕ) = 18) := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs10 (b : Fin 38) (hgap : 10 + 1 < (b : ℕ)) :
    OffContact (headOffset 10) (headOffset b) ↔ (b : ℕ) = 15 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs11 (b : Fin 38) (hgap : 11 + 1 < (b : ℕ)) :
    OffContact (headOffset 11) (headOffset b) ↔ (b : ℕ) = 14 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs12 (b : Fin 38) (hgap : 12 + 1 < (b : ℕ)) :
    OffContact (headOffset 12) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs13 (b : Fin 38) (hgap : 13 + 1 < (b : ℕ)) :
    OffContact (headOffset 13) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs14 (b : Fin 38) (hgap : 14 + 1 < (b : ℕ)) :
    OffContact (headOffset 14) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs15 (b : Fin 38) (hgap : 15 + 1 < (b : ℕ)) :
    OffContact (headOffset 15) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs16 (b : Fin 38) (hgap : 16 + 1 < (b : ℕ)) :
    OffContact (headOffset 16) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs17 (b : Fin 38) (hgap : 17 + 1 < (b : ℕ)) :
    OffContact (headOffset 17) (headOffset b) ↔ (b : ℕ) = 34 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs18 (b : Fin 38) (hgap : 18 + 1 < (b : ℕ)) :
    OffContact (headOffset 18) (headOffset b) ↔ (b : ℕ) = 33 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs19 (b : Fin 38) (hgap : 19 + 1 < (b : ℕ)) :
    OffContact (headOffset 19) (headOffset b) ↔ (b : ℕ) = 32 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs20 (b : Fin 38) (hgap : 20 + 1 < (b : ℕ)) :
    OffContact (headOffset 20) (headOffset b) ↔ ((b : ℕ) = 29 ∨ (b : ℕ) = 31) := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs21 (b : Fin 38) (hgap : 21 + 1 < (b : ℕ)) :
    OffContact (headOffset 21) (headOffset b) ↔ (b : ℕ) = 28 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs22 (b : Fin 38) (hgap : 22 + 1 < (b : ℕ)) :
    OffContact (headOffset 22) (headOffset b) ↔ (b : ℕ) = 27 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs23 (b : Fin 38) (hgap : 23 + 1 < (b : ℕ)) :
    OffContact (headOffset 23) (headOffset b) ↔ (b : ℕ) = 26 := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs24 (b : Fin 38) (hgap : 24 + 1 < (b : ℕ)) :
    OffContact (headOffset 24) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs25 (b : Fin 38) (hgap : 25 + 1 < (b : ℕ)) :
    OffContact (headOffset 25) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs26 (b : Fin 38) (hgap : 26 + 1 < (b : ℕ)) :
    OffContact (headOffset 26) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs27 (b : Fin 38) (hgap : 27 + 1 < (b : ℕ)) :
    OffContact (headOffset 27) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs28 (b : Fin 38) (hgap : 28 + 1 < (b : ℕ)) :
    OffContact (headOffset 28) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs29 (b : Fin 38) (hgap : 29 + 1 < (b : ℕ)) :
    OffContact (headOffset 29) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs30 (b : Fin 38) (hgap : 30 + 1 < (b : ℕ)) :
    OffContact (headOffset 30) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs31 (b : Fin 38) (hgap : 31 + 1 < (b : ℕ)) :
    OffContact (headOffset 31) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs32 (b : Fin 38) (hgap : 32 + 1 < (b : ℕ)) :
    OffContact (headOffset 32) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs33 (b : Fin 38) (hgap : 33 + 1 < (b : ℕ)) :
    OffContact (headOffset 33) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs34 (b : Fin 38) (hgap : 34 + 1 < (b : ℕ)) :
    OffContact (headOffset 34) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs35 (b : Fin 38) (hgap : 35 + 1 < (b : ℕ)) :
    OffContact (headOffset 35) (headOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, eowHeadOffsets] at hgap ⊢

private theorem hs36 (b : Fin 38) (hgap : 36 + 1 < (b : ℕ)) :
    OffContact (headOffset 36) (headOffset b) ↔ False :=
  absurd hgap (by omega)

private theorem hs37 (b : Fin 38) (hgap : 37 + 1 < (b : ℕ)) :
    OffContact (headOffset 37) (headOffset b) ↔ False :=
  absurd hgap (by omega)

/-- **The exhaustive internal classifier of the head block.** For *arbitrary*
phases with `a + 1 < b`, two head cells are grid-adjacent exactly when the pair
is on the audited ledger.

This is completeness, not a list of soundness lemmas: all `C(38,2) = 703`
strictly increasing pairs are settled, the `37` consecutive ones are excluded as
the route's own edges, and the remaining `666` are classified here. It holds at
every width and row because placement is a translation and grid adjacency is
translation invariant. -/
theorem internal_contact_iff (width r : ℕ) (a b : Fin 38)
    (hgap : (a : ℕ) + 1 < (b : ℕ)) :
    Tile.Geometry.Adjacent (headCell width r a) (headCell width r b) ↔
      InternalPairs a b := by
  rw [headCell_contact_iff]
  fin_cases a
  · exact (hs0 b hgap).trans (by simp [InternalPairs])
  · exact (hs1 b hgap).trans (by simp [InternalPairs])
  · exact (hs2 b hgap).trans (by simp [InternalPairs])
  · exact (hs3 b hgap).trans (by simp [InternalPairs])
  · exact (hs4 b hgap).trans (by simp [InternalPairs])
  · exact (hs5 b hgap).trans (by simp [InternalPairs])
  · exact (hs6 b hgap).trans (by simp [InternalPairs])
  · exact (hs7 b hgap).trans (by simp [InternalPairs])
  · exact (hs8 b hgap).trans (by simp [InternalPairs])
  · exact (hs9 b hgap).trans (by simp [InternalPairs])
  · exact (hs10 b hgap).trans (by simp [InternalPairs])
  · exact (hs11 b hgap).trans (by simp [InternalPairs])
  · exact (hs12 b hgap).trans (by simp [InternalPairs])
  · exact (hs13 b hgap).trans (by simp [InternalPairs])
  · exact (hs14 b hgap).trans (by simp [InternalPairs])
  · exact (hs15 b hgap).trans (by simp [InternalPairs])
  · exact (hs16 b hgap).trans (by simp [InternalPairs])
  · exact (hs17 b hgap).trans (by simp [InternalPairs])
  · exact (hs18 b hgap).trans (by simp [InternalPairs])
  · exact (hs19 b hgap).trans (by simp [InternalPairs])
  · exact (hs20 b hgap).trans (by simp [InternalPairs])
  · exact (hs21 b hgap).trans (by simp [InternalPairs])
  · exact (hs22 b hgap).trans (by simp [InternalPairs])
  · exact (hs23 b hgap).trans (by simp [InternalPairs])
  · exact (hs24 b hgap).trans (by simp [InternalPairs])
  · exact (hs25 b hgap).trans (by simp [InternalPairs])
  · exact (hs26 b hgap).trans (by simp [InternalPairs])
  · exact (hs27 b hgap).trans (by simp [InternalPairs])
  · exact (hs28 b hgap).trans (by simp [InternalPairs])
  · exact (hs29 b hgap).trans (by simp [InternalPairs])
  · exact (hs30 b hgap).trans (by simp [InternalPairs])
  · exact (hs31 b hgap).trans (by simp [InternalPairs])
  · exact (hs32 b hgap).trans (by simp [InternalPairs])
  · exact (hs33 b hgap).trans (by simp [InternalPairs])
  · exact (hs34 b hgap).trans (by simp [InternalPairs])
  · exact (hs35 b hgap).trans (by simp [InternalPairs])
  · exact (hs36 b hgap).trans (by simp [InternalPairs])
  · exact (hs37 b hgap).trans (by simp [InternalPairs])

-- If a pair already has a ledger entry, any witnessing direction must be the
-- one the ledger names. This is the existing `direction_unique`, applied once;
-- it is what lets the oriented classifier avoid a second direction enumeration.
private theorem dirStep_forces {width r : ℕ} {a b : Fin 38}
    {d d₀ : Tile.Geometry.Direction 3}
    (h : headCell width r b = Tile.Geometry.Position.translate d.step (headCell width r a))
    (hd₀ : InternalLedger a b d₀) : InternalLedger a b d := by
  have hdd : d = d₀ :=
    Tile.Geometry.Adjacent.direction_unique h (internal_ledger_dir width r hd₀)
  subst hdd
  exact hd₀

/-- **The exact oriented internal classifier.** For arbitrary nonconsecutive
phases *and an arbitrary direction*, the oriented contact equation holds exactly
when the oriented ledger names that direction for that pair.

The two implications have genuinely different sources, and the module header now
says so rather than pretending the undirected classifier was derived from this
one. The reverse implication is `internal_ledger_dir`, proved pair by pair. The
forward implication is *not* a second direction enumeration: it combines the
undirected classifier `internal_contact_iff`, which supplies the pair, with the
existing `Tile.Geometry.Adjacent.direction_unique`, which forces the supplied
direction to be the one the ledger names. No second uniqueness theorem and no
second direction table is introduced. -/
theorem internal_oriented_iff (width r : ℕ) (a b : Fin 38)
    (d : Tile.Geometry.Direction 3) (hgap : (a : ℕ) + 1 < (b : ℕ)) :
    headCell width r b = Tile.Geometry.Position.translate d.step (headCell width r a) ↔
      InternalLedger a b d := by
  refine ⟨fun h => ?_, internal_ledger_dir width r⟩
  have hpair : InternalPairs a b := (internal_contact_iff width r a b hgap).mp ⟨d, h⟩
  simp only [InternalPairs] at hpair
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b eastStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b eastStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b downStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b upStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b eastStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b upStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b upStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b eastStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b eastStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b eastStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b downStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b eastStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b downStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b downStep)
  · exact dirStep_forces h
      (by simp [InternalLedger, h1, h2] : InternalLedger a b downStep)

/-! ## 3. Cross-block contacts

The three blocks meet only where the route runs from one into the next. Each
pair is separated by a different coordinate, so each argument is a window
argument and none of them enumerates cells. -/

/-- Only the seal region of the head reaches the rail's micro-height, and it
does so at the lane one east of the rail's eastern end. -/
theorem eowHead_high_z {width r : ℕ} {p : Tile.Geometry.Position 3}
    (hp : p ∈ eowHead width r) (h4 : 4 ≤ p 2) :
    p 0 = columnBase width + 5 ∧ p 1 = sweepPlane r - 2 ∧ p 2 ≤ 5 := by
  simp only [eowHead, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨a, b, c⟩ := t
  simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_zero, Layout.pt_one, Layout.pt_two] at h4 ⊢
  omega

/-- Only the top of the descent reaches the micro-height just below the rail. -/
theorem eowTailBlock_high_z {r : ℕ} {p : Tile.Geometry.Position 3}
    (hp : p ∈ eowTailBlock r) (h4 : 4 ≤ p 2) :
    p 0 = -2 ∧ p 1 = sweepPlane r - 2 ∧ p 2 = 4 := by
  simp only [eowTailBlock, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨a, b, c⟩ := t
  simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_zero, Layout.pt_one, Layout.pt_two,
    columnBase, Nat.cast_zero, mul_zero, zero_add] at h4 ⊢
  omega

/-- **The head meets the rail only at the seal.** Any contact between a head
cell and a rail cell is the block boundary itself: the seal, one `-x` step from
the rail's eastern end. There is no other head-to-rail contact to seal. -/
theorem eowHead_eowRail_contact {width r : ℕ} {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowHead width r) (hq : q ∈ eowRail width r)
    (hadj : Tile.Geometry.Adjacent p q) :
    p 0 = columnBase width + 5 ∧ p 1 = sweepPlane r - 2 ∧ p 2 = 5 ∧
      q 0 = columnBase width + 4 ∧ q 1 = sweepPlane r - 2 ∧ q 2 = 5 := by
  obtain ⟨e, rfl⟩ := hadj
  have hz : e.step 2 + p 2 = 5 := (rail_plane _ _ _ hq).2
  have hy : e.step 1 + p 1 = sweepPlane r - 2 := (rail_plane _ _ _ hq).1
  have hx : e.step 0 + p 0 ≤ columnBase width + 4 := (rail_x_bounds _ _ _ hq).2
  have hb2 := step_bounds e 2
  have h4 : (4 : ℤ) ≤ p 2 := by omega
  obtain ⟨hpx, hpy, hpz⟩ := eowHead_high_z hp h4
  obtain ⟨axis, sign⟩ := e
  refine ⟨hpx, hpy, ?_, ?_, ?_, ?_⟩ <;>
    (fin_cases axis <;> cases sign <;>
      simp_all [Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient,
        Tile.Geometry.Position.translate] <;> omega)

/-- **The rail meets the arrival block only at the top of the descent.** Stated
in coordinates, which is the form a face audit consumes. -/
theorem eowRail_eowTailBlock_contact {width r : ℕ} {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowRail width r) (hq : q ∈ eowTailBlock r)
    (hadj : Tile.Geometry.Adjacent p q) :
    p 0 = -2 ∧ p 1 = sweepPlane r - 2 ∧ p 2 = 5 ∧
      q 0 = -2 ∧ q 1 = sweepPlane r - 2 ∧ q 2 = 4 := by
  obtain ⟨e, rfl⟩ := hadj
  have hz : p 2 = 5 := (rail_plane _ _ _ hp).2
  have hy : p 1 = sweepPlane r - 2 := (rail_plane _ _ _ hp).1
  have hb2 := step_bounds e 2
  have h4 : (4 : ℤ) ≤ e.step 2 + p 2 := by omega
  obtain ⟨hqx, hqy, hqz⟩ := eowTailBlock_high_z hq h4
  obtain ⟨axis, sign⟩ := e
  refine ⟨?_, hy, hz, ?_, ?_, ?_⟩ <;>
    (fin_cases axis <;> cases sign <;>
      simp_all [Tile.Geometry.Direction.step, Tile.Geometry.AxisSign.coefficient,
        Tile.Geometry.Position.translate])

/-- **The head never meets the arrival block.** They are separated by the whole
width of the body: the head lies at or east of `4 * width - 1` and the arrival
block at or west of `0`. -/
theorem eowHead_eowTailBlock_not_adjacent {width r : ℕ} (hw : 1 ≤ width)
    {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowHead width r) (hq : q ∈ eowTailBlock r) :
    ¬ Tile.Geometry.Adjacent p q := by
  have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
  have h1 := eowHead_x_lower width r hp
  have h2 := eowTailBlock_x_upper r hq
  simp only [columnBase] at h1
  refine not_adjacent_of_gap 0 (Or.inl ?_)
  omega

/-! ## 4. The plane window of the whole route

The route occupies exactly four planes, from the outward door down to the next
row's bump plane. This is the window every cross-route argument starts from. -/

/-- **Every cell of the route lies in one of its four planes.** -/
theorem eowRoute_y_bounds {width r : ℕ} {p : Tile.Geometry.Position 3}
    (hp : p ∈ eowRoute width r) :
    sweepPlane r - 2 ≤ p 1 ∧ p 1 ≤ sweepPlane r + 1 := by
  simp only [eowRoute, List.mem_append] at hp
  rcases hp with (hh | hr) | ht
  · simp only [eowHead, List.mem_map] at hh
    obtain ⟨t, ht, rfl⟩ := hh
    obtain ⟨a, b, c⟩ := t
    simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht
    simp only [placeOffset, Layout.pt_one]
    omega
  · have := (rail_plane _ _ _ hr).1
    omega
  · simp only [eowTailBlock, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    obtain ⟨a, b, c⟩ := t
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht
    simp only [placeOffset, Layout.pt_one]
    omega

/-! ## 5. Routes two or more rows apart

Disjointness and non-adjacency are **separate** facts here and are proved
separately, because they have different sources.

Disjointness is a plane-window fact: the route of row `r` occupies
`[sweepPlane r - 2, sweepPlane r + 1]`, the route of row `s ≥ r + 2` occupies a
window whose top is at most `sweepPlane r - 3`, and the two are disjoint.

Non-adjacency is **not** a consequence of that. At gap exactly two the windows
*touch*: `sweepPlane r - 3` and `sweepPlane r - 2` are adjacent planes, so the
absence of contact is a statement about which cells actually sit on those two
boundary planes. The later route's top plane carries only its outward door and
the first staircase cell, at the two lanes `columnBase width` and
`columnBase width + 1`; and the earlier route places neither cell facing them —
the first is the next row's hub, which must stay vacant, and the second is the
lane the staircase deliberately skips. Those two vacancies are what close the
gap-two case. -/

/-- The cell one lane east of the next row's end-of-word hub is never placed.
Together with `EowRoute.hnext_not_mem` this is what makes routes two rows apart
non-adjacent: these are exactly the two cells that would face the later route's
top plane. -/
theorem eastOfHub_not_mem (width r : ℕ) (hw : 1 ≤ width) :
    pt (columnBase width + 1) (sweepPlane r - 2) 0 ∉ eowRoute width r := by
  have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
  intro hmem
  simp only [eowRoute, List.mem_append] at hmem
  rcases hmem with (hh | hr) | ht
  · simp only [eowHead, List.mem_map] at hh
    obtain ⟨t, ht', heq⟩ := hh
    obtain ⟨a, b, c⟩ := t
    rw [placeOffset, pt_eq_iff] at heq
    simp only [columnBase, sweepPlane] at heq
    simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht'
    omega
  · have h5 := (rail_plane _ _ _ hr).2
    simp only [Layout.pt_two] at h5
    omega
  · simp only [eowTailBlock, List.mem_map] at ht
    obtain ⟨t, ht', heq⟩ := ht
    obtain ⟨a, b, c⟩ := t
    rw [placeOffset, pt_eq_iff] at heq
    simp only [columnBase, sweepPlane, Nat.cast_zero, mul_zero, zero_add] at heq
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht'
    omega

/-- **The top plane of a route carries only the door and the first staircase
cell.** These are the only cells another route could face from above. -/
theorem eowRoute_topPlane (width s : ℕ) {q : Tile.Geometry.Position 3}
    (hq : q ∈ eowRoute width s) (htop : q 1 = sweepPlane s + 1) :
    (q 0 = columnBase width ∨ q 0 = columnBase width + 1) ∧ q 2 = 0 := by
  simp only [eowRoute, List.mem_append] at hq
  rcases hq with (hh | hr) | ht
  · simp only [eowHead, List.mem_map] at hh
    obtain ⟨t, ht', rfl⟩ := hh
    obtain ⟨a, b, c⟩ := t
    simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht'
    simp only [placeOffset, Layout.pt_zero, Layout.pt_one, Layout.pt_two] at htop ⊢
    omega
  · have h := (rail_plane _ _ _ hr).1
    omega
  · simp only [eowTailBlock, List.mem_map] at ht
    obtain ⟨t, ht', rfl⟩ := ht
    obtain ⟨a, b, c⟩ := t
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht'
    simp only [placeOffset, Layout.pt_one] at htop
    omega

/-- **Routes two or more rows apart share no cell.** A plane-window argument:
the later route's whole window lies strictly below the earlier route's. -/
theorem eowRoute_disjoint_of_row_gap {width r s : ℕ} (hgap : r + 2 ≤ s)
    {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowRoute width r) (hq : q ∈ eowRoute width s) : p ≠ q := by
  intro h
  subst h
  have h1 := eowRoute_y_bounds hp
  have h2 := eowRoute_y_bounds hq
  simp only [sweepPlane] at h1 h2
  omega

/-- **Routes two or more rows apart are not even adjacent.** At gap three or
more the plane windows are two apart and the window argument suffices; at gap
exactly two they touch, and the contact is excluded by the two vacancies
`EowRoute.hnext_not_mem` and `eastOfHub_not_mem` at the facing lanes. -/
theorem eowRoute_not_adjacent_of_row_gap {width r s : ℕ} (hw : 1 ≤ width)
    (hgap : r + 2 ≤ s) {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowRoute width r) (hq : q ∈ eowRoute width s) :
    ¬ Tile.Geometry.Adjacent p q := by
  have hy1 := eowRoute_y_bounds hp
  have hy2 := eowRoute_y_bounds hq
  have hgz : (r : ℤ) + 2 ≤ (s : ℤ) := by exact_mod_cast hgap
  rcases Nat.lt_or_ge (r + 2) s with h3 | h2
  · -- three or more rows apart: the plane windows are two apart
    have h3z : (r : ℤ) + 3 ≤ (s : ℤ) := by exact_mod_cast h3
    refine not_adjacent_of_gap 1 (Or.inl ?_)
    simp only [sweepPlane] at hy1 hy2
    omega
  · -- exactly two rows apart: the windows touch, so use the facing lanes
    have hs : s = r + 2 := by omega
    subst hs
    intro hadj
    rw [position_adjacent_iff] at hadj
    simp only [OffContact] at hadj
    have hsp : sweepPlane (r + 2) = sweepPlane r - 4 := by
      simp only [sweepPlane]
      push_cast
      ring
    have hpy : p 1 = sweepPlane r - 2 := by omega
    have hqy : q 1 = sweepPlane (r + 2) + 1 := by omega
    obtain ⟨hqx, hqz⟩ := eowRoute_topPlane width (r + 2) hq hqy
    have hx : p 0 = q 0 := by omega
    have hz : p 2 = 0 := by omega
    rcases hqx with hqx | hqx
    · refine hnext_not_mem width r hw ?_
      have hpe : p = armCell width (r + 1) := by
        rw [armCell, sweepPlane_succ]
        funext k
        fin_cases k <;> simp <;> omega
      exact hpe ▸ hp
    · refine eastOfHub_not_mem width r hw ?_
      have hpe : p = pt (columnBase width + 1) (sweepPlane r - 2) 0 := by
        funext k
        fin_cases k <;> simp <;> omega
      exact hpe ▸ hp


/-! ## 6. Contacts between a route and its successor

Row `r + 1`'s route is row `r`'s shifted two planes inward, so in row `r`'s
frame every next-row offset is its own offset with the plane lowered by two.
That single shift is `succOffset`, and `Classifier.consecutiveRow_adjacent_iff`
is what licenses it. -/

/-- A next-row head offset, read in the current row's frame: the same offset two
planes lower. -/
def succOffset (k : Fin 38) : ℤ × ℤ × ℤ :=
  ((headOffset k).1, (headOffset k).2.1 - 2, (headOffset k).2.2)

/-- Contact between a head cell of row `r` and a head cell of row `r + 1`,
reduced to offsets in row `r`'s frame. -/
theorem headCell_succ_contact_iff (width r : ℕ) (a b : Fin 38) :
    Tile.Geometry.Adjacent (headCell width r a) (headCell width (r + 1) b) ↔
      OffContact (headOffset a) (succOffset b) :=
  (consecutiveRow_adjacent_iff width r (headOffset a) (headOffset b)).trans
    (offsetAdjacent_iff _ _)

/-- **The successor contact pairs.** Twelve pairs, all between the two heads,
and all width-independent. -/
def SuccPairs (a b : Fin 38) : Prop :=
  ((a : ℕ) = 1 ∧ (b : ℕ) = 2) ∨ ((a : ℕ) = 4 ∧ (b : ℕ) = 3) ∨
  ((a : ℕ) = 6 ∧ (b : ℕ) = 3) ∨ ((a : ℕ) = 6 ∧ (b : ℕ) = 5) ∨
  ((a : ℕ) = 8 ∧ (b : ℕ) = 5) ∨ ((a : ℕ) = 8 ∧ (b : ℕ) = 7) ∨
  ((a : ℕ) = 10 ∧ (b : ℕ) = 5) ∨ ((a : ℕ) = 11 ∧ (b : ℕ) = 4) ∨
  ((a : ℕ) = 12 ∧ (b : ℕ) = 1) ∨ ((a : ℕ) = 22 ∧ (b : ℕ) = 5) ∨
  ((a : ℕ) = 23 ∧ (b : ℕ) = 4) ∨ ((a : ℕ) = 24 ∧ (b : ℕ) = 1)

/-! ### Successor slices

One private lemma per phase of the earlier row, each deciding all thirty-eight
phases of the later row. Uniform role, so no individual docstrings; only the
assembly is public. -/

private theorem ss0 (b : Fin 38) :
    OffContact (headOffset 0) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss1 (b : Fin 38) :
    OffContact (headOffset 1) (succOffset b) ↔ (b : ℕ) = 2 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss2 (b : Fin 38) :
    OffContact (headOffset 2) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss3 (b : Fin 38) :
    OffContact (headOffset 3) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss4 (b : Fin 38) :
    OffContact (headOffset 4) (succOffset b) ↔ (b : ℕ) = 3 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss5 (b : Fin 38) :
    OffContact (headOffset 5) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss6 (b : Fin 38) :
    OffContact (headOffset 6) (succOffset b) ↔ ((b : ℕ) = 3 ∨ (b : ℕ) = 5) := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss7 (b : Fin 38) :
    OffContact (headOffset 7) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss8 (b : Fin 38) :
    OffContact (headOffset 8) (succOffset b) ↔ ((b : ℕ) = 5 ∨ (b : ℕ) = 7) := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss9 (b : Fin 38) :
    OffContact (headOffset 9) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss10 (b : Fin 38) :
    OffContact (headOffset 10) (succOffset b) ↔ (b : ℕ) = 5 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss11 (b : Fin 38) :
    OffContact (headOffset 11) (succOffset b) ↔ (b : ℕ) = 4 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss12 (b : Fin 38) :
    OffContact (headOffset 12) (succOffset b) ↔ (b : ℕ) = 1 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss13 (b : Fin 38) :
    OffContact (headOffset 13) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss14 (b : Fin 38) :
    OffContact (headOffset 14) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss15 (b : Fin 38) :
    OffContact (headOffset 15) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss16 (b : Fin 38) :
    OffContact (headOffset 16) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss17 (b : Fin 38) :
    OffContact (headOffset 17) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss18 (b : Fin 38) :
    OffContact (headOffset 18) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss19 (b : Fin 38) :
    OffContact (headOffset 19) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss20 (b : Fin 38) :
    OffContact (headOffset 20) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss21 (b : Fin 38) :
    OffContact (headOffset 21) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss22 (b : Fin 38) :
    OffContact (headOffset 22) (succOffset b) ↔ (b : ℕ) = 5 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss23 (b : Fin 38) :
    OffContact (headOffset 23) (succOffset b) ↔ (b : ℕ) = 4 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss24 (b : Fin 38) :
    OffContact (headOffset 24) (succOffset b) ↔ (b : ℕ) = 1 := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss25 (b : Fin 38) :
    OffContact (headOffset 25) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss26 (b : Fin 38) :
    OffContact (headOffset 26) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss27 (b : Fin 38) :
    OffContact (headOffset 27) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss28 (b : Fin 38) :
    OffContact (headOffset 28) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss29 (b : Fin 38) :
    OffContact (headOffset 29) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss30 (b : Fin 38) :
    OffContact (headOffset 30) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss31 (b : Fin 38) :
    OffContact (headOffset 31) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss32 (b : Fin 38) :
    OffContact (headOffset 32) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss33 (b : Fin 38) :
    OffContact (headOffset 33) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss34 (b : Fin 38) :
    OffContact (headOffset 34) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss35 (b : Fin 38) :
    OffContact (headOffset 35) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss36 (b : Fin 38) :
    OffContact (headOffset 36) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

private theorem ss37 (b : Fin 38) :
    OffContact (headOffset 37) (succOffset b) ↔ False := by
  fin_cases b <;> simp [OffContact, headOffset, succOffset, eowHeadOffsets]

/-- **The exhaustive successor classifier.** For *arbitrary* phases of the two
heads, a cell of row `r`'s head is adjacent to a cell of row `r + 1`'s head
exactly when the pair is on the audited twelve-entry ledger. All `38 x 38`
ordered pairs are decided; there is no ordering hypothesis, because the two
phases live in different rows. -/
theorem succ_contact_iff (width r : ℕ) (a b : Fin 38) :
    Tile.Geometry.Adjacent (headCell width r a) (headCell width (r + 1) b) ↔
      SuccPairs a b := by
  rw [headCell_succ_contact_iff]
  fin_cases a
  · exact (ss0 b).trans (by simp [SuccPairs])
  · exact (ss1 b).trans (by simp [SuccPairs])
  · exact (ss2 b).trans (by simp [SuccPairs])
  · exact (ss3 b).trans (by simp [SuccPairs])
  · exact (ss4 b).trans (by simp [SuccPairs])
  · exact (ss5 b).trans (by simp [SuccPairs])
  · exact (ss6 b).trans (by simp [SuccPairs])
  · exact (ss7 b).trans (by simp [SuccPairs])
  · exact (ss8 b).trans (by simp [SuccPairs])
  · exact (ss9 b).trans (by simp [SuccPairs])
  · exact (ss10 b).trans (by simp [SuccPairs])
  · exact (ss11 b).trans (by simp [SuccPairs])
  · exact (ss12 b).trans (by simp [SuccPairs])
  · exact (ss13 b).trans (by simp [SuccPairs])
  · exact (ss14 b).trans (by simp [SuccPairs])
  · exact (ss15 b).trans (by simp [SuccPairs])
  · exact (ss16 b).trans (by simp [SuccPairs])
  · exact (ss17 b).trans (by simp [SuccPairs])
  · exact (ss18 b).trans (by simp [SuccPairs])
  · exact (ss19 b).trans (by simp [SuccPairs])
  · exact (ss20 b).trans (by simp [SuccPairs])
  · exact (ss21 b).trans (by simp [SuccPairs])
  · exact (ss22 b).trans (by simp [SuccPairs])
  · exact (ss23 b).trans (by simp [SuccPairs])
  · exact (ss24 b).trans (by simp [SuccPairs])
  · exact (ss25 b).trans (by simp [SuccPairs])
  · exact (ss26 b).trans (by simp [SuccPairs])
  · exact (ss27 b).trans (by simp [SuccPairs])
  · exact (ss28 b).trans (by simp [SuccPairs])
  · exact (ss29 b).trans (by simp [SuccPairs])
  · exact (ss30 b).trans (by simp [SuccPairs])
  · exact (ss31 b).trans (by simp [SuccPairs])
  · exact (ss32 b).trans (by simp [SuccPairs])
  · exact (ss33 b).trans (by simp [SuccPairs])
  · exact (ss34 b).trans (by simp [SuccPairs])
  · exact (ss35 b).trans (by simp [SuccPairs])
  · exact (ss36 b).trans (by simp [SuccPairs])
  · exact (ss37 b).trans (by simp [SuccPairs])


/-- Contact between the two heads, oriented, reduced to offsets in row `r`'s
frame. This is `Classifier.oriented_consecutiveRow_iff`. -/
theorem headCell_succ_oriented_iff (width r : ℕ) (a b : Fin 38)
    (e : Tile.Geometry.Direction 3) :
    headCell width (r + 1) b =
        Tile.Geometry.Position.translate e.step (headCell width r a) ↔
      offsetPoint (succOffset b) =
        Tile.Geometry.Position.translate e.step (offsetPoint (headOffset a)) :=
  oriented_consecutiveRow_iff width r (headOffset a) (headOffset b) e

/-- **The oriented successor ledger.** Each of the twelve contacts together with
the direction carrying the earlier row's cell to the later row's. Four are
inward `-y` steps, two are west `-x` steps, and the remaining six are the `∓z`
micro-steps by which the blocker loop passes the next row's staircase. -/
def SuccLedger (a b : Fin 38) (d : Tile.Geometry.Direction 3) : Prop :=
  ((a : ℕ) = 1 ∧ (b : ℕ) = 2 ∧ d = inStep) ∨
  ((a : ℕ) = 4 ∧ (b : ℕ) = 3 ∧ d = inStep) ∨
  ((a : ℕ) = 6 ∧ (b : ℕ) = 3 ∧ d = westStep) ∨
  ((a : ℕ) = 6 ∧ (b : ℕ) = 5 ∧ d = inStep) ∨
  ((a : ℕ) = 8 ∧ (b : ℕ) = 5 ∧ d = westStep) ∨
  ((a : ℕ) = 8 ∧ (b : ℕ) = 7 ∧ d = inStep) ∨
  ((a : ℕ) = 10 ∧ (b : ℕ) = 5 ∧ d = downStep) ∨
  ((a : ℕ) = 11 ∧ (b : ℕ) = 4 ∧ d = downStep) ∨
  ((a : ℕ) = 12 ∧ (b : ℕ) = 1 ∧ d = downStep) ∨
  ((a : ℕ) = 22 ∧ (b : ℕ) = 5 ∧ d = upStep) ∨
  ((a : ℕ) = 23 ∧ (b : ℕ) = 4 ∧ d = upStep) ∨
  ((a : ℕ) = 24 ∧ (b : ℕ) = 1 ∧ d = upStep)

/-- **The pair-to-direction theorem for the successor ledger.** -/
theorem succ_ledger_dir (width r : ℕ) {a b : Fin 38}
    {d : Tile.Geometry.Direction 3} (h : SuccLedger a b d) :
    headCell width (r + 1) b =
      Tile.Geometry.Position.translate d.step (headCell width r a) := by
  simp only [SuccLedger] at h
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
    ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
    ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · obtain rfl : a = 1 := Fin.ext h1
    obtain rfl : b = 2 := Fin.ext h2
    rw [headCell_succ_oriented_iff, inStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 4 := Fin.ext h1
    obtain rfl : b = 3 := Fin.ext h2
    rw [headCell_succ_oriented_iff, inStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 6 := Fin.ext h1
    obtain rfl : b = 3 := Fin.ext h2
    rw [headCell_succ_oriented_iff, westStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 6 := Fin.ext h1
    obtain rfl : b = 5 := Fin.ext h2
    rw [headCell_succ_oriented_iff, inStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 8 := Fin.ext h1
    obtain rfl : b = 5 := Fin.ext h2
    rw [headCell_succ_oriented_iff, westStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 8 := Fin.ext h1
    obtain rfl : b = 7 := Fin.ext h2
    rw [headCell_succ_oriented_iff, inStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 10 := Fin.ext h1
    obtain rfl : b = 5 := Fin.ext h2
    rw [headCell_succ_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 11 := Fin.ext h1
    obtain rfl : b = 4 := Fin.ext h2
    rw [headCell_succ_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 12 := Fin.ext h1
    obtain rfl : b = 1 := Fin.ext h2
    rw [headCell_succ_oriented_iff, downStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 22 := Fin.ext h1
    obtain rfl : b = 5 := Fin.ext h2
    rw [headCell_succ_oriented_iff, upStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 23 := Fin.ext h1
    obtain rfl : b = 4 := Fin.ext h2
    rw [headCell_succ_oriented_iff, upStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]
  · obtain rfl : a = 24 := Fin.ext h1
    obtain rfl : b = 1 := Fin.ext h2
    rw [headCell_succ_oriented_iff, upStep_step]
    funext k
    fin_cases k <;>
      simp [headOffset, succOffset, eowHeadOffsets, offsetPoint,
        Tile.Geometry.Position.translate]

-- As in the internal case, a pair with a ledger entry forces the direction.
private theorem succDir_forces {width r : ℕ} {a b : Fin 38}
    {d d₀ : Tile.Geometry.Direction 3}
    (h : headCell width (r + 1) b =
      Tile.Geometry.Position.translate d.step (headCell width r a))
    (hd₀ : SuccLedger a b d₀) : SuccLedger a b d := by
  have hdd : d = d₀ :=
    Tile.Geometry.Adjacent.direction_unique h (succ_ledger_dir width r hd₀)
  subst hdd
  exact hd₀

/-- **The exact oriented successor classifier.** As in the internal case the
undirected classifier supplies the pair and `direction_unique` forces the
direction; no second direction table and no second uniqueness theorem. -/
theorem succ_oriented_iff (width r : ℕ) (a b : Fin 38)
    (d : Tile.Geometry.Direction 3) :
    headCell width (r + 1) b =
        Tile.Geometry.Position.translate d.step (headCell width r a) ↔
      SuccLedger a b d := by
  refine ⟨fun h => ?_, succ_ledger_dir width r⟩
  have hpair : SuccPairs a b := (succ_contact_iff width r a b).mp ⟨d, h⟩
  simp only [SuccPairs] at hpair
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b inStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b inStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b westStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b inStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b westStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b inStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b downStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b downStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b downStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b upStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b upStep)
  · exact succDir_forces h
      (by simp [SuccLedger, h1, h2] : SuccLedger a b upStep)

/-! ## 7. Self-contacts of the rail and of the arrival block

The two blocks that are not the head contribute no nonconsecutive contact at
all, and each for its own structural reason. -/

/-- **The rail touches itself only along its own edges.** Two rail cells are
adjacent exactly when their indices are consecutive, because the rail is
strictly monotone in the lane coordinate and constant in the other two. There is
no nonconsecutive rail self-contact to seal. -/
theorem railCell_contact_iff (c y : ℤ) (i j : ℕ) :
    Tile.Geometry.Adjacent (railCell c y i) (railCell c y j) ↔
      ((j : ℤ) = (i : ℤ) + 1 ∨ (i : ℤ) = (j : ℤ) + 1) := by
  rw [position_adjacent_iff]
  simp only [railCell, OffContact, Layout.pt_zero, Layout.pt_one, Layout.pt_two]
  constructor
  · rintro (⟨h, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩) <;> omega
  · intro h
    refine Or.inl ⟨by omega, ?_, ?_⟩ <;> trivial

/-- The offset of arrival phase `k`, a non-dependent lookup into the constant
seven-entry table. -/
def tailOffset (k : Fin 7) : ℤ × ℤ × ℤ := eowTailOffsets.getD (k : ℕ) (0, 0, 0)

/-- The bridge from the arrival lookup to list indexing, under the bound. -/
theorem tailOffset_eq_getElem (k : Fin 7) :
    tailOffset k = eowTailOffsets[(k : ℕ)]'(by simp) :=
  List.getD_eq_getElem eowTailOffsets (0, 0, 0) (by simp)

/-- The arrival cell at phase `k`. -/
def tailCell (r : ℕ) (k : Fin 7) : Tile.Geometry.Position 3 :=
  placeOffset 0 r (tailOffset k)

/-- The arrival block is exactly its seven phases. -/
theorem mem_eowTailBlock_iff (r : ℕ) (p : Tile.Geometry.Position 3) :
    p ∈ eowTailBlock r ↔ ∃ k : Fin 7, tailCell r k = p := by
  simp only [eowTailBlock, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨n, hn, hp⟩ := List.mem_iff_getElem.mp ht
    have hn' : n < 7 := by simpa using hn
    refine ⟨⟨n, hn'⟩, ?_⟩
    rw [tailCell, tailOffset, List.getD_eq_getElem _ _ (by simpa using hn')]
    exact congrArg _ hp
  · rintro ⟨k, rfl⟩
    refine ⟨tailOffset k, ?_, rfl⟩
    rw [tailOffset, List.getD_eq_getElem _ _ (by simp)]
    exact List.getElem_mem _

/-- Every arrival cell lies in the route's bump plane. -/
theorem tailCell_plane (r : ℕ) (k : Fin 7) : tailCell r k 1 = sweepPlane r - 2 := by
  fin_cases k <;>
    simp [tailCell, tailOffset, eowTailOffsets, placeOffset] <;> omega

/-- **The arrival block touches itself only along its own edges.** The descent
is monotone in the micro-height and the two arrival cells are monotone in the
lane, so consecutive phases are the only contacts; there is no nonconsecutive
arrival self-contact to seal. -/
theorem tailCell_contact_iff (r : ℕ) (a b : Fin 7) :
    Tile.Geometry.Adjacent (tailCell r a) (tailCell r b) ↔
      ((b : ℕ) = (a : ℕ) + 1 ∨ (a : ℕ) = (b : ℕ) + 1) := by
  rw [position_adjacent_iff]
  fin_cases a <;> fin_cases b <;>
    simp [OffContact, tailCell, tailOffset, eowTailOffsets, placeOffset,
      columnBase] <;> omega

/-! ## 8. Adjacent routes never share a cell

The nine block pairs split into two kinds. The head-versus-head case is the
staircase invariant of `EowRoute.lean`: the next row's head is this one shifted
two planes inward, and no lane carries two planes differing by two. Every other
pair is separated outright by a coordinate window, though not all by the same
one: the later route's rail and arrival block lie at least two planes below the
lowest plane the earlier route occupies; the earlier rail sits at micro-height
five while the later head meets the earlier rail's plane only in its own sweep
plane, at height zero; and the earlier arrival block lies west of the whole body
while the later head lies east of it. -/

/-- Head cells in a route's own sweep plane sit at micro-height zero: that plane
carries only the last exit, the hub, and the first two staircase lanes. -/
theorem eowHead_ownPlane {width s : ℕ} {q : Tile.Geometry.Position 3}
    (hq : q ∈ eowHead width s) (h : q 1 = sweepPlane s) : q 2 = 0 := by
  simp only [eowHead, List.mem_map] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  obtain ⟨a, b, c⟩ := t
  simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_one, Layout.pt_two] at h ⊢
  omega

/-- **Routes of consecutive rows share no cell.** -/
theorem eowRoute_disjoint_succ {width r : ℕ} (hw : 1 ≤ width)
    {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowRoute width r) (hq : q ∈ eowRoute width (r + 1)) : p ≠ q := by
  have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
  have hsp : sweepPlane (r + 1) = sweepPlane r - 2 := sweepPlane_succ r
  intro hpq
  subst hpq
  simp only [eowRoute, List.mem_append] at hp hq
  rcases hp with (hph | hpr) | hpt <;> rcases hq with (hqh | hqr) | hqt
  -- head versus head: the staircase invariant
  · simp only [eowHead, List.mem_map] at hph hqh
    obtain ⟨t, ht, hteq⟩ := hph
    obtain ⟨u, hu, hueq⟩ := hqh
    obtain ⟨a1, a2, a3⟩ := t
    obtain ⟨b1, b2, b3⟩ := u
    rw [← hueq] at hteq
    rw [placeOffset, placeOffset, pt_eq_iff] at hteq
    simp only [hsp] at hteq
    exact eowHeadOffsets_lane_planes a1 a2 a3 b1 b2 b3 ht hu (by omega) (by omega)
      (by omega)
  -- everything else is a coordinate window
  · have h1 := (rail_plane _ _ _ hqr).1
    have h2 := eowHead_x_lower width r hph
    have h3 := eowRoute_y_bounds
      (by simp only [eowRoute, List.mem_append]; exact Or.inl (Or.inl hph))
    omega
  · have h1 := eowTailBlock_x_upper (r + 1) hqt
    have h2 := eowHead_x_lower width r hph
    simp only [columnBase] at h2
    omega
  · have h5 := (rail_plane _ _ _ hpr).2
    have hy := (rail_plane _ _ _ hpr).1
    have := eowHead_ownPlane hqh (by omega)
    omega
  · have h1 := (rail_plane _ _ _ hpr).1
    have h2 := (rail_plane _ _ _ hqr).1
    omega
  · have h1 := (rail_plane _ _ _ hpr).2
    have h2 := eowTailBlock_z_upper (r + 1) hqt
    omega
  · have h1 := eowTailBlock_x_upper r hpt
    have h2 := eowHead_x_lower width (r + 1) hqh
    simp only [columnBase] at h2
    omega
  · have h1 := (rail_plane _ _ _ hqr).2
    have h2 := eowTailBlock_z_upper r hpt
    omega
  · simp only [eowTailBlock, List.mem_map] at hpt hqt
    obtain ⟨t, ht, hteq⟩ := hpt
    obtain ⟨u, hu, hueq⟩ := hqt
    obtain ⟨a1, a2, a3⟩ := t
    obtain ⟨b1, b2, b3⟩ := u
    rw [← hueq] at hteq
    rw [placeOffset, placeOffset, pt_eq_iff] at hteq
    simp only [hsp] at hteq
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht hu
    omega

/-! ## 9. The route-wide contact classification

The head classifier of section 2 quantifies two phases of `eowHead`. This
section is what makes it a statement about the **whole** `eowRoute`: it shows
that the other two blocks contribute no contact of their own beyond their route
edges, and that the three cross-block pairs contribute only the two block
boundaries. Every remaining contact of the route is then a head-versus-head
contact, where `internal_contact_iff` decides it exactly against the fifteen
entries.

Nothing here is prose: each of the five situations — seven oriented
alternatives, counting each boundary in both orientations — is a theorem, and
`eowRoute_contact_cases` is their assembly. -/

/-- **Every contact of a route falls into one of seven alternatives**: three
same-block cases — both cells in the head, both in the rail, both in the arrival
block — and the two block boundaries, each in two orientations. (Informally one
groups the two orientations of a boundary, giving five *situations*; the
conclusion below has seven disjuncts.)

The three cross-block cases are settled by section 3 — the head reaches the rail
only at the seal, the rail reaches the arrival block only at the top of the
descent, and the head never reaches the arrival block at all — so the
boundaries are pinned to explicit coordinates rather than merely named. -/
theorem eowRoute_contact_cases {width r : ℕ} (hw : 1 ≤ width)
    {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowRoute width r) (hq : q ∈ eowRoute width r)
    (hadj : Tile.Geometry.Adjacent p q) :
    (p ∈ eowHead width r ∧ q ∈ eowHead width r) ∨
      (p ∈ eowRail width r ∧ q ∈ eowRail width r) ∨
      (p ∈ eowTailBlock r ∧ q ∈ eowTailBlock r) ∨
      (p 0 = columnBase width + 5 ∧ q 0 = columnBase width + 4 ∧ p 2 = 5 ∧ q 2 = 5) ∨
      (q 0 = columnBase width + 5 ∧ p 0 = columnBase width + 4 ∧ p 2 = 5 ∧ q 2 = 5) ∨
      (p 0 = -2 ∧ q 0 = -2 ∧ p 2 = 5 ∧ q 2 = 4) ∨
      (p 0 = -2 ∧ q 0 = -2 ∧ p 2 = 4 ∧ q 2 = 5) := by
  simp only [eowRoute, List.mem_append] at hp hq
  rcases hp with (hph | hpr) | hpt <;> rcases hq with (hqh | hqr) | hqt
  · exact Or.inl ⟨hph, hqh⟩
  · obtain ⟨h1, -, h3, h4, -, h6⟩ := eowHead_eowRail_contact hph hqr hadj
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h4, h3, h6⟩)))
  · exact absurd hadj (eowHead_eowTailBlock_not_adjacent hw hph hqt)
  · obtain ⟨h1, -, h3, h4, -, h6⟩ := eowHead_eowRail_contact hqh hpr hadj.symm
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h4, h6, h3⟩))))
  · exact Or.inr (Or.inl ⟨hpr, hqr⟩)
  · obtain ⟨h1, -, h3, h4, -, h6⟩ := eowRail_eowTailBlock_contact hpr hqt hadj
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h4, h3, h6⟩)))))
  · exact absurd hadj.symm (eowHead_eowTailBlock_not_adjacent hw hqh hpt)
  · obtain ⟨h1, -, h3, h4, -, h6⟩ := eowRail_eowTailBlock_contact hqr hpt hadj.symm
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, h1, h6, h3⟩)))))
  · exact Or.inr (Or.inr (Or.inl ⟨hpt, hqt⟩))

/-! ## 10. The route as an indexed list, and the exact route ledger

The classification above is stated blockwise. This section indexes the whole
route and turns it into a single `iff`, which is the form a consumer can use
mechanically: for `i < j`, the two cells are adjacent **exactly** when they are
consecutive on the route or when both indices lie in the head and form one of
the fifteen audited pairs. Nothing is left to prose. -/

/-- The cell of the route at an index, as a non-dependent lookup. -/
def routeCell (width r : ℕ) (i : ℕ) : Tile.Geometry.Position 3 :=
  (eowRoute width r).getD i (pt 0 0 0)

/-- Route indices below thirty-eight are head phases. -/
theorem routeCell_head (width r : ℕ) {i : ℕ} (h : i < 38) :
    routeCell width r i = headCell width r ⟨i, h⟩ := by
  have hlen : i < (eowRoute width r).length := by simp; omega
  rw [routeCell, List.getD_eq_getElem _ _ hlen]
  simp only [eowRoute]
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega)]
  simp only [eowHead, List.getElem_map, headCell, headOffset_eq_getElem]
  try rfl

/-- The next `4 * width + 7` indices are rail indices. -/
theorem routeCell_rail (width r : ℕ) {i : ℕ} (h1 : 38 ≤ i)
    (h2 : i < 38 + (4 * width + 7)) :
    routeCell width r i =
      railCell (columnBase width + 4) (sweepPlane r - 2) (i - 38) := by
  have hlen : i < (eowRoute width r).length := by simp; omega
  rw [routeCell, List.getD_eq_getElem _ _ hlen]
  simp only [eowRoute]
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  simp only [length_eowHead, eowRail, rail, List.getElem_map, List.getElem_range]

/-- The last seven indices are arrival phases. -/
theorem routeCell_tail (width r : ℕ) {i : ℕ} (h1 : 38 + (4 * width + 7) ≤ i)
    (h2 : i < 4 * width + 52) :
    routeCell width r i = tailCell r ⟨i - (38 + (4 * width + 7)), by omega⟩ := by
  have hlen : i < (eowRoute width r).length := by simp; omega
  rw [routeCell, List.getD_eq_getElem _ _ hlen]
  simp only [eowRoute]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [eowTailBlock, List.getElem_map, tailCell, tailOffset_eq_getElem]
  congr 2
  simp

/-- The seal is the only head phase in the east lane at the rail's height. -/
theorem headOffset_seal_unique (k : Fin 38) (hx : (headOffset k).1 = 5)
    (hz : (headOffset k).2.2 = 5) : (k : ℕ) = 37 := by
  fin_cases k <;> simp_all [headOffset, eowHeadOffsets]

/-- The top of the descent is the only arrival phase at micro-height four. -/
theorem tailOffset_top_unique (k : Fin 7) (hz : (tailOffset k).2.2 = 4) :
    (k : ℕ) = 0 := by
  fin_cases k <;> simp_all [tailOffset, eowTailOffsets]

/-- **The exact route ledger, by index.** For arbitrary indices `i < j` of one
end-of-word route, the two cells are grid-adjacent **if and only if** they are
consecutive on the route, or they form one of the fifteen audited head pairs —
and being on that ledger already forces both indices into the head, so no
separate bound appears in the statement.

Both directions are proved. The forward direction consumes the blockwise
classification of section 9 together with the three self-contact classifiers and
the two uniqueness facts above, which pin each block boundary to a single index
pair. The reverse direction consumes `EowRoute.isChain_eowRoute` for the
consecutive case and `internal_contact_iff` for the ledger case.

This is the statement that lets a consumer separate route edges, which must
bond, from extra contacts, which must be sealed — with no residual prose. -/
theorem routeCell_contact_iff {width r : ℕ} (hw : 1 ≤ width) {i j : ℕ}
    (hi : i < 4 * width + 52) (hj : j < 4 * width + 52) (hij : i < j) :
    Tile.Geometry.Adjacent (routeCell width r i) (routeCell width r j) ↔
      (j = i + 1 ∨ InternalPairsIdx i j) := by
  constructor
  · intro hadj
    rcases Nat.lt_or_ge i 38 with hi38 | hi38
    · rcases Nat.lt_or_ge j 38 with hj38 | hj38
      · rcases Nat.lt_or_ge (i + 1) j with hgap | hcons
        · rw [routeCell_head width r hi38, routeCell_head width r hj38] at hadj
          exact Or.inr (internalPairsIdx_of
            ((internal_contact_iff width r ⟨i, hi38⟩ ⟨j, hj38⟩ (by simpa using hgap)).mp hadj))
        · exact Or.inl (by omega)
      · rcases Nat.lt_or_ge j (38 + (4 * width + 7)) with hjr | hjr
        · have hpH : headCell width r ⟨i, hi38⟩ ∈ eowHead width r :=
            (mem_eowHead_iff width r _).mpr ⟨⟨i, hi38⟩, rfl⟩
          have hqR : railCell (columnBase width + 4) (sweepPlane r - 2) (j - 38)
              ∈ eowRail width r :=
            (mem_rail_iff _ _ (4 * width + 7) _).mpr ⟨j - 38, by omega, rfl⟩
          rw [routeCell_head width r hi38, routeCell_rail width r hj38 hjr] at hadj
          obtain ⟨hx, -, hz, hqx, -, -⟩ := eowHead_eowRail_contact hpH hqR hadj
          refine Or.inl ?_
          have hi37 : i = 37 := by
            have h1 : (headOffset ⟨i, hi38⟩).1 = 5 := by
              simp only [headCell, placeOffset, Layout.pt_zero] at hx; omega
            have h2 : (headOffset ⟨i, hi38⟩).2.2 = 5 := by
              simp only [headCell, placeOffset, Layout.pt_two] at hz; omega
            simpa using headOffset_seal_unique ⟨i, hi38⟩ h1 h2
          have hj38' : j = 38 := by
            simp only [railCell, Layout.pt_zero] at hqx; omega
          omega
        · have hpH : headCell width r ⟨i, hi38⟩ ∈ eowHead width r :=
            (mem_eowHead_iff width r _).mpr ⟨⟨i, hi38⟩, rfl⟩
          have hqT : tailCell r ⟨j - (38 + (4 * width + 7)), by omega⟩
              ∈ eowTailBlock r := (mem_eowTailBlock_iff r _).mpr ⟨_, rfl⟩
          rw [routeCell_head width r hi38, routeCell_tail width r hjr hj] at hadj
          exact absurd hadj (eowHead_eowTailBlock_not_adjacent hw hpH hqT)
    · rcases Nat.lt_or_ge i (38 + (4 * width + 7)) with hir | hir
      · rcases Nat.lt_or_ge j (38 + (4 * width + 7)) with hjr | hjr
        · rw [routeCell_rail width r hi38 hir,
            routeCell_rail width r (by omega) hjr] at hadj
          have h := (railCell_contact_iff _ _ (i - 38) (j - 38)).mp hadj
          exact Or.inl (by omega)
        · have hpR : railCell (columnBase width + 4) (sweepPlane r - 2) (i - 38)
              ∈ eowRail width r :=
            (mem_rail_iff _ _ (4 * width + 7) _).mpr ⟨i - 38, by omega, rfl⟩
          have hqT : tailCell r ⟨j - (38 + (4 * width + 7)), by omega⟩
              ∈ eowTailBlock r := (mem_eowTailBlock_iff r _).mpr ⟨_, rfl⟩
          rw [routeCell_rail width r hi38 hir, routeCell_tail width r hjr hj] at hadj
          obtain ⟨hpx, -, -, -, -, hqz⟩ := eowRail_eowTailBlock_contact hpR hqT hadj
          refine Or.inl ?_
          have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
          have hie : i = 38 + (4 * width + 6) := by
            simp only [railCell, Layout.pt_zero, columnBase] at hpx
            omega
          have h0 : j - (38 + (4 * width + 7)) = 0 := by
            have h := tailOffset_top_unique ⟨j - (38 + (4 * width + 7)), by omega⟩
              (by simp only [tailCell, placeOffset, Layout.pt_two] at hqz; omega)
            simpa using h
          omega
      · rw [routeCell_tail width r hir hi, routeCell_tail width r (by omega) hj] at hadj
        have h : j - (38 + (4 * width + 7)) = (i - (38 + (4 * width + 7))) + 1 ∨
            i - (38 + (4 * width + 7)) = (j - (38 + (4 * width + 7))) + 1 := by
          simpa using (tailCell_contact_iff r _ _).mp hadj
        exact Or.inl (by omega)
  · rintro (rfl | hled)
    · have hchain := isChain_eowRoute width r
      have h := hchain.getElem i (by simp; omega)
      rw [routeCell, routeCell, List.getD_eq_getElem _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by simp; omega)]
      exact h
    · have hgapb := internalPairsIdx_gap hled
      have hj38 : j < 38 := hgapb.2
      have hi38 : i < 38 := by omega
      rw [routeCell_head width r hi38, routeCell_head width r hj38]
      exact (internal_contact_iff width r ⟨i, hi38⟩ ⟨j, hj38⟩
        (by simpa using hgapb.1)).mpr (internalPairs_of_idx hi38 hj38 hled)


/-! ## 11. The exact successor route ledger

Section 6 classifies contacts between the two **heads**. This section promotes
that to the whole routes: every other block pair is separated outright, so the
twelve head entries are the complete successor ledger.

The eight cross-block pairs are closed by three different windows, and it is
worth being exact about which, because no single one covers them all.

Whenever the later block is its rail or its arrival block, both lie in the plane
`sweepPlane (r+1) - 2`, which is two planes below the *lowest* plane the earlier
route reaches, so those pairs close on the plane coordinate alone.

The earlier-rail-versus-later-head pair does **not** have a uniform plane gap,
and the proof splits it on the later head's micro-height. A later head cell at
height four or more is, by `eowHead_high_z`, in that route's own bump plane
`sweepPlane (r+1) - 2` — two planes below the earlier rail — so it is separated
in `y`. A later head cell below height four is separated in `z` instead, since
the rail sits at height five.

The earlier-arrival-versus-later-head pair is separated in the lane coordinate:
the arrival block lies at or west of lane `0` and the later head at or east of
lane `4 * width - 1`. -/

/-- The successor pairs addressed by bare naturals: again a thin wrapper over
the single `SuccPairs` definition, not a second copy. -/
def SuccPairsIdx (i j : ℕ) : Prop :=
  ∃ a b : Fin 38, (a : ℕ) = i ∧ (b : ℕ) = j ∧ SuccPairs a b

/-- A listed successor pair has both indices inside the head. -/
theorem succPairsIdx_bounds {i j : ℕ} (h : SuccPairsIdx i j) : i < 38 ∧ j < 38 := by
  obtain ⟨a, b, rfl, rfl, -⟩ := h
  exact ⟨a.isLt, b.isLt⟩

/-- Eliminating the indexed successor form. -/
theorem succPairs_of_idx {i j : ℕ} (hi : i < 38) (hj : j < 38)
    (h : SuccPairsIdx i j) : SuccPairs ⟨i, hi⟩ ⟨j, hj⟩ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain rfl : a = ⟨i, hi⟩ := Fin.ext ha
  obtain rfl : b = ⟨j, hj⟩ := Fin.ext hb
  exact hab

/-- **The exact successor route ledger, by index.** For arbitrary indices of the
routes of two consecutive rows, the two cells are grid-adjacent **if and only
if** both indices lie in the heads and form one of the twelve audited pairs.

Both directions are proved: the reverse is `succ_contact_iff`, and the forward
direction eliminates the eight cross-block possibilities by the coordinate
windows named above before appealing to the same theorem. -/
theorem routeCell_succ_contact_iff {width r : ℕ} (hw : 1 ≤ width) {i j : ℕ}
    (hi : i < 4 * width + 52) (hj : j < 4 * width + 52) :
    Tile.Geometry.Adjacent (routeCell width r i) (routeCell width (r + 1) j) ↔
      SuccPairsIdx i j := by
  have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
  have hsp : sweepPlane (r + 1) = sweepPlane r - 2 := sweepPlane_succ r
  -- a rail cell's plane and micro-height are definitional
  have hRy : ∀ (c y : ℤ) (k : ℕ), railCell c y k 1 = y := fun _ _ _ => rfl
  have hRz : ∀ (c y : ℤ) (k : ℕ), railCell c y k 2 = 5 := fun _ _ _ => rfl
  constructor
  · intro hadj
    rcases Nat.lt_or_ge i 38 with hi38 | hi38
    · rcases Nat.lt_or_ge j 38 with hj38 | hj38
      · rw [routeCell_head width r hi38, routeCell_head width (r + 1) hj38] at hadj
        exact ⟨⟨i, hi38⟩, ⟨j, hj38⟩, rfl, rfl,
          (succ_contact_iff width r ⟨i, hi38⟩ ⟨j, hj38⟩).mp hadj⟩
      · exfalso
        have hpm : routeCell width r i ∈ eowRoute width r := by
          rw [routeCell, List.getD_eq_getElem _ _ (by simp; omega)]
          exact List.getElem_mem _
        have hpy := eowRoute_y_bounds hpm
        rcases Nat.lt_or_ge j (38 + (4 * width + 7)) with hjr | hjr
        · rw [routeCell_rail width (r + 1) hj38 hjr] at hadj
          have hq := hRy (columnBase width + 4) (sweepPlane (r + 1) - 2) (j - 38)
          exact not_adjacent_of_gap 1 (Or.inl (by omega)) hadj
        · rw [routeCell_tail width (r + 1) hjr hj] at hadj
          have hq := tailCell_plane (r + 1) ⟨j - (38 + (4 * width + 7)), by omega⟩
          exact not_adjacent_of_gap 1 (Or.inl (by omega)) hadj
    · exfalso
      rcases Nat.lt_or_ge i (38 + (4 * width + 7)) with hir | hir
      · rw [routeCell_rail width r hi38 hir] at hadj
        have hpy := hRy (columnBase width + 4) (sweepPlane r - 2) (i - 38)
        have hpz := hRz (columnBase width + 4) (sweepPlane r - 2) (i - 38)
        rcases Nat.lt_or_ge j 38 with hj38 | hj38
        · rw [routeCell_head width (r + 1) hj38] at hadj
          have hqm : headCell width (r + 1) ⟨j, hj38⟩ ∈ eowHead width (r + 1) :=
            (mem_eowHead_iff width (r + 1) _).mpr ⟨⟨j, hj38⟩, rfl⟩
          have hqy := eowRoute_y_bounds (p := headCell width (r + 1) ⟨j, hj38⟩)
            (by simp only [eowRoute, List.mem_append]; exact Or.inl (Or.inl hqm))
          by_cases hz4 : (4 : ℤ) ≤ headCell width (r + 1) ⟨j, hj38⟩ 2
          · obtain ⟨-, hqy2, -⟩ := eowHead_high_z hqm hz4
            exact not_adjacent_of_gap 1 (Or.inl (by omega)) hadj
          · exact not_adjacent_of_gap 2 (Or.inl (by omega)) hadj
        · rcases Nat.lt_or_ge j (38 + (4 * width + 7)) with hjr | hjr
          · rw [routeCell_rail width (r + 1) hj38 hjr] at hadj
            have hq := hRy (columnBase width + 4) (sweepPlane (r + 1) - 2) (j - 38)
            exact not_adjacent_of_gap 1 (Or.inl (by omega)) hadj
          · rw [routeCell_tail width (r + 1) hjr hj] at hadj
            have hqy := tailCell_plane (r + 1) ⟨j - (38 + (4 * width + 7)), by omega⟩
            exact not_adjacent_of_gap 1 (Or.inl (by omega)) hadj
      · rw [routeCell_tail width r hir hi] at hadj
        have hpm : tailCell r ⟨i - (38 + (4 * width + 7)), by omega⟩ ∈ eowTailBlock r :=
          (mem_eowTailBlock_iff r _).mpr ⟨_, rfl⟩
        have hpx := eowTailBlock_x_upper r hpm
        have hpz := eowTailBlock_z_upper r hpm
        have hpy := tailCell_plane r ⟨i - (38 + (4 * width + 7)), by omega⟩
        rcases Nat.lt_or_ge j 38 with hj38 | hj38
        · rw [routeCell_head width (r + 1) hj38] at hadj
          have hqx := eowHead_x_lower width (r + 1)
            ((mem_eowHead_iff width (r + 1) _).mpr ⟨⟨j, hj38⟩, rfl⟩)
          simp only [columnBase] at hqx
          exact not_adjacent_of_gap 0 (Or.inr (by omega)) hadj
        · rcases Nat.lt_or_ge j (38 + (4 * width + 7)) with hjr | hjr
          · rw [routeCell_rail width (r + 1) hj38 hjr] at hadj
            have hq := hRy (columnBase width + 4) (sweepPlane (r + 1) - 2) (j - 38)
            exact not_adjacent_of_gap 1 (Or.inl (by omega)) hadj
          · rw [routeCell_tail width (r + 1) hjr hj] at hadj
            have hqy := tailCell_plane (r + 1) ⟨j - (38 + (4 * width + 7)), by omega⟩
            exact not_adjacent_of_gap 1 (Or.inl (by omega)) hadj
  · intro h
    obtain ⟨hi38, hj38⟩ := succPairsIdx_bounds h
    rw [routeCell_head width r hi38, routeCell_head width (r + 1) hj38]
    exact (succ_contact_iff width r ⟨i, hi38⟩ ⟨j, hj38⟩).mpr (succPairs_of_idx hi38 hj38 h)


/-- The oriented successor ledger addressed by bare naturals: a thin existential
wrapper over the single `SuccLedger` definition, carrying the direction. As with
`InternalPairsIdx` and `SuccPairsIdx` there is no second copy of the clauses, so
nothing can drift. -/
def SuccLedgerIdx (i j : ℕ) (d : Tile.Geometry.Direction 3) : Prop :=
  ∃ a b : Fin 38, (a : ℕ) = i ∧ (b : ℕ) = j ∧ SuccLedger a b d

/-- A listed oriented successor pair has both indices inside the heads. -/
theorem succLedgerIdx_bounds {i j : ℕ} {d : Tile.Geometry.Direction 3}
    (h : SuccLedgerIdx i j d) : i < 38 ∧ j < 38 := by
  obtain ⟨a, b, rfl, rfl, -⟩ := h
  exact ⟨a.isLt, b.isLt⟩

/-- Eliminating the indexed oriented successor form. -/
theorem succLedger_of_idx {i j : ℕ} {d : Tile.Geometry.Direction 3}
    (hi : i < 38) (hj : j < 38) (h : SuccLedgerIdx i j d) :
    SuccLedger ⟨i, hi⟩ ⟨j, hj⟩ d := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain rfl : a = ⟨i, hi⟩ := Fin.ext ha
  obtain rfl : b = ⟨j, hj⟩ := Fin.ext hb
  exact hab

/-- **The exact oriented successor ledger, whole route by whole route.** For
arbitrary bounded route indices of two consecutive rows *and an arbitrary
direction*, the oriented contact equation holds exactly when the oriented
twelve-entry ledger names that direction for that index pair.

This is the whole-route form of `succ_oriented_iff`, which quantifies only head
phases. It introduces no new enumeration: the forward direction uses
`routeCell_succ_contact_iff` to place both indices in the heads — every
cross-block possibility having already been excluded there — and then appeals to
`succ_oriented_iff`; the reverse direction reads the bounds off the witness and
appeals to the same theorem. -/
theorem routeCell_succ_oriented_iff {width r : ℕ} (hw : 1 ≤ width) {i j : ℕ}
    (hi : i < 4 * width + 52) (hj : j < 4 * width + 52)
    (d : Tile.Geometry.Direction 3) :
    routeCell width (r + 1) j =
        Tile.Geometry.Position.translate d.step (routeCell width r i) ↔
      SuccLedgerIdx i j d := by
  constructor
  · intro h
    obtain ⟨hi38, hj38⟩ := succPairsIdx_bounds
      ((routeCell_succ_contact_iff hw hi hj).mp ⟨d, h⟩)
    rw [routeCell_head width r hi38, routeCell_head width (r + 1) hj38] at h
    exact ⟨⟨i, hi38⟩, ⟨j, hj38⟩, rfl, rfl,
      (succ_oriented_iff width r ⟨i, hi38⟩ ⟨j, hj38⟩ d).mp h⟩
  · intro h
    obtain ⟨hi38, hj38⟩ := succLedgerIdx_bounds h
    rw [routeCell_head width r hi38, routeCell_head width (r + 1) hj38]
    exact (succ_oriented_iff width r ⟨i, hi38⟩ ⟨j, hj38⟩ d).mpr
      (succLedger_of_idx hi38 hj38 h)


end EowContact
end CounterProbe
end Gadgets
end Tile
