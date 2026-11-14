/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Frame

@[expose] public section


/-!
# What can attach here, as a finite set

`System.CanAttach` is a proposition, and every protocol theorem that says "from
this configuration exactly one attachment is possible" has so far been proved by
taking an arbitrary attaching tile apart by hand.  Fifteen such theorems cost
real elaboration each and the construction needs hundreds.

At temperature one the question is finite and decidable.  A tile attaches at a
vacant cell exactly when *some* face of it bonds positively with an occupied
neighbour, so the attachable tiles at a cell are a `Finset` — a filter of the
tile set — and "exactly one attachment is possible" becomes an equation between
`Finset`s.

This file is that reflection, and nothing more.  It is the cheapest layer of the
frontier machinery and everything above it depends on getting this right:

* `supportDirs` — the faces along which a candidate would bond;
* `candidates` — the attachable tiles at a cell, `∅` if the cell is occupied;
* `canAttach_iff_mem_candidates` — the two agree, at temperature one;
* `Boundary` and `candidates_eq_empty_of_not_boundary` — away from the
  assembly's boundary there is nothing to say, which is what turns a
  quantifier over the whole lattice into one over a finite set.

## One thing deliberately not required

It is tempting to certify a forced step by asking that the *support* be a
singleton — one tile, one direction.  That is wrong: a uniquely attachable tile
may bond along two faces at once, and demanding a single supporting direction
would reject it.  Uniqueness belongs on the candidate tiles, not on their
supports, and that is how `candidates` is shaped.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-! ## 1. The faces along which a candidate would bond -/

/-- **The supporting faces** of a tile at a cell: the directions in which it
would form a positive bond with an occupied neighbour.

A `Finset` because `Direction d` is finite and positivity of a natural number is
decidable, so this computes. -/
def supportDirs (law : Model.InteractionLaw PortState) (A : RawAssembly d PortState)
    (q : Geometry.Position d) (t : TileType d PortState) :
    Finset (Geometry.Direction d) :=
  Finset.univ.filter fun e => 0 < contribution law A q t e

theorem mem_supportDirs {law : Model.InteractionLaw PortState}
    {A : RawAssembly d PortState} {q : Geometry.Position d}
    {t : TileType d PortState} {e : Geometry.Direction d} :
    e ∈ supportDirs law A q t ↔ 0 < contribution law A q t e := by
  simp [supportDirs]

/-- **`supportDirs` is the finite form of `SupportingSide`.**  The proposition
already existed; what is new is only that the witnesses form a `Finset`, which
is what lets the candidate test compute and lets uniqueness be an equation
between finite sets. -/
theorem supportDirs_nonempty_iff (law : Model.InteractionLaw PortState)
    (A : RawAssembly d PortState) (q : Geometry.Position d)
    (t : TileType d PortState) :
    (supportDirs law A q t).Nonempty ↔ ∃ e, SupportingSide law A q t e := by
  simp [supportDirs, SupportingSide, Finset.filter_nonempty_iff]

/-- So positive attachment strength is exactly a nonempty support, by the
existing `attachmentStrength_pos_iff`. -/
theorem attachmentStrength_pos_iff_supportDirs (law : Model.InteractionLaw PortState)
    (A : RawAssembly d PortState) (q : Geometry.Position d)
    (t : TileType d PortState) :
    0 < attachmentStrength law A q t ↔ (supportDirs law A q t).Nonempty := by
  rw [attachmentStrength_pos_iff, supportDirs_nonempty_iff]

/-! ## 2. The attachable tiles at a cell -/

variable {Label : Type*} [DecidableEq Label]

/-- **The tiles that can attach at a cell.**  Empty at an occupied cell; at a
vacant one, the tiles of the inventory with at least one supporting face. -/
def candidates (S : System d Label) (A : RawAssembly d (GluePort Label))
    (q : Geometry.Position d) : Finset (TileType d (GluePort Label)) :=
  match A q with
  | some _ => ∅
  | none =>
      S.tileSet.filter fun t => (supportDirs S.glue.interactionLaw A q t).Nonempty

@[simp]
theorem candidates_of_occupied {S : System d Label} {A : RawAssembly d (GluePort Label)}
    {q : Geometry.Position d} {u : TileType d (GluePort Label)} (h : A q = some u) :
    candidates S A q = ∅ := by
  simp [candidates, h]

theorem candidates_of_vacant {S : System d Label} {A : RawAssembly d (GluePort Label)}
    {q : Geometry.Position d} (h : Configuration.Vacant A q) :
    candidates S A q =
      S.tileSet.filter fun t => (supportDirs S.glue.interactionLaw A q t).Nonempty := by
  have h' : A q = none := h
  simp only [candidates, h']

/-- **The reflection, at temperature one.**  A proposition about an arbitrary
attaching tile becomes membership in an explicit finite set, so "exactly one
attachment is possible here" is an equation between `Finset`s and a stage's
uniqueness theorem stops being a hand argument. -/
theorem canAttach_iff_mem_candidates (S : System d Label) (hτ : S.temperature = 1)
    (A : S.State) (q : Geometry.Position d) (t : TileType d (GluePort Label)) :
    S.CanAttach A q t ↔ t ∈ candidates S A.1 q := by
  constructor
  · rintro ⟨hmem, hvac, hstrength⟩
    rw [candidates_of_vacant hvac, Finset.mem_filter]
    refine ⟨hmem, (attachmentStrength_pos_iff_supportDirs _ _ _ _).mp ?_⟩
    rw [hτ] at hstrength
    exact hstrength
  · intro h
    rcases hvac : A.1 q with u | _
    · rw [candidates_of_vacant hvac, Finset.mem_filter] at h
      refine ⟨h.1, hvac, ?_⟩
      rw [hτ]
      exact (attachmentStrength_pos_iff_supportDirs _ _ _ _).mpr h.2
    · rw [candidates_of_occupied hvac] at h
      simp at h

/-! ## 3. Away from the boundary there is nothing to decide -/

/-- **A cell of the assembly's boundary**: vacant, with at least one occupied
face-neighbour. -/
def Boundary (A : RawAssembly d PortState) (q : Geometry.Position d) : Prop :=
  Configuration.Vacant A q ∧
    ∃ e : Geometry.Direction d, A (Geometry.Position.translate e.step q) ≠ none

/-- **Nothing attaches off the boundary.**

This is what makes the frontier finite to reason about: a certificate has to
quantify over the boundary, not over the lattice, and the reduction is this
lemma.  It is where temperature one is doing the work — with cooperation, a cell
with no occupied neighbour would still be uninteresting, but the bookkeeping
that gets you there is not this short. -/
theorem candidates_eq_empty_of_not_boundary {S : System d Label}
    {A : RawAssembly d (GluePort Label)} {q : Geometry.Position d}
    (h : ¬ Boundary A q) : candidates S A q = ∅ := by
  rcases hvac : A q with u | _
  · rw [candidates_of_vacant hvac]
    refine Finset.filter_eq_empty_iff.mpr ?_
    intro t _
    rintro ⟨e, he⟩
    refine h ⟨hvac, e, ?_⟩
    intro hnone
    rw [mem_supportDirs, contribution, hnone] at he
    exact absurd he (lt_irrefl 0)
  · exact candidates_of_occupied hvac

/-- And the contrapositive in the form a certificate uses: if something can
attach at a cell, that cell is on the boundary. -/
theorem boundary_of_candidates_nonempty {S : System d Label}
    {A : RawAssembly d (GluePort Label)} {q : Geometry.Position d}
    (h : (candidates S A q).Nonempty) : Boundary A q := by
  by_contra hc
  rw [candidates_eq_empty_of_not_boundary hc] at h
  exact absurd h (by simp)

end ATAM
end Tile
