/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.ExactSuccessor

/-!
# Declared seams between an upstream output face and a downstream entrance

When two gadgets are placed next to each other, the claim that one hands
control to the other is a claim about a single physical cell boundary seen
from two sides. `Geometry.Face` already keeps the two sides apart: the same
boundary carries one face based at either endpoint, and `Face.mate` is the
involution relating them. This module builds the composition-level vocabulary
on top of that involution and never re-derives it.

A `Seam` is a *declaration*: a pair of oriented faces someone claims are the
two sides of one boundary. The claim is separated from its verification on
purpose. `Seam.WellOriented` is the property, `Seam.wellOrientedBool` is the
finite check, and `wellOriented_of_bool` is the only bridge between them, so a
Boolean can never become the definition of the property it checks.

## What the geometry buys

From `WellOriented` alone every incidence fact follows and is proved here, not
assumed: the two cells are grid-adjacent, the two directions are opposite, the
two cells are distinct, and the two faces are distinct. The last one matters —
`Face.mate_ne_self` is what rules out a "seam" that is a face paired with
itself, which would be a renaming rather than a handoff.

## Why the ownership facts are the point

`Seam.handoffCell` is the cell that receives the handoff. If the upstream
output face is an outward face of an upstream footprint, then
`handoff_notMem_of_outward` shows the receiving cell lies strictly outside the
upstream owned region, and `handoff_mem_escapeRing` places it in the escape
ring. Together these say the handoff really leaves the producer: it is a step
into a region the upstream gadget does not own, not an internal step wearing a
new label. Both are consequences of `Footprint.mem_outwardFaces_iff` and
`Footprint.neighbor_mem_escapeRing`.

Nothing in this module composes two gadget certificates, and nothing here
should be read as doing so. It supplies the seam vocabulary those statements
will be phrased in.
-/

namespace Tile
namespace Gadgets
namespace Composition

open Geometry

variable {d : ℕ}

/-! ## 1. The declared seam and its finite check -/

/-- A declared handoff between two gadgets: the oriented face an upstream
gadget writes through, together with the oriented face a downstream gadget is
entered by.

Two fields rather than one are carried so that a **declaration can be wrong**.
A single oriented face already records producer, receiver and orientation, and
on the well-oriented seams the two presentations are equivalent — so the second
field buys no expressive power. What it buys is a claim that
`Seam.WellOriented` can refuse: a designer may name any two faces, and the
finite check is what turns the naming into a fact. A representation in which
every declaration is automatically correct would make the seam check vacuous,
and one of the two required negative controls is exactly a seam that fails
it. -/
@[ext]
structure Seam (d : ℕ) where
  /-- The upstream output face, oriented outward from the producing cell. -/
  out : Face d
  /-- The downstream entrance face, oriented outward from the receiving
  cell. -/
  inn : Face d
  deriving DecidableEq

namespace Seam

/-- The declared seam is real: the entrance face is exactly the reverse
orientation of the output face. The two faces then name one physical cell
boundary and disagree only about which of the two cells owns it. -/
def WellOriented (s : Seam d) : Prop := s.inn = s.out.mate

/-- Whether a declared seam is real is settled by comparing two oriented
faces, so it needs no classical reasoning and no search. -/
instance instDecidableWellOriented (s : Seam d) : Decidable s.WellOriented :=
  inferInstanceAs (Decidable (s.inn = s.out.mate))

/-- The finite check that a declared seam is real. -/
def wellOrientedBool (s : Seam d) : Bool := decide s.WellOriented

/-- The cell that receives the handoff: the cell the entrance face is based
at, which is the cell control passes to. -/
def handoffCell (s : Seam d) : Position d := s.inn.cell

/-- The same declared seam read from the downstream side: what was the
entrance becomes the output and vice versa. -/
def reverse (s : Seam d) : Seam d := ⟨s.inn, s.out⟩

end Seam

/-- Unfolding form of `Seam.WellOriented`, so downstream rewriting never has
to unfold a definition by hand. -/
theorem inn_eq_mate {s : Seam d} (h : s.WellOriented) : s.inn = s.out.mate := h

/-- A declared seam that passes its finite check really is a seam. This is
the only bridge from the Boolean to the property. -/
theorem wellOriented_of_bool {s : Seam d} (h : s.wellOrientedBool = true) :
    s.WellOriented := of_decide_eq_true h

/-- The finite check is exactly the property, in both directions, so the
check neither over- nor under-approximates realness of a seam. -/
@[simp]
theorem wellOrientedBool_eq_true_iff (s : Seam d) :
    s.wellOrientedBool = true ↔ s.WellOriented :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-! ## 2. The geometry a real seam forces -/

/-- Across a real seam, the receiving cell is the cell on the far side of the
upstream output face. -/
theorem seam_incident (s : Seam d) (h : s.WellOriented) :
    s.inn.cell = s.out.neighbor := by
  rw [inn_eq_mate h, Face.mate_cell]

/-- Symmetrically, the producing cell is the cell on the far side of the
downstream entrance face. -/
theorem seam_incident_symm (s : Seam d) (h : s.WellOriented) :
    s.out.cell = s.inn.neighbor := by
  rw [inn_eq_mate h, Face.mate_neighbor]

/-- A real seam joins two grid-adjacent cells: control moves one signed unit
step, never a jump. -/
theorem seam_adjacent (s : Seam d) (h : s.WellOriented) :
    Adjacent s.out.cell s.inn.cell := by
  rw [seam_incident s h]
  exact ⟨s.out.direction, rfl⟩

/-- A real seam is crossed in opposite directions by its two sides. -/
theorem seam_opposite (s : Seam d) (h : s.WellOriented) :
    s.inn.direction = s.out.direction.opposite := by
  rw [inn_eq_mate h, Face.mate_direction]

/-- The producing and receiving cells of a real seam are distinct cells. -/
theorem seam_cells_ne (s : Seam d) (h : s.WellOriented) :
    s.out.cell ≠ s.inn.cell :=
  (seam_adjacent s h).ne

/-- The two sides of a real seam are distinct oriented faces. This is what
rules out a declared seam that pairs a face with itself, which would be a
renaming rather than a handoff. -/
theorem seam_faces_ne (s : Seam d) (h : s.WellOriented) : s.inn ≠ s.out := by
  rw [inn_eq_mate h]
  exact Face.mate_ne_self s.out

/-! ## 3. Where the handoff lands -/

/-- The receiving cell of a real seam is the cell across the upstream output
face. -/
theorem handoffCell_eq_out_neighbor (s : Seam d) (h : s.WellOriented) :
    s.handoffCell = s.out.neighbor :=
  seam_incident s h

/-- **The handoff leaves the producer.** If the output side of a real seam is
an outward face of an upstream footprint, the receiving cell is not owned by
that footprint. A composition across this seam therefore cannot be an internal
step of the upstream gadget under a new name. -/
theorem handoff_notMem_of_outward {F : Footprint d} (s : Seam d)
    (h : s.WellOriented) (hout : s.out ∈ F.outwardFaces) :
    s.handoffCell ∉ F.owned := by
  rw [handoffCell_eq_out_neighbor s h]
  exact ((F.mem_outwardFaces_iff s.out).mp hout).2

/-- **The handoff lands on the first ring outside.** The receiving cell of a
real seam whose output side is outward for `F` lies in `F.escapeRing`, the
ring of first departures from the owned region, hence inside `F.scanned`. -/
theorem handoff_mem_escapeRing {F : Footprint d} (s : Seam d)
    (h : s.WellOriented) (hout : s.out ∈ F.outwardFaces) :
    s.handoffCell ∈ F.escapeRing := by
  rw [handoffCell_eq_out_neighbor s h]
  exact F.neighbor_mem_escapeRing hout

/-- The receiving cell is scanned by the upstream footprint's finite scan, so
an upstream enumerator can see the handoff happen. -/
theorem handoff_mem_scanned {F : Footprint d} (s : Seam d)
    (h : s.WellOriented) (hout : s.out ∈ F.outwardFaces) :
    s.handoffCell ∈ F.scanned :=
  F.escapeRing_subset_scanned (handoff_mem_escapeRing s h hout)

/-! ## 4. Finite families of declared seams -/

/-- The finite check that every declared seam of a family is real. -/
def allWellOrientedBool (ss : Finset (Seam d)) : Bool :=
  decide (∀ s ∈ ss, s.WellOriented)

/-- A seam family passing its finite check consists of real seams. -/
theorem allWellOriented_of_bool {ss : Finset (Seam d)}
    (h : allWellOrientedBool ss = true) : ∀ s ∈ ss, s.WellOriented :=
  of_decide_eq_true h

/-- The finite family check is exactly the property it checks. -/
@[simp]
theorem allWellOrientedBool_eq_true_iff (ss : Finset (Seam d)) :
    allWellOrientedBool ss = true ↔ ∀ s ∈ ss, s.WellOriented :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Both sides of every seam of a family. A composed specification subtracts
this set from the ports it declares, because a face consumed by a seam has
become internal to the composition and is no longer a boundary at which the
composite may expose glue. -/
def seamFaces (ss : Finset (Seam d)) : Finset (Face d) :=
  ss.image Seam.out ∪ ss.image Seam.inn

/-- A face belongs to the seam face set exactly when some seam of the family
uses it, on either side. -/
theorem mem_seamFaces_iff (ss : Finset (Seam d)) (f : Face d) :
    f ∈ seamFaces ss ↔ (∃ s ∈ ss, s.out = f) ∨ ∃ s ∈ ss, s.inn = f := by
  simp [seamFaces]

/-- The output side of a declared seam is a seam face of its family. -/
theorem out_mem_seamFaces {ss : Finset (Seam d)} {s : Seam d} (hs : s ∈ ss) :
    s.out ∈ seamFaces ss :=
  (mem_seamFaces_iff ss s.out).mpr (Or.inl ⟨s, hs, rfl⟩)

/-- The entrance side of a declared seam is a seam face of its family. -/
theorem inn_mem_seamFaces {ss : Finset (Seam d)} {s : Seam d} (hs : s ∈ ss) :
    s.inn ∈ seamFaces ss :=
  (mem_seamFaces_iff ss s.inn).mpr (Or.inr ⟨s, hs, rfl⟩)

/-- Enlarging the family can only enlarge the set of faces it consumes. -/
theorem seamFaces_subset_of_subset {ss tt : Finset (Seam d)} (h : ss ⊆ tt) :
    seamFaces ss ⊆ seamFaces tt := by
  intro f hf
  rcases (mem_seamFaces_iff ss f).mp hf with ⟨s, hs, hout⟩ | ⟨s, hs, hinn⟩
  · exact (mem_seamFaces_iff tt f).mpr (Or.inl ⟨s, h hs, hout⟩)
  · exact (mem_seamFaces_iff tt f).mpr (Or.inr ⟨s, h hs, hinn⟩)

/-- Declaring no seam consumes no face. -/
@[simp]
theorem seamFaces_empty : seamFaces (∅ : Finset (Seam d)) = ∅ := by
  simp [seamFaces]

/-! ## 5. Reading a seam from the other side -/

@[simp]
theorem reverse_out (s : Seam d) : s.reverse.out = s.inn := rfl

@[simp]
theorem reverse_inn (s : Seam d) : s.reverse.inn = s.out := rfl

/-- Realness of a seam does not depend on which gadget is called upstream. -/
theorem reverse_wellOriented (s : Seam d) (h : s.WellOriented) :
    s.reverse.WellOriented := by
  change s.out = s.inn.mate
  rw [inn_eq_mate h, Face.mate_mate]

/-- Reading a seam from the other side twice returns the original seam. -/
@[simp]
theorem reverse_reverse (s : Seam d) : s.reverse.reverse = s := rfl

/-- Reversing a seam exchanges which cell receives the handoff: the reversed
seam hands off to the cell that produced the original handoff. -/
@[simp]
theorem reverse_handoffCell (s : Seam d) : s.reverse.handoffCell = s.out.cell :=
  rfl

/-- The two sides of a seam are the same pair of faces however the seam is
read, so reversing a seam does not change which faces it consumes. -/
theorem seamFaces_reverse_singleton (s : Seam d) :
    seamFaces {s.reverse} = seamFaces {s} := by
  ext f
  simp [mem_seamFaces_iff, or_comm]


end Composition
end Gadgets
end Tile
