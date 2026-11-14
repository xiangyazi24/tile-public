/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Launch

@[expose] public section


/-!
# Which face of a column cell carries which seam, and who consumes it

Two facts about the fixed inventory that the dynamic classification of the
launch layer needs and that `Inventory` does not state, because they are only
needed once a column is being *grown*:

* `body_port_direction` — the exact face inventory of a body role. Not merely
  *which labels* a body phase exposes (that is `bodyPort_classification`) but
  **on which face** it exposes each of them. The direction is what turns a
  positive face into a named neighbouring cell.
* `bodySeam_consumer` — the unique consumer of an intra-column seam: the only
  tile of the whole inventory that reads `bodySeam j b borrow` on the face
  pointing back along the column's own step is the tile of phase `j + 1` of
  exactly that history. This is the intra-column analogue of the three launch
  uniqueness theorems of `Inventory` §11, and it is what makes a column's
  continuation unique rather than merely possible.

Both are proved **structurally** from the wiring table: `port` is a lookup in
`faceList`, and the family audit `roleFamily_mem_glueFamilies` removes every
non-body family in one step. Nothing here enumerates the two-hundred-role
alphabet, and nothing here is decided on a coordinate.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 gives
no tile table; everything here stands on its own proofs.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Inventory

/-! ## 1. Two constant face facts -/

/-- **No face is its own opposite.** A direction and its reverse differ in sign,
so a seam label cannot be read back through the same face it was written on.
This is what separates the two endpoints of an intra-column seam. -/
theorem opposite_ne_self (d : Tile.Geometry.Direction 3) : d.opposite ≠ d := by
  revert d; decide

/-- The step out of a hub is the micro face away from the bump: the free reader
door, named by the digit the column is about to observe. -/
theorem phaseStep_zero (b borrow : Bool) : phaseStep b borrow 0 = micro b := rfl

/-! ## 2. The exact face inventory of a body role

The `Fin` bookkeeping of `columnSeams` is unpacked once, keeping the direction
this time rather than only the label. -/

/-- **The two seam faces of a body phase, with their directions.** An entry of a
body phase's seam row is either the step to its successor, labelled with that
step's index, or the reverse of the step from its predecessor, labelled with the
predecessor's index. -/
theorem mem_columnSeams_dir {b borrow : Bool} {k : Fin 26}
    {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : (d, g) ∈ columnSeams b borrow k) :
    (∃ j : Fin 25, (j : ℕ) = (k : ℕ) ∧ d = phaseStep b borrow j ∧
        g = Glue.bodySeam j b borrow) ∨
      (∃ j : Fin 25, (j : ℕ) + 1 = (k : ℕ) ∧ d = (phaseStep b borrow j).opposite ∧
        g = Glue.bodySeam j b borrow) := by
  rw [columnSeams, List.mem_append] at h
  rcases h with h | h
  · split_ifs at h with hk
    · rw [List.mem_singleton, Prod.ext_iff] at h
      exact Or.inl ⟨⟨(k : ℕ), hk.2⟩, rfl, h.1, h.2⟩
    · simp at h
  · split_ifs at h with hk
    · rw [List.mem_singleton, Prod.ext_iff] at h
      refine Or.inr ⟨⟨(k : ℕ) - 1, by have := k.isLt; omega⟩, ?_, h.1, h.2⟩
      show (k : ℕ) - 1 + 1 = (k : ℕ)
      omega
    · simp at h

/-- **The exact face inventory of a body role.** Every positive face of body
phase `k` is one of: a hub door (`k = 0`), the exit's borrow output (`k = 25`),
the step to phase `k + 1`, or the reverse of the step from phase `k - 1` — and
each case names both the face and the label carried on it.

`bodyPort_classification` gives the labels; this gives the geometry, which is
what lets a positive face be turned into a named neighbouring cell. -/
theorem body_port_direction {k : Fin 26} {b borrow : Bool}
    {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port (.bodyPhase k b borrow) d = some g) :
    ((k : ℕ) = 0 ∧ ((d = west ∧ g = .borrow borrow) ∨
        (d = outw ∧ g = .eowDoor borrow) ∨
        (d = up ∧ g = .bodySeam 0 false borrow) ∨
        (d = dn ∧ g = .bodySeam 0 true borrow))) ∨
      ((k : ℕ) = 25 ∧ d = east ∧ g = .borrow (outBorrow b borrow)) ∨
      (∃ j : Fin 25, (j : ℕ) = (k : ℕ) ∧ d = phaseStep b borrow j ∧
        g = .bodySeam j b borrow) ∨
      (∃ j : Fin 25, (j : ℕ) + 1 = (k : ℕ) ∧ d = (phaseStep b borrow j).opposite ∧
        g = .bodySeam j b borrow) := by
  have hm := port_mem_faceList h
  simp only [faceList, List.append_assoc, List.mem_append] at hm
  rcases hm with h1 | h1 | h1
  · split_ifs at h1 with hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨hd, hg⟩ | ⟨hd, hg⟩ | ⟨hd, hg⟩ | ⟨hd, hg⟩
      · exact Or.inl ⟨hk, Or.inl ⟨hd, hg⟩⟩
      · exact Or.inl ⟨hk, Or.inr (Or.inl ⟨hd, hg⟩)⟩
      · exact Or.inl ⟨hk, Or.inr (Or.inr (Or.inl ⟨hd, hg⟩))⟩
      · exact Or.inl ⟨hk, Or.inr (Or.inr (Or.inr ⟨hd, hg⟩))⟩
    · simp at h1
  · split_ifs at h1 with hk
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      exact Or.inr (Or.inl ⟨hk, h1.1, h1.2⟩)
    · simp at h1
  · rcases mem_columnSeams_dir h1 with hcase | hcase
    · exact Or.inr (Or.inr (Or.inl hcase))
    · exact Or.inr (Or.inr (Or.inr hcase))

/-! ## 3. The unique consumer of an intra-column seam

The family audit removes every non-body role at once; the face inventory then
separates the seam's two endpoints, because a direction is never its own
opposite. -/

/-- Only the body family exposes an intra-column seam. -/
theorem bodyRole_of_bodySeam {r : Role} {d : Tile.Geometry.Direction 3}
    {j : Fin 25} {b borrow : Bool} (h : port r d = some (.bodySeam j b borrow)) :
    ∃ (k : Fin 26) (b' borrow' : Bool), r = .bodyPhase k b' borrow' := by
  have hfam := roleFamily_mem_glueFamilies h
  simp only [glueFamilies, List.mem_singleton] at hfam
  cases r with
  | bodyPhase k b' borrow' => exact ⟨k, b', borrow', rfl⟩
  | _ => exact absurd hfam (by simp [roleFamily])

/-- **An intra-column seam has one consumer.** Any tile of the inventory
exposing `bodySeam j b borrow` on the face that points back along that column's
own step from phase `j` to phase `j + 1` is the tile of phase `j + 1` of exactly
that history: the same observed digit and the same incoming borrow.

At `j = 0` this is the reader-door statement — the branch cell learns the digit
whose door was vacant — and it agrees with `Inventory.probe_branch_unique`. At
every later phase it is what forbids a column from continuing as the column of a
different history. -/
theorem bodySeam_consumer {r : Role} {j : Fin 25} {b borrow : Bool}
    (h : port r (phaseStep b borrow j).opposite = some (.bodySeam j b borrow)) :
    roleTile r = roleTile (.bodyPhase j.succ b borrow) := by
  obtain ⟨k, b', borrow', rfl⟩ := bodyRole_of_bodySeam h
  rcases body_port_direction h with ⟨hk, hcase⟩ | ⟨-, -, hg⟩ | ⟨j', hj', hd, hg⟩ |
      ⟨j', hj', hd, hg⟩
  -- The hub publishes both reader doors, each labelled with the *other*
  -- digit's branch, so neither of them can be the face read here.
  · rcases hcase with ⟨-, hg⟩ | ⟨-, hg⟩ | ⟨hd, hg⟩ | ⟨hd, hg⟩
    · exact absurd hg (by simp)
    · exact absurd hg (by simp)
    · rw [Glue.bodySeam.injEq] at hg
      obtain ⟨hj, hb, hborrow⟩ := hg
      subst hj; subst hb; subst hborrow
      rw [phaseStep_zero] at hd
      exact absurd (hd.symm.trans (congrArg _ rfl)) (by decide)
    · rw [Glue.bodySeam.injEq] at hg
      obtain ⟨hj, hb, hborrow⟩ := hg
      subst hj; subst hb; subst hborrow
      rw [phaseStep_zero] at hd
      exact absurd (hd.symm.trans (congrArg _ rfl)) (by decide)
  -- The exit's borrow output is not a seam label.
  · exact absurd hg (by simp)
  -- The outgoing face of phase `j` itself: a direction is not its own opposite.
  · rw [Glue.bodySeam.injEq] at hg
    obtain ⟨hjj, hb, hborrow⟩ := hg
    subst hjj; subst hb; subst hborrow
    exact absurd hd (opposite_ne_self _)
  -- The incoming face of phase `j + 1`: the only remaining possibility.
  · rw [Glue.bodySeam.injEq] at hg
    obtain ⟨hjj, hb, hborrow⟩ := hg
    subst hjj; subst hb; subst hborrow
    have : k = j.succ := Fin.ext (by simpa using hj'.symm)
    rw [this]

end Seed
end CounterProbe
end Gadgets
end Tile
