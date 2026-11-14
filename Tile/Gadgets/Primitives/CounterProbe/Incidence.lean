/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Geometry

@[expose] public section


/-!
# Phase indexing, local `Nodup`, and the semantic contacts of a column

`Geometry.lean` generates the twenty-six cells of one reader/writer column and
proves that consecutive cells are grid-adjacent. This module adds the
*classification* layer §C asks for: a phase-index lookup, the local `Nodup`
statement, and the named cross-row and cross-column contacts that the tile
layer will have to seal or consume.

**Certified reimplementation, not a transcription.** No coordinate table for
the counter appears in Meunier et al. §4.2.3 or in the delegated references, so
these statements are reconstructed and certified. No paper erratum is claimed.

## What a "contact" is, and why the ledger matters

Two cells of the generated plan can be `L1`-adjacent without being consecutive
on the route. Such a pair is not a geometric error, but it *is* a proof
obligation for the tile layer: at every such contact the two facing ports must
be nonbinding, or the target must already be occupied at the relevant prefix.
Otherwise a schedule could take the contact as a shortcut and skip part of the
route — which at temperature one is exactly how a construction loses its
determinism.

Three contacts are **wanted** rather than merely tolerated, and they fall into
two different kinds:

* **Occupancy selectors — blocker side blank, hub side active.**
  `13-0` across consecutive rows: the written bump blocks one `z` door of the
  hub that reads it. `15-0` across consecutive rows: the guard blocks that
  hub's outward EOW door, which is what distinguishes an ordinary bit from end
  of word.

  The face rule here is **asymmetric**, and getting it backwards breaks the
  gadget. The later hub must expose a *positive* output on both `±z` probe
  doors **and** on its `+y` EOW door: that glue is what grows the selected
  continuation once a door cell turns out to be vacant. What must be blank is
  only the **pre-existing blocker's** face toward the hub — the bump's and the
  guard's — so that placing the hub neither bonds to nor draws support from a
  blocker. Selection is by *occupancy*: the blocked target is removed from the
  candidate set because its cell is full, not because the two ports fail to
  match.
* **A positive route edge.** `25-0` across adjacent columns is the intended
  handoff from one column's exit to the next column's hub. This is a genuine
  consecutive edge of the route and its two facing ports must *bond*; it is not
  a selector and neither side is blank.

So the inventory layer owes, for each selector contact, one blank blocker-side
face and one active hub-side door — not two blank faces. That layer does not
yet exist.

## The classifier is direction-sensitive

`Tile.Geometry.Adjacent` is existential in the direction, which is too weak for
a port audit: sealing a face requires naming *which* face. Every named contact
below therefore comes in two forms — an oriented equation
`q = Position.translate e.step p` with the direction `e` given explicitly, and
the undirected `Adjacent` corollary derived from it. The oriented form is the
primary interface; the undirected one is convenience.

## Status of the finite ledgers

The complete contact ledgers for the twenty-six-phase column, for adjacent
columns, for consecutive rows under the `Binary` row handoff, and for the
end-of-word route were produced by finite scripts and are recorded in the
the source analysis response. They are **regression evidence, never theorem inputs**: nothing
in this module cites them, and each entry has to be re-established symbolically
before it may be relied on. This module proves the phase interface, `Nodup`,
and the three semantic contacts above; the exhaustive symbolic classifier is
still outstanding.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Incidence

open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry

variable (i r : ℕ) (bIn bOut : Bool)

/-! ## 1. Phase indexing -/

/-- The cell of a column at a given phase index. Phases run `0 … 25`: `0` is
the hub, `1` the probe branch, `13` the written bit bump, `15` the EOW-door
guard, and `25` the exit that hands off to the next column.

This is a lookup into the generated route, not a second definition of it, so no
coordinate can drift between the two. -/
def columnCell (k : Fin 26) : Tile.Geometry.Position 3 :=
  (columnPath i r bIn bOut)[(k : ℕ)]'(by simp)

/-- The phase lookup agrees with list indexing, which is how the route's own
theorems reach it. -/
theorem columnCell_eq_getElem (k : Fin 26) :
    columnCell i r bIn bOut k =
      (columnPath i r bIn bOut)[(k : ℕ)]'(by simp) := rfl

/-- Every phase of a column is a cell of that column's route. -/
theorem columnCell_mem (k : Fin 26) :
    columnCell i r bIn bOut k ∈ columnPath i r bIn bOut := by
  rw [columnCell_eq_getElem]
  exact List.getElem_mem _

/-- Phase `0` is the hub. -/
theorem columnCell_zero : columnCell i r bIn bOut 0 = armCell i r := by
  cases bIn <;> cases bOut <;> rfl

/-- Phase `1` is the free probe branch, whose occupancy records the bit read. -/
theorem columnCell_one : columnCell i r bIn bOut 1 = probeCell i r bIn := by
  cases bIn <;> cases bOut <;> rfl

/-- Phase `13` is the written bit bump. -/
theorem columnCell_bump :
    columnCell i r bIn bOut 13 = writeBumpCell i r bOut := by
  cases bIn <;> cases bOut <;> rfl

/-- Phase `15` is the EOW-door guard. -/
theorem columnCell_guard : columnCell i r bIn bOut 15 = guardCell i r := by
  cases bIn <;> cases bOut <;> rfl

/-- Phase `25` is the column exit that hands off to the next column's hub. -/
theorem columnCell_exit :
    columnCell i r bIn bOut 25 = pt (columnBase i + 3) (sweepPlane r) 0 := by
  cases bIn <;> cases bOut <;> rfl

/-! ## 2. Local `Nodup`

A column places twenty-six distinct cells. Without this the route could not be
a placement list at all, since `PlacementRun` positions are `Nodup`. -/

/-- The twenty-six cells of a column as offsets `(dx, dy, z)` from the column's
own lane and plane.

This normal form supports the *equality* facts about a column — pairwise
distinctness and `Nodup` — because placement at a fixed column and row is
injective. It does **not** transport adjacency or direction: injectivity says
nothing about which offsets are one step apart, so the contact classifier has
to establish those separately and cannot be read off this table. -/
def columnOffsets (bIn bOut : Bool) : List (ℤ × ℤ × ℤ) :=
  let sI := signOf bIn
  let s := signOf bOut
  [(0,0,0), (0,0,-sI), (1,0,-sI), (1,0,0), (2,0,0),
   (2,-1,0), (2,-1,s), (2,-1,2*s), (2,-1,3*s),
   (2,-2,3*s), (1,-2,3*s), (0,-2,3*s), (0,-2,2*s), (0,-2,s),
   (0,-1,s), (0,-1,0), (1,-1,0), (1,-1,s),
   (1,-2,s), (1,-2,2*s), (2,-2,2*s), (3,-2,2*s),
   (3,-1,2*s), (3,-1,s), (3,-1,0), (3,0,0)]

/-- Place an offset at a given column and row. -/
def placeOffset (i r : ℕ) (t : ℤ × ℤ × ℤ) : Tile.Geometry.Position 3 :=
  pt (columnBase i + t.1) (sweepPlane r + t.2.1) t.2.2

/-- Placement at a fixed column and row is injective in the offset. -/
theorem placeOffset_injective : Function.Injective (placeOffset i r) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  rw [placeOffset, placeOffset, pt_eq_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha : a = a' := add_left_cancel h1
  have hb : b = b' := add_left_cancel h2
  subst ha; subst hb; subst h3; rfl

/-- The generated route is exactly the offset table placed at this column. -/
theorem columnPath_eq_map :
    columnPath i r bIn bOut = (columnOffsets bIn bOut).map (placeOffset i r) := by
  cases bIn <;> cases bOut <;>
    simp [columnPath, columnOffsets, placeOffset, sub_eq_add_neg]

/-- The offset table has no repeats, for every one of the four input/output-bit
combinations. -/
theorem columnOffsets_nodup : (columnOffsets bIn bOut).Nodup := by
  cases bIn <;> cases bOut <;> decide

/-- **A column's twenty-six cells are pairwise distinct.** The finite offset
table is checked once and transported along the injective placement map, so no
large symbolic case split is needed. -/
theorem columnPath_nodup : (columnPath i r bIn bOut).Nodup := by
  rw [columnPath_eq_map]
  exact (columnOffsets_nodup bIn bOut).map (placeOffset_injective i r)

/-- The phase lookup is injective: distinct phases are distinct cells. -/
theorem columnCell_injective :
    Function.Injective (columnCell i r bIn bOut) := by
  intro a b hab
  have hnodup := columnPath_nodup i r bIn bOut
  have hlen : (columnPath i r bIn bOut).length = 26 := by simp
  have := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨(a : ℕ), by simp⟩) (a₂ := ⟨(b : ℕ), by simp⟩) (by
      simpa [columnCell_eq_getElem] using hab)
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-! ## 3. The three semantic contacts, with their directions

These are the contacts the construction *needs*. Two of them — `13-0` and
`15-0` — are occupancy selectors: blocker-side face blank, hub-side door
active. The third, `25-0`, is the intended positive-bond route edge, active on
both sides. Each is stated first as an oriented equation naming the direction,
so a later port audit can name the two facing tile sides. -/

/-- Translating a written point by a signed unit step, in coordinates. This is
the bridge between the oriented statements below and `pt_eq_iff`. -/
theorem translate_pt (e : Tile.Geometry.Direction 3) (a b c : ℤ) :
    Tile.Geometry.Position.translate e.step (pt a b c) =
      pt (e.step 0 + a) (e.step 1 + b) (e.step 2 + c) := by
  funext k
  fin_cases k <;> simp [pt, Tile.Geometry.Position.translate]

/-- The direction from a written bump toward the hub that reads it: a single
`z` step back toward the hub's zero level, so it is `-z` for a written one and
`+z` for a written zero. -/
def bumpToHubDir (b : Bool) : Tile.Geometry.Direction 3 :=
  ⟨2, if b then .negative else .positive⟩

/-- The direction from the EOW-door guard toward the hub it guards: one inward
`-y` step. It does not depend on any bit. -/
def guardToHubDir : Tile.Geometry.Direction 3 := ⟨1, .negative⟩

/-- The direction from a column exit toward the next column's hub: one `+x`
step. It does not depend on any bit. -/
def exitToHubDir : Tile.Geometry.Direction 3 := ⟨0, .positive⟩

/-- **The bump blocks one bit door of the hub that reads it, oriented.**
Contact `13-0` across consecutive rows, as an equation naming the direction:
one `bumpToHubDir` step from the written bump is exactly the hub of the next
row in the same column.

Face obligation, asymmetric: the **bump's** port on `bumpToHubDir` is blank, so
placing the hub neither bonds to it nor is supported by it. The **hub's** port
on the opposite side is positive — it is the glue that grows the probe into
whichever `z` door is vacant. The blocked door is excluded by occupancy, not by
a mismatch. -/
theorem oriented_bump_nextHub (b : Bool) :
    columnCell i (r + 1) bOut b 0 =
      Tile.Geometry.Position.translate (bumpToHubDir bOut).step
        (columnCell i r bIn bOut 13) := by
  rw [columnCell_bump, columnCell_zero, writeBumpCell, armCell,
    sweepPlane_succ, translate_pt, pt_eq_iff]
  cases bOut <;>
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [bumpToHubDir, Tile.Geometry.Direction.step,
        Tile.Geometry.AxisSign.coefficient]

/-- The undirected corollary of `oriented_bump_nextHub`. -/
theorem contact_bump_nextHub (b : Bool) :
    Tile.Geometry.Adjacent
      (columnCell i r bIn bOut 13) (columnCell i (r + 1) bOut b 0) :=
  ⟨bumpToHubDir bOut, oriented_bump_nextHub i r bIn bOut b⟩

/-- **The guard blocks the outward EOW door of that same hub, oriented.**
Contact `15-0` across consecutive rows: one `guardToHubDir` step — a single
inward `-y` step — from the guard is exactly that hub. Its presence is what
tells the hub it sits at an ordinary bit; at end of word the cell is vacant.

Face obligation, asymmetric: the **guard's** `-y` port is blank, while the
**hub's** `+y` EOW door is a positive output. At an ordinary bit that door is
blocked by this guard; at end of word it is vacant and the EOW continuation
grows from it. -/
theorem oriented_guard_nextHub (b : Bool) :
    columnCell i (r + 1) bOut b 0 =
      Tile.Geometry.Position.translate guardToHubDir.step
        (columnCell i r bIn bOut 15) := by
  rw [columnCell_guard, columnCell_zero, guardCell, armCell, sweepPlane_succ,
    translate_pt, pt_eq_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [guardToHubDir, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  all_goals omega

/-- The undirected corollary of `oriented_guard_nextHub`. -/
theorem contact_guard_nextHub (b : Bool) :
    Tile.Geometry.Adjacent
      (columnCell i r bIn bOut 15) (columnCell i (r + 1) bOut b 0) :=
  ⟨guardToHubDir, oriented_guard_nextHub i r bIn bOut b⟩

/-- **The intended column handoff, oriented.** Contact `25-0` across adjacent
columns: one `exitToHubDir` step — a single `+x` step — from a column's exit is
the next column's hub, in the same row.

Unlike the two contacts above this is a genuine consecutive edge of the route,
so its two facing ports must **bond**; it is not a blank-face obligation. -/
theorem oriented_exit_nextHub (b b' : Bool) :
    columnCell (i + 1) r b b' 0 =
      Tile.Geometry.Position.translate exitToHubDir.step
        (columnCell i r bIn bOut 25) := by
  rw [columnCell_exit, columnCell_zero, armCell, translate_pt, pt_eq_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [exitToHubDir, columnBase, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  all_goals omega

/-- The undirected corollary of `oriented_exit_nextHub`. -/
theorem contact_exit_nextHub (b b' : Bool) :
    Tile.Geometry.Adjacent
      (columnCell i r bIn bOut 25) (columnCell (i + 1) r b b' 0) :=
  ⟨exitToHubDir, oriented_exit_nextHub i r bIn bOut b b'⟩

/-- **The bump and the guard block *different* doors.** Without this the two
occupancy channels could coincide and end of word would be indistinguishable
from an ordinary bit. -/
theorem bump_ne_guard :
    columnCell i r bIn bOut 13 ≠ columnCell i r bIn bOut 15 := by
  rw [columnCell_bump, columnCell_guard]
  exact fun h => guardCell_ne_writeBump i r bOut h.symm

/-! ## 4. Separated columns and rows, lifted to the phase interface

The window bounds of `Geometry.lean` need no case analysis, so they lift
directly. -/

/-- Phases of columns two or more apart are distinct cells. -/
theorem columnCell_ne_of_column_gap {i j r s : ℕ} {bI bO bI' bO' : Bool}
    (hgap : i + 2 ≤ j) (k l : Fin 26) :
    columnCell i r bI bO k ≠ columnCell j s bI' bO' l :=
  columnPath_disjoint_of_column_gap hgap
    (columnCell_mem i r bI bO k) (columnCell_mem j s bI' bO' l)

/-- Phases of columns two or more apart are not even adjacent, so no tile face
of one can ever point into the other. -/
theorem columnCell_not_adjacent_of_column_gap {i j r s : ℕ}
    {bI bO bI' bO' : Bool} (hgap : i + 2 ≤ j) (k l : Fin 26) :
    ¬ Tile.Geometry.Adjacent (columnCell i r bI bO k) (columnCell j s bI' bO' l) :=
  columnPath_not_adjacent_of_column_gap hgap
    (columnCell_mem i r bI bO k) (columnCell_mem j s bI' bO' l)

/-- Phases of rows two or more apart are distinct cells. -/
theorem columnCell_ne_of_row_gap {i j r s : ℕ} {bI bO bI' bO' : Bool}
    (hgap : r + 2 ≤ s) (k l : Fin 26) :
    columnCell i r bI bO k ≠ columnCell j s bI' bO' l :=
  columnPath_disjoint_of_row_gap hgap
    (columnCell_mem i r bI bO k) (columnCell_mem j s bI' bO' l)

/-- Phases of rows two or more apart are not even adjacent. -/
theorem columnCell_not_adjacent_of_row_gap {i j r s : ℕ} {bI bO bI' bO' : Bool}
    (hgap : r + 2 ≤ s) (k l : Fin 26) :
    ¬ Tile.Geometry.Adjacent (columnCell i r bI bO k) (columnCell j s bI' bO' l) :=
  columnPath_not_adjacent_of_row_gap hgap
    (columnCell_mem i r bI bO k) (columnCell_mem j s bI' bO' l)

end Incidence
end CounterProbe
end Gadgets
end Tile
