/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.GeneratedRow

@[expose] public section


/-!
# The end-of-word copy and the return rail

`GeneratedRow.lean` generates the ordinary body of one row: `width` complete
reader/writer columns ending at the exit of the last column. This module
generates what happens **after** that exit — the end-of-word route — and carries
the head back west to the hub of the next row.

**Certified reimplementation, not a transcription.** No coordinate table for the
counter appears in Meunier et al. §4.2.3 or its delegated references. No paper
erratum is claimed anywhere in this module. In particular the staircase below
repairs a defect in *our own* earlier attack vector, not in anything the paper
asserts; the paper delegates the counter and supplies no coordinates at all.

## What the route has to do

1. **Occupy the current end-of-word hub.** `columnBase width` is the lane an
   extra column would have used. Its hub is the next placement after the last
   ordinary exit, and its outward `+y` door is vacant at end of word — that
   vacancy is what selects this continuation instead of another bit.
2. **Copy both bit doors of the next row's end-of-word hub**, at
   `(columnBase width, sweepPlane (r+1), ±1)`. These are the two blockers,
   `Geometry.writeBumpCell width r true` and `… false`. Writing *both* signs is
   what will distinguish an end-of-word hub from an ordinary bit hub.
3. **Leave the next row's hub and guard cell vacant**: `armCell width (r+1)` and
   `guardCell width r` are never placed.
4. **Return west to the next row's least significant hub** without touching
   either body row on the way.

## The staircase invariant, and why it is load-bearing

Consecutive rows are exactly **two** planes apart, while the end-of-word head
spans the **four** planes `sweepPlane r + 1` down to `sweepPlane r - 2`. Two
copies of the head, one per row, therefore overlap in planes unless the
coordinates prevent it, and the criterion is sharp:

> routes `r` and `r + 1` share a cell at a lane `(x, z)` **iff** the set of
> planes the head occupies at that lane contains two values differing by
> exactly two.

An earlier version of this development descended from the door to the bump plane
in the single lane `(columnBase width + 1, z = 0)`. That lane held all four
planes, hence both forbidden pairs, and the next row's copy reused two of its
cells. The repair is to descend by a **three-lane staircase**, each lane
carrying exactly two *consecutive* planes:

```
lane +1 : planes {y+1, y}    lane +2 : planes {y, y-1}    lane +3 : planes {y-1, y-2}
```

No lane then holds a pair differing by two, so no shift by two can reuse a cell.
That invariant is `eowHeadOffsets_lane_planes`, and it is proved not by deciding
lane pairs but from the single per-offset classification
`eowHeadOffsets_plane_lane`, which separates the two plane pairs that differ by
two in the lane coordinate. The blocker loop and the rail launch are
correspondingly pushed east, so that the loop never occupies `z = 0` in the
lanes `+1` and `+2` that the *next* row's staircase will need.

Note the asymmetry this leaves for later: at row distance one the plane ranges
overlap and the invariant rules out shared cells; at row distance two or more
the ranges are disjoint, which rules out shared cells for a different and much
cheaper reason — but it does **not** by itself rule out `L1` contact, because
the ranges are then merely adjacent. Non-adjacency at distance two is a separate
coordinate fact and is proved separately, in `EowContact.lean`.

## The three blocks

| block | cells | description |
| --- | --- | --- |
| `eowHead` | `38` | fixed hub, staircase, blocker, and seal offsets |
| `eowRail` | `4 * width + 7` | generated west-running rail at height `5` |
| `eowTailBlock` | `7` | fixed descent and arrival offsets at column `0` |

Total `4 * width + 52`, linear in the width. The rail sits two micro-layers above
the body's maximum height, and the descent one lane west of the body; both are
proved as window statements rather than assumed.

## Endpoint conventions

Exactly two endpoint sharings, both deliberate:

* the route's head **is** the last ordinary column's phase `25`, so a dynamic
  placement appends `eowRoute.tail`;
* the route's last cell **is** the next row's column-`0` hub, so the following
  row is appended as `generatedRow.tail`.

The endpoint-bearing full `eowRoute` is the primary object, because it is the
list whose `Nodup` and `IsChain` are meaningful.

## Scope

Coordinates only: no tile, no glue, and no frozen pitch or inventory.

Section 9 does fix the **probe-marker rail**, because the staircase already
places it: the marker and its connector are two cells the route lays down
anyway, and naming them costs no new coordinate. What section 9 does *not* do is
assign roles — which marker is the end-of-probe one, and which is ordinary — or
say anything about glue. The zero anchor and the stem remain entirely outside
this module.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace EowRoute

open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence

/-! ## 1. The generated return rail

A west-running segment at a fixed plane and micro-height, generated from
`List.range` exactly as the row body is: the index set is the parameterized
object, and every fact the rail needs is proved symbolically from it. No table
of rail cells is written down. -/

/-- The rail cell at index `j`: the `j`-th step west from `c`, at plane `y` and
micro-height `5`. -/
def railCell (c y : ℤ) (j : ℕ) : Tile.Geometry.Position 3 := pt (c - (j : ℤ)) y 5

/-- Distinct indices give distinct rail cells: the rail is strictly monotone in
its lane coordinate. -/
theorem railCell_injective (c y : ℤ) : Function.Injective (railCell c y) := by
  intro a b h
  have := congrFun h 0
  simp only [railCell, Layout.pt_zero] at this
  omega

/-- `rail c y n` is the `n` cells running west from `c` at plane `y` and
micro-height `5`. -/
def rail (c y : ℤ) (n : ℕ) : List (Tile.Geometry.Position 3) :=
  (List.range n).map (railCell c y)

/-- The rail has exactly the requested number of cells. -/
@[simp] theorem length_rail (c y : ℤ) (n : ℕ) : (rail c y n).length = n := by
  simp [rail]

/-- **Membership in the rail** is membership in the image of its index range.
This is the elimination rule every disjointness argument below consumes. -/
theorem mem_rail_iff (c y : ℤ) (n : ℕ) (p : Tile.Geometry.Position 3) :
    p ∈ rail c y n ↔ ∃ j, j < n ∧ railCell c y j = p := by
  simp [rail, List.mem_map, List.mem_range]

/-- The rail places no cell twice. -/
theorem nodup_rail (c y : ℤ) (n : ℕ) : (rail c y n).Nodup :=
  (List.nodup_range).map (railCell_injective c y)

/-- The first cell of a nonempty rail is its eastern start. -/
theorem head?_rail (c y : ℤ) (n : ℕ) :
    (rail c y (n + 1)).head? = some (railCell c y 0) := by
  simp [rail, List.range_succ_eq_map]

/-- The last cell of a nonempty rail is its western end. -/
theorem getLast?_rail (c y : ℤ) (n : ℕ) :
    (rail c y (n + 1)).getLast? = some (railCell c y n) := by
  simp [rail, List.range_succ]

/-- The rail is a grid path: every step is a single `-x` unit step. -/
theorem isChain_rail (c y : ℤ) (n : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (rail c y n) := by
  induction n with
  | zero => simp [rail]
  | succ m ih =>
    rw [rail, List.range_succ, List.map_append]
    refine ih.append (by simp) ?_
    intro x hx y' hy'
    obtain rfl : railCell c y m = y' := by simpa using hy'
    cases m with
    | zero => simp [rail] at hx
    | succ k =>
      obtain rfl : railCell c y k = x := by
        rw [getLast?_rail] at hx
        simpa using hx
      refine adjacent_x (Or.inr ?_)
      push_cast
      ring

/-- Every rail cell lies in the plane `y` at micro-height `5`. The micro-height
is the window that separates the rail from every ordinary column, whose heights
never exceed three in absolute value. -/
theorem rail_plane (c y : ℤ) (n : ℕ) {p : Tile.Geometry.Position 3}
    (hp : p ∈ rail c y n) : p 1 = y ∧ p 2 = 5 := by
  obtain ⟨j, _, rfl⟩ := (mem_rail_iff c y n p).mp hp
  exact ⟨rfl, rfl⟩

/-- Every rail cell lies in the lane window the rail sweeps. -/
theorem rail_x_bounds (c y : ℤ) (n : ℕ) {p : Tile.Geometry.Position 3}
    (hp : p ∈ rail c y n) : c - (n : ℤ) + 1 ≤ p 0 ∧ p 0 ≤ c := by
  obtain ⟨j, hj, rfl⟩ := (mem_rail_iff c y n p).mp hp
  simp only [railCell, Layout.pt_zero]
  omega

/-! ## 2. The two fixed blocks

Both are offset tables placed by `Incidence.placeOffset`, the same translation
the ordinary columns use, so there is one source of truth for each block and no
literal coordinate list can drift from it. The head is anchored at the lane
`columnBase width`; the arrival block at the lane of column `0`. -/

/-- The thirty-eight offsets of the end-of-word head, relative to the lane
`columnBase width` and the plane `sweepPlane r`.

Reading the table: `0` is the already occupied exit of the last ordinary column;
`1` the current end-of-word hub; `2` its outward door; `3`–`8` the three-lane
staircase, two consecutive planes per lane; `12` and `24` the `+z` and `-z`
blockers; `37` the sealed launch of the return rail. Everything from `9` onward
lies in the single plane `-2`, which is why the staircase is the only part of
the head that can interact with the next row's copy. -/
def eowHeadOffsets : List (ℤ × ℤ × ℤ) :=
  [(-1, 0, 0), (0, 0, 0), (0, 1, 0),
   (1, 1, 0), (1, 0, 0),
   (2, 0, 0), (2, -1, 0),
   (3, -1, 0), (3, -2, 0),
   (3, -2, 1), (2, -2, 1), (1, -2, 1), (0, -2, 1),
   (0, -2, 2), (1, -2, 2), (2, -2, 2), (3, -2, 2), (4, -2, 2),
   (4, -2, 1), (4, -2, 0), (4, -2, -1),
   (3, -2, -1), (2, -2, -1), (1, -2, -1), (0, -2, -1),
   (0, -2, -2), (1, -2, -2), (2, -2, -2), (3, -2, -2), (4, -2, -2),
   (5, -2, -2), (5, -2, -1), (5, -2, 0), (5, -2, 1), (5, -2, 2),
   (5, -2, 3), (5, -2, 4), (5, -2, 5)]

/-- The head has thirty-eight cells. -/
@[simp] theorem length_eowHeadOffsets : eowHeadOffsets.length = 38 := by simp [eowHeadOffsets]

/-- The head offsets are pairwise distinct. A constant finite table, so a
decision procedure is appropriate; nothing parametric is decided here. -/
theorem nodup_eowHeadOffsets : eowHeadOffsets.Nodup := by decide

/-- **Per-offset plane classification of the head.** Each of the four planes the
head occupies constrains the lane and micro-height of its cells:

* plane `+1` — the door and the first staircase cell — lies at `dz = 0` and
  `dx ≤ 1`;
* plane `0` — the exit, the hub and the first two staircase lanes — lies at
  `dz = 0` and `dx ≤ 2`;
* plane `-1` — the last two staircase lanes — lies at `dz = 0` and `dx ≥ 2`;
* plane `-2` — everything else — meets `dz = 0` only at `dx ≥ 3`.

This is a single statement about one offset, so it is proved by one pass over
the constant table rather than by a decision over pairs. -/
theorem eowHeadOffsets_plane_lane (a b c : ℤ) (ht : (a, b, c) ∈ eowHeadOffsets) :
    (b = 1 ∧ a ≤ 1 ∧ c = 0) ∨ (b = 0 ∧ a ≤ 2 ∧ c = 0) ∨
      (b = -1 ∧ 2 ≤ a ∧ c = 0) ∨ (b = -2 ∧ (c ≠ 0 ∨ 3 ≤ a)) := by
  simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  omega

/-- **The staircase invariant, at the offset level.** No lane `(dx, dz)` of the
head carries two planes differing by exactly two.

This is the whole reason consecutive rows can coexist. Rows are two planes
apart, so the next row's head is this one shifted by `-2` in the plane
coordinate; a shared cell would be a lane holding both `dy` and `dy - 2`. Only
two plane pairs differ by two here, `(1, -1)` and `(0, -2)`, and
`eowHeadOffsets_plane_lane` separates each of them in the lane coordinate: the
plane `+1` cells sit west of `dx = 2` while the plane `-1` cells sit at or east
of it, and the plane `0` cells sit west of `dx = 3` while the plane `-2` cells
that share their micro-height `0` sit at or east of it.

The proof is therefore linear arithmetic on one per-offset classification, not a
decision over the `38 × 38` pairs. -/
theorem eowHeadOffsets_lane_planes (a b c a' b' c' : ℤ)
    (ht : (a, b, c) ∈ eowHeadOffsets) (hu : (a', b', c') ∈ eowHeadOffsets)
    (hx : a = a') (hz : c = c') : b ≠ b' - 2 := by
  have h1 := eowHeadOffsets_plane_lane a b c ht
  have h2 := eowHeadOffsets_plane_lane a' b' c' hu
  omega

/-- The seven offsets of the arrival block, relative to the lane of column `0`:
the descent one lane west of the whole body, then the two cells that reach the
next row's least significant hub. -/
def eowTailOffsets : List (ℤ × ℤ × ℤ) :=
  [(-2, -2, 4), (-2, -2, 3), (-2, -2, 2), (-2, -2, 1), (-2, -2, 0),
   (-1, -2, 0), (0, -2, 0)]

/-- The arrival block has seven cells. -/
@[simp] theorem length_eowTailOffsets : eowTailOffsets.length = 7 := rfl

/-- The arrival offsets are pairwise distinct. -/
theorem nodup_eowTailOffsets : eowTailOffsets.Nodup := by decide

variable (width r : ℕ)

/-- The generated head block of the end-of-word route. -/
def eowHead : List (Tile.Geometry.Position 3) :=
  eowHeadOffsets.map (placeOffset width r)

/-- The generated arrival block of the end-of-word route. -/
def eowTailBlock : List (Tile.Geometry.Position 3) :=
  eowTailOffsets.map (placeOffset 0 r)

/-- The generated return rail: `4 * width + 7` cells running west at
micro-height `5` in the next row's plane, from one lane west of the seal to one
lane west of the body. -/
def eowRail : List (Tile.Geometry.Position 3) :=
  rail (columnBase width + 4) (sweepPlane r - 2) (4 * width + 7)

/-- **The end-of-word and return route**, from the already occupied exit of the
last ordinary column to the hub of the next row. -/
def eowRoute : List (Tile.Geometry.Position 3) :=
  eowHead width r ++ eowRail width r ++ eowTailBlock r

/-! ## 3. Lengths, and physical linear size -/

/-- The head block has thirty-eight cells. -/
@[simp] theorem length_eowHead : (eowHead width r).length = 38 := by
  simp [eowHead]

/-- The arrival block has seven cells. -/
@[simp] theorem length_eowTailBlock : (eowTailBlock r).length = 7 := by
  simp [eowTailBlock]

/-- The rail has `4 * width + 7` cells. -/
@[simp] theorem length_eowRail : (eowRail width r).length = 4 * width + 7 := by
  simp [eowRail]

/-- **The route has exactly `4 * width + 52` cells**: linear in the width, with
the rail contributing the `4 * width` and the two fixed blocks together with the
rail's constant overhang contributing the `52`. -/
@[simp] theorem length_eowRoute : (eowRoute width r).length = 4 * width + 52 := by
  simp only [eowRoute, List.length_append, length_eowHead, length_eowRail,
    length_eowTailBlock]
  omega

/-! ## 4. Block windows

Three coordinate windows, one per block. They are what make the cross-block
disjointness arguments structural rather than case analyses over pairs. -/

/-- Every head cell lies at or east of the last ordinary column's exit lane. -/
theorem eowHead_x_lower {p : Tile.Geometry.Position 3}
    (hp : p ∈ eowHead width r) : columnBase width - 1 ≤ p 0 := by
  simp only [eowHead, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨a, b, c⟩ := t
  simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_zero]
  omega

/-- The only head cell at the rail's micro-height is the seal, and it lies one
lane east of the rail's eastern end. -/
theorem eowHead_high_lane {p : Tile.Geometry.Position 3}
    (hp : p ∈ eowHead width r) (h5 : p 2 = 5) : p 0 = columnBase width + 5 := by
  simp only [eowHead, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨a, b, c⟩ := t
  simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_zero, Layout.pt_two] at h5 ⊢
  omega

/-- Every arrival cell lies at or west of the body's least significant lane. -/
theorem eowTailBlock_x_upper {p : Tile.Geometry.Position 3}
    (hp : p ∈ eowTailBlock r) : p 0 ≤ 0 := by
  simp only [eowTailBlock, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨a, b, c⟩ := t
  simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_zero, columnBase, Nat.cast_zero, mul_zero,
    zero_add]
  omega

/-- Every arrival cell lies strictly below the rail's micro-height. -/
theorem eowTailBlock_z_upper {p : Tile.Geometry.Position 3}
    (hp : p ∈ eowTailBlock r) : p 2 ≤ 4 := by
  simp only [eowTailBlock, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨a, b, c⟩ := t
  simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_two]
  omega

/-! ## 5. Cross-block disjointness

Each pair of blocks is separated by a different coordinate: head from rail by
micro-height (with the seal separated by lane instead), head from arrival by
lane, rail from arrival by micro-height. -/

/-- The head and the rail share no cell. -/
theorem eowHead_disjoint_eowRail {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowHead width r) (hq : q ∈ eowRail width r) : p ≠ q := by
  intro h
  subst h
  have h5 := (rail_plane _ _ _ hq).2
  have hx := (rail_x_bounds _ _ _ hq).2
  have := eowHead_high_lane width r hp h5
  omega

/-- The head and the arrival block share no cell, for every positive width. -/
theorem eowHead_disjoint_eowTailBlock (hw : 1 ≤ width)
    {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowHead width r) (hq : q ∈ eowTailBlock r) : p ≠ q := by
  have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
  intro h
  subst h
  have h1 := eowHead_x_lower width r hp
  have h2 := eowTailBlock_x_upper r hq
  simp only [columnBase] at h1
  omega

/-- The rail and the arrival block share no cell. -/
theorem eowRail_disjoint_eowTailBlock {p q : Tile.Geometry.Position 3}
    (hp : p ∈ eowRail width r) (hq : q ∈ eowTailBlock r) : p ≠ q := by
  intro h
  subst h
  have h5 := (rail_plane _ _ _ hp).2
  have h4 := eowTailBlock_z_upper r hq
  omega

/-! ## 6. The route places no cell twice -/

/-- **The route is `Nodup`.** Each block is internally distinct — the two fixed
tables by a decision on constant data transported along the injective placement,
the rail by monotonicity — and the three blocks are pairwise disjoint by the
window arguments of section 5. -/
theorem nodup_eowRoute (hw : 1 ≤ width) : (eowRoute width r).Nodup := by
  have hhead : (eowHead width r).Nodup :=
    nodup_eowHeadOffsets.map (placeOffset_injective width r)
  have htail : (eowTailBlock r).Nodup :=
    nodup_eowTailOffsets.map (placeOffset_injective 0 r)
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hhead, nodup_rail _ _ _, ?_⟩,
    htail, ?_⟩
  · intro a ha b hb
    exact eowHead_disjoint_eowRail width r ha hb
  · intro a ha b hb
    rcases List.mem_append.mp ha with h | h
    · exact eowHead_disjoint_eowTailBlock width r hw h hb
    · exact eowRail_disjoint_eowTailBlock width r h hb

/-! ## 7. Endpoints and the route -/

/-- **The route starts at the exit of the last ordinary column.** For
`width = n + 1` the first cell is phase `25` of column `n`, whatever that
column's bits are: the exit cell does not depend on them. This is the first of
the two deliberate endpoint sharings. -/
theorem head?_eowRoute (n : ℕ) (bI bO : Bool) :
    (eowRoute (n + 1) r).head? = some (columnCell n r bI bO 25) := by
  rw [eowRoute, columnCell_exit]
  simp only [eowHead, eowHeadOffsets, List.map_cons, List.cons_append,
    List.head?_cons, Option.some.injEq, placeOffset]
  rw [pt_eq_iff]
  refine ⟨?_, by simp, rfl⟩
  simp only [columnBase]
  push_cast
  ring

/-- **The route ends at the next row's least significant hub.** This is the
second deliberate endpoint sharing, and it is why the following row is appended
as `GeneratedRow.generatedRow.tail`. -/
theorem getLast?_eowRoute : (eowRoute width r).getLast? = some (armCell 0 (r + 1)) := by
  rw [eowRoute, armCell, sweepPlane_succ]
  simp only [eowTailBlock, eowTailOffsets, List.map_cons, List.map_nil,
    placeOffset, columnBase]
  simp only [CharP.cast_eq_zero, mul_zero, Int.reduceNeg, zero_add, add_zero,
    List.append_assoc, List.getLast?_append, List.getLast?_cons_cons,
    List.getLast?_singleton, Option.some_or, Option.some.injEq]
  rw [pt_eq_iff]
  exact ⟨rfl, by ring, rfl⟩

/-- The head block ends at the seal. -/
theorem getLast?_eowHead :
    (eowHead width r).getLast? = some (placeOffset width r (5, -2, 5)) := by
  simp [eowHead, eowHeadOffsets]

/-- The arrival block starts at the top of the descent, one lane west of the
body and one micro-layer below the rail. -/
theorem head?_eowTailBlock :
    (eowTailBlock r).head? = some (pt (-2) (sweepPlane r - 2) 4) := by
  simp only [eowTailBlock, eowTailOffsets, List.map_cons, List.head?_cons,
    Option.some.injEq, placeOffset, columnBase]
  rw [pt_eq_iff]
  refine ⟨by omega, by ring, rfl⟩

/-- The rail ends one lane west of the body, at its own micro-height. -/
theorem getLast?_eowRail :
    (eowRail width r).getLast? = some (pt (-2) (sweepPlane r - 2) 5) := by
  simp only [eowRail]
  rw [show 4 * width + 7 = (4 * width + 6) + 1 from rfl, getLast?_rail]
  simp only [railCell, Option.some.injEq]
  rw [pt_eq_iff]
  refine ⟨?_, rfl, rfl⟩
  simp only [columnBase]
  omega

/-- The rail starts one lane west of the seal. -/
theorem head?_eowRail :
    (eowRail width r).head? = some (pt (columnBase width + 4) (sweepPlane r - 2) 5) := by
  simp only [eowRail]
  rw [show 4 * width + 7 = (4 * width + 6) + 1 from rfl, head?_rail]
  simp [railCell]

/-- **The whole route is a grid path.** Each block is a chain, and the two block
boundaries are single unit steps: the seal to the rail's eastern end is one `-x`
step, and the rail's western end to the top of the descent is one `-z` step. -/
theorem isChain_eowRoute :
    List.IsChain Tile.Geometry.Adjacent (eowRoute width r) := by
  have hhead : List.IsChain Tile.Geometry.Adjacent (eowHead width r) := by
    simp only [eowHead, eowHeadOffsets, List.map_cons, List.map_nil, placeOffset]
    repeat' apply List.IsChain.cons_cons
    all_goals first
      | exact List.IsChain.singleton _
      | exact adjacent_x (by omega)
      | exact adjacent_y (by omega)
      | exact adjacent_z (by omega)
  have htail : List.IsChain Tile.Geometry.Adjacent (eowTailBlock r) := by
    simp only [eowTailBlock, eowTailOffsets, List.map_cons, List.map_nil,
      placeOffset]
    repeat' apply List.IsChain.cons_cons
    all_goals first
      | exact List.IsChain.singleton _
      | exact adjacent_x (by omega)
      | exact adjacent_y (by omega)
      | exact adjacent_z (by omega)
  have hrail : List.IsChain Tile.Geometry.Adjacent (eowRail width r) :=
    isChain_rail _ _ _
  refine (hhead.append hrail ?_).append htail ?_
  · intro x hx y' hy'
    rw [getLast?_eowHead] at hx
    rw [head?_eowRail] at hy'
    simp only [Option.mem_def, Option.some.injEq] at hx hy'
    subst hx
    subst hy'
    simp only [placeOffset]
    exact adjacent_x (Or.inr (by ring))
  · intro x hx y' hy'
    rw [head?_eowTailBlock] at hy'
    rw [List.getLast?_append, getLast?_eowRail] at hx
    simp only [Option.mem_def, Option.some_or, Option.some.injEq] at hx hy'
    subst hx
    subst hy'
    exact adjacent_z (Or.inr (by norm_num))

/-! ## 8. The cells the route must not place, and the two blockers -/

/-- **The next row's end-of-word hub is never placed.** Its vacancy is what lets
the next row select its own end-of-word continuation by occupancy. -/
theorem hnext_not_mem (hw : 1 ≤ width) : armCell width (r + 1) ∉ eowRoute width r := by
  have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
  intro hmem
  rw [armCell, sweepPlane_succ] at hmem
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

/-- **The next row's ordinary-bit guard cell is never placed.** At end of word
that cell must stay vacant; only ordinary bits get a guard. -/
theorem gnext_not_mem (hw : 1 ≤ width) : guardCell width r ∉ eowRoute width r := by
  have hwz : (1 : ℤ) ≤ (width : ℤ) := by exact_mod_cast hw
  intro hmem
  rw [guardCell] at hmem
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
  · have h1 := (rail_plane _ _ _ hr).1
    simp only [Layout.pt_one] at h1
    omega
  · simp only [eowTailBlock, List.mem_map] at ht
    obtain ⟨t, ht', heq⟩ := ht
    obtain ⟨a, b, c⟩ := t
    rw [placeOffset, pt_eq_iff] at heq
    simp only [columnBase, sweepPlane, Nat.cast_zero, mul_zero, zero_add] at heq
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht'
    omega

/-- The `+z` blocker: the write bump of a one, at the end-of-word lane. -/
def blockerPlus : Tile.Geometry.Position 3 := writeBumpCell width r true

/-- The `-z` blocker: the write bump of a zero, at the end-of-word lane. -/
def blockerMinus : Tile.Geometry.Position 3 := writeBumpCell width r false

/-- The sealed launch of the return rail. -/
def sealCell : Tile.Geometry.Position 3 := placeOffset width r (5, -2, 5)

/-- The `+z` blocker sits at index `12` of the route. -/
theorem eowRoute_getElem_blockerPlus :
    (eowRoute width r)[12]'(by simp) = blockerPlus width r := by
  simp only [eowRoute, blockerPlus, writeBumpCell, signOf_true]
  rfl

/-- The `-z` blocker sits at index `24` of the route. -/
theorem eowRoute_getElem_blockerMinus :
    (eowRoute width r)[24]'(by simp) = blockerMinus width r := by
  simp only [eowRoute, blockerMinus, writeBumpCell, signOf_false]
  rfl

/-- The seal sits at index `37` of the route. -/
theorem eowRoute_getElem_seal :
    (eowRoute width r)[37]'(by simp) = sealCell width r := by
  simp only [eowRoute, sealCell]
  rfl

/-- **Each blocker is placed exactly once.** Uniqueness of the index follows
from `nodup_eowRoute`; together with the `getElem` facts above this pins both
blockers to their single occurrence. -/
theorem blockerPlus_index_unique (hw : 1 ≤ width) {t : ℕ} (ht : t < 4 * width + 52)
    (h : (eowRoute width r)[t]'(by simpa using ht) = blockerPlus width r) : t = 12 := by
  have hnd := nodup_eowRoute width r hw
  have h12 := eowRoute_getElem_blockerPlus width r
  have := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨t, by simpa using ht⟩) (a₂ := ⟨12, by simp⟩) (by simpa using h.trans h12.symm)
  simpa using congrArg Fin.val this

/-- **The `-z` blocker is placed exactly once.** -/
theorem blockerMinus_index_unique (hw : 1 ≤ width) {t : ℕ} (ht : t < 4 * width + 52)
    (h : (eowRoute width r)[t]'(by simpa using ht) = blockerMinus width r) : t = 24 := by
  have hnd := nodup_eowRoute width r hw
  have h24 := eowRoute_getElem_blockerMinus width r
  have := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨t, by simpa using ht⟩) (a₂ := ⟨24, by simp⟩) (by simpa using h.trans h24.symm)
  simpa using congrArg Fin.val this

/-- **Both blockers precede the seal on the route.** At the geometry layer this
is the statement that their indices are smaller; the dynamic consequence — that
no return placement is enabled before both blockers exist — belongs to the later
serialization argument and is not claimed here. -/
theorem blockers_before_seal : (12 : ℕ) < 37 ∧ (24 : ℕ) < 37 := by omega

/-! ## 9. The probe-marker rail, read off the staircase

The staircase's third lane already *is* the probe-marker rail, and this section
names it. No coordinate changes.

Take the marker of row `r` to be the staircase cell at plane `sweepPlane r - 1`,

```text
markerCell width r      = route r index 7  = (columnBase width + 3, sweepPlane r - 1, 0)
markerConnector width r = route r index 8  = (columnBase width + 3, sweepPlane r - 2, 0)
markerCell width (r+1)  = route (r+1) index 7 = (columnBase width + 3, sweepPlane r - 3, 0)
```

Then `markerCell r → markerConnector r → markerCell (r+1)` is an oriented
two-edge rail, every edge one inward `-y` step.

**The connector is essential, not decoration.** Rows are two planes apart, so one
marker cell per row is at `L1` distance *two* from the next row's marker and the
two are not adjacent — `markerCell_not_adjacent_next` states exactly that. A
rail of bare one-cell-per-row markers would therefore be disconnected. It is the
connector, which the staircase places anyway on its way from plane
`sweepPlane r - 1` to the bump plane, that joins consecutive markers into a
single ordered rail.

Role assignment is deferred with the rest of the inventory: row `0`'s marker will
carry the end-of-probe role and every later row an ordinary one, and the zero
termination can share the staircase prefix through index `8` and divert before
the blocker at index `12`, so it never has to prepare a wrapped row. None of
that is claimed here; this section fixes coordinates and adjacency only. -/

/-- The **probe marker** of row `r`: the staircase cell in the rail plane of
that row, at the turn lane `columnBase width + 3`. It is index `7` of the
route. -/
def markerCell : Tile.Geometry.Position 3 := placeOffset width r (3, -1, 0)

/-- The **marker connector** of row `r`: the staircase cell one inward step
below the marker, at the same lane. It is index `8` of the route, and it is what
makes the marker rail connected across the two-plane row pitch. -/
def markerConnector : Tile.Geometry.Position 3 := placeOffset width r (3, -2, 0)

/-- The marker is index `7` of the route. -/
theorem eowRoute_getElem_markerCell :
    (eowRoute width r)[7]'(by simp) = markerCell width r := rfl

/-- The connector is index `8` of the route, immediately after the marker, so
the rail is laid down in route order. -/
theorem eowRoute_getElem_markerConnector :
    (eowRoute width r)[8]'(by simp) = markerConnector width r := rfl

/-- **Marker to connector, oriented**: one inward `-y` step. -/
theorem oriented_marker_connector :
    markerConnector width r =
      Tile.Geometry.Position.translate Layout.inward.step (markerCell width r) := by
  rw [markerCell, markerConnector, placeOffset, placeOffset, translate_pt,
    pt_eq_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Layout.inward, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  all_goals omega

/-- **Connector to the next row's marker, oriented**: again one inward `-y`
step. Together with `oriented_marker_connector` this is the two-edge rail. -/
theorem oriented_connector_nextMarker :
    markerCell width (r + 1) =
      Tile.Geometry.Position.translate Layout.inward.step
        (markerConnector width r) := by
  rw [markerCell, markerConnector, placeOffset, placeOffset, sweepPlane_succ,
    translate_pt, pt_eq_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Layout.inward, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  all_goals omega

/-- The undirected corollary: the marker is adjacent to its connector. -/
theorem adjacent_marker_connector :
    Tile.Geometry.Adjacent (markerCell width r) (markerConnector width r) :=
  ⟨Layout.inward, oriented_marker_connector width r⟩

/-- The undirected corollary: the connector is adjacent to the next row's
marker. -/
theorem adjacent_connector_nextMarker :
    Tile.Geometry.Adjacent (markerConnector width r) (markerCell width (r + 1)) :=
  ⟨Layout.inward, oriented_connector_nextMarker width r⟩

/-- **Consecutive markers are not adjacent.** This is why the connector exists:
the row pitch is two planes, so the markers of consecutive rows are at `L1`
distance two, and a rail of bare markers would be disconnected. -/
theorem markerCell_not_adjacent_next :
    ¬ Tile.Geometry.Adjacent (markerCell width r) (markerCell width (r + 1)) := by
  refine not_adjacent_of_gap 1 (Or.inl ?_)
  simp only [markerCell, placeOffset, Layout.pt_one, sweepPlane_succ]
  omega

/-- The two blockers are distinct cells: they are the two opposite bit doors. -/
theorem blockerPlus_ne_blockerMinus : blockerPlus width r ≠ blockerMinus width r := by
  intro h
  rw [blockerPlus, blockerMinus, writeBumpCell, writeBumpCell] at h
  have := congrFun h 2
  simp only [Layout.pt_two, signOf_true, signOf_false] at this
  omega

end EowRoute
end CounterProbe
end Gadgets
end Tile
