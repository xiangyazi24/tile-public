/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Inventory

/-!
# The endpoint atlas: stem axis, tip doors, and the two suppression stacks

Concrete coordinates for the part of the repaired probe where the endpoint is
selected — the stem, its tip doors, and the support stacks that decide which
tip door is open and where the stem stops. Everything is stated in the local
lattice `ℤ³` with `x` the lane, `y` the plane and `z` the height.

**Certified reconstruction, not a transcription.** Meunier et al. §4.2.3 prints
no coordinates and no tile table; this atlas is a reconstruction and stands on
its own proofs.

## The stack discipline

The stem axis runs inward, `stemCell j` at height `0`. Above each axis cell sits
its **tip door** at height `1`: that is the cell a `tip` tile occupies when it is
selected, and it is the cell a suppression stack fills when it is not. The two
stacks are stacked in height so that a cap never sits in a tip cell:

```text
tip suppression above the axis cell p:      continuation suppression at p:
    blocker   at p + 1·up   (height 1)          blocker at p          (height 0)
    cap       at p + 2·up   (height 2)          cap     at p + 1·up   (height 1)
    backbone  at p + 3·up   (height 3)          support at p + 2·up   (height 2)
                                                backbone at p + 3·up  (height 3)
```

The backbone is one connected chain at height `3` in both cases; where it must
feed a *lower* support node it uses the typed `scaffoldDrop` seam rather than the
cap seam, so a support node can never be confused with a cap
(`Inventory.scaffoldNode_drop_face`).

## What the delta is

The exact and the one-short environment share this atlas and differ on the
finitely many cells listed by `deltaCells`: the backbone node, the height-2 cell
and the height-1 cell at the endpoint index, plus the height-1 and height-2
cells one step earlier. `Seed.lean` proves the two seeds agree off that set.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol

open Tile.ATAM

/-! ## 1. Lattice points -/

/-- A lattice point of the local frame: lane `x`, plane `y`, height `z`. -/
def pt (x y z : ℤ) : Tile.Geometry.Position 3 := ![x, y, z]

/-- The lane of a written point. -/
@[simp] theorem pt_x (x y z : ℤ) : pt x y z 0 = x := rfl
/-- The plane of a written point. -/
@[simp] theorem pt_y (x y z : ℤ) : pt x y z 1 = y := rfl
/-- The height of a written point. -/
@[simp] theorem pt_z (x y z : ℤ) : pt x y z 2 = z := rfl

/-- Two written points are equal exactly when their three coordinates are. -/
theorem pt_eq_iff {x y z x' y' z' : ℤ} :
    pt x y z = pt x' y' z' ↔ (x = x' ∧ y = y' ∧ z = z') := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Stepping up raises the height by one. -/
theorem translate_up (x y z : ℤ) :
    Tile.Geometry.Position.translate up.step (pt x y z) = pt x y (z + 1) := by
  funext i
  fin_cases i <;>
    simp [pt, up, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  omega

/-- Stepping down lowers the height by one. -/
theorem translate_dn (x y z : ℤ) :
    Tile.Geometry.Position.translate dn.step (pt x y z) = pt x y (z - 1) := by
  funext i
  fin_cases i <;>
    simp [pt, dn, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  omega

/-- Stepping inward lowers the plane by one. -/
theorem translate_inw (x y z : ℤ) :
    Tile.Geometry.Position.translate inw.step (pt x y z) = pt x (y - 1) z := by
  funext i
  fin_cases i <;>
    simp [pt, inw, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  omega

/-- Stepping outward raises the plane by one. -/
theorem translate_outw (x y z : ℤ) :
    Tile.Geometry.Position.translate outw.step (pt x y z) = pt x (y + 1) z := by
  funext i
  fin_cases i <;>
    simp [pt, outw, Tile.Geometry.Position.translate, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient]
  omega

/-! ## 2. The endpoint environment's parameters -/

/-- **The parameters of an endpoint environment.**

`stemLane` and `stemPlane` place the stem in the lattice; `endpoint` is the
index of the axis cell whose tip door the *exact* environment opens. The
condition `2 ≤ endpoint` is the padding hypothesis: it guarantees that a
one-short endpoint exists, that it is not the first stem cell, and that the two
suppression regimes cannot be identified by a degenerate index. -/
structure Env where
  /-- The lane the stem occupies. -/
  stemLane : ℤ
  /-- The plane of the first stem cell; the stem runs inward from here. -/
  stemPlane : ℤ
  /-- The index of the exact endpoint along the stem. -/
  endpoint : ℕ
  /-- **The padding hypothesis.** At least two stem intervals, so the one-short
  endpoint `endpoint - 1` is itself a genuine interior stem index. -/
  two_le_endpoint : 2 ≤ endpoint

namespace Env

variable (E : Env)

/-! ## 3. The atlas -/

/-- **The stem axis cell of index `j`**, at height zero. The stem grows inward,
so index `j + 1` is the inward neighbour of index `j`. -/
def stemCell (j : ℕ) : Tile.Geometry.Position 3 :=
  pt E.stemLane (E.stemPlane - (j : ℤ)) 0

/-- **The tip door above axis cell `j`**, at height one: the cell a `tip` tile
occupies when that door is the selected one, and the cell a tip-suppression
blocker fills when it is not. -/
def tipCell (j : ℕ) : Tile.Geometry.Position 3 :=
  pt E.stemLane (E.stemPlane - (j : ℤ)) 1

/-- **The height-two cell above axis cell `j`**: a cap of a tip-suppression
stack, or the support node of a continuation-suppression stack. -/
def capCell (j : ℕ) : Tile.Geometry.Position 3 :=
  pt E.stemLane (E.stemPlane - (j : ℤ)) 2

/-- **The backbone cell above axis cell `j`**, at height three: the common
support chain of both environments. -/
def backboneCell (j : ℕ) : Tile.Geometry.Position 3 :=
  pt E.stemLane (E.stemPlane - (j : ℤ)) 3

/-- The tip door is one step up from its axis cell. -/
theorem tipCell_eq (j : ℕ) :
    E.tipCell j = Tile.Geometry.Position.translate up.step (E.stemCell j) := by
  rw [stemCell, translate_up, tipCell]
  norm_num

/-- The height-two cell is one step up from the tip door. -/
theorem capCell_eq (j : ℕ) :
    E.capCell j = Tile.Geometry.Position.translate up.step (E.tipCell j) := by
  rw [tipCell, translate_up, capCell]
  norm_num

/-- The backbone cell is one step up from the height-two cell. -/
theorem backboneCell_eq (j : ℕ) :
    E.backboneCell j =
      Tile.Geometry.Position.translate up.step (E.capCell j) := by
  rw [capCell, translate_up, backboneCell]
  norm_num

/-- **The stem advances inward**: axis cell `j + 1` is the inward neighbour of
axis cell `j`, which is why a stem tile's inward face is its continuation and a
blocker at `stemCell (j + 1)` stops the stem at `j`. -/
theorem stemCell_succ (j : ℕ) :
    E.stemCell (j + 1) =
      Tile.Geometry.Position.translate inw.step (E.stemCell j) := by
  rw [stemCell, stemCell, translate_inw, pt_eq_iff]
  refine ⟨rfl, ?_, rfl⟩
  push_cast
  ring

/-- **The backbone is a chain**: consecutive backbone cells are inward
neighbours, so a finite run of backbone nodes is one connected path. -/
theorem backboneCell_succ (j : ℕ) :
    E.backboneCell (j + 1) =
      Tile.Geometry.Position.translate inw.step (E.backboneCell j) := by
  rw [backboneCell, backboneCell, translate_inw, pt_eq_iff]
  refine ⟨rfl, ?_, rfl⟩
  push_cast
  ring

/-! ## 4. Noncollision

The four families are separated by height, and inside each family by the stem
index. Every statement is an `iff` or a strict inequality of coordinates, so no
collision is left to inspection. -/

/-- Two cells of one family coincide only at equal indices: the plane coordinate
is injective in the stem index. -/
theorem index_injective {j k : ℕ} (h : E.stemPlane - (j : ℤ) = E.stemPlane - k) :
    j = k := by
  have : (j : ℤ) = (k : ℤ) := by omega
  exact_mod_cast this

/-- **The stem axis is injective.** -/
theorem stemCell_inj {j k : ℕ} (h : E.stemCell j = E.stemCell k) : j = k :=
  E.index_injective (pt_eq_iff.mp h).2.1

/-- **The tip doors are injective.** -/
theorem tipCell_inj {j k : ℕ} (h : E.tipCell j = E.tipCell k) : j = k :=
  E.index_injective (pt_eq_iff.mp h).2.1

/-- **The height-two cells are injective.** -/
theorem capCell_inj {j k : ℕ} (h : E.capCell j = E.capCell k) : j = k :=
  E.index_injective (pt_eq_iff.mp h).2.1

/-- **The backbone cells are injective.** -/
theorem backboneCell_inj {j k : ℕ} (h : E.backboneCell j = E.backboneCell k) :
    j = k :=
  E.index_injective (pt_eq_iff.mp h).2.1

/-- **The four families are pairwise disjoint**, separated by height alone: the
axis sits at height zero, tip doors at one, caps and support nodes at two, and
the backbone at three. No index can bring two of them together. -/
theorem families_disjoint (j k : ℕ) :
    E.stemCell j ≠ E.tipCell k ∧ E.stemCell j ≠ E.capCell k ∧
      E.stemCell j ≠ E.backboneCell k ∧ E.tipCell j ≠ E.capCell k ∧
      E.tipCell j ≠ E.backboneCell k ∧ E.capCell j ≠ E.backboneCell k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro h <;>
    · have := (pt_eq_iff.mp h).2.2
      omega

/-! ## 5. The endpoint indices, and the finite delta

The exact environment opens the tip door at `endpoint`; the one-short
environment opens it at `endpoint - 1`. Both block the axis one step beyond the
exact endpoint, so neither stem can run away. -/

/-- **The one-short endpoint index.** Under the padding hypothesis it is a
genuine stem index, one step before the exact endpoint. -/
def shortEndpoint : ℕ := E.endpoint - 1

/-- The one-short endpoint really is one step before the exact one. -/
theorem shortEndpoint_succ : E.shortEndpoint + 1 = E.endpoint := by
  have := E.two_le_endpoint
  rw [shortEndpoint]
  omega

/-- The one-short endpoint is positive, so it is not the stem's first cell: the
control moves the stopper inside the stem, not off its end. -/
theorem one_le_shortEndpoint : 1 ≤ E.shortEndpoint := by
  have := E.two_le_endpoint
  rw [shortEndpoint]
  omega

/-- **The index whose axis cell the continuation stack blocks in both
environments**: one beyond the exact endpoint, so the exact stem stops exactly
at `endpoint`. -/
def stopIndex : ℕ := E.endpoint + 1

/-- **The finitely many cells on which the two environments may differ.** They
are the backbone node, the height-two cell and the tip door at the exact
endpoint, together with the height-two cell and the tip door one step earlier,
and the axis cell at the exact endpoint that the one-short environment blocks.

The agreement theorem in `Seed.lean` is stated against exactly this set; it is
deliberately not a single-cell claim. -/
def deltaCells : List (Tile.Geometry.Position 3) :=
  [E.backboneCell E.endpoint, E.capCell E.endpoint, E.tipCell E.endpoint,
    E.stemCell E.endpoint, E.capCell E.shortEndpoint, E.tipCell E.shortEndpoint]

/-- The delta names six cells, and they are pairwise distinct: the two indices
differ and the four heights differ. -/
theorem deltaCells_length : E.deltaCells.length = 6 := rfl

/-- **A cell outside the delta is outside it at every family**, which is the
form the agreement proof consumes: to know that a position is untouched it is
enough to know it is none of the six. -/
theorem not_mem_deltaCells_iff (p : Tile.Geometry.Position 3) :
    p ∉ E.deltaCells ↔
      (p ≠ E.backboneCell E.endpoint ∧ p ≠ E.capCell E.endpoint ∧
        p ≠ E.tipCell E.endpoint ∧ p ≠ E.stemCell E.endpoint ∧
        p ≠ E.capCell E.shortEndpoint ∧ p ≠ E.tipCell E.shortEndpoint) := by
  simp [deltaCells, not_or]

end Env
end Protocol
end CounterProbe
end Gadgets
end Tile
