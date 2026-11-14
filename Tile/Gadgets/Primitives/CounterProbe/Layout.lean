/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Binary
public import Tile.Geometry.Direction
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# The probe layout: input data, local frame, and the base-to-center span

This module holds the *input data* of one parametric counter probe and the
arithmetic of its inward axis. It is deliberately thin: it defines no tile, no
glue, and no route, and it proves no dynamic fact.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3
(paper p. 29) says the probe "grows to the location immediately adjacent to the
center location of the supertile" and fixes no coordinates, no frame and no
span. The frame below is reconstructed and certified. Nothing here is offered
as an erratum against the paper.

## Data only

`Layout` carries exactly the genuine inputs named by the source analysis §B — the counter
width, the initial value, the frame anchor, the base-to-center span — together
with the fitting and room conditions those inputs must satisfy. It carries no
field asserting that the probe decrements correctly, ends at the center, is
safe, is ready, or has complete candidates. Every such statement is a theorem
elsewhere, about generated objects, never a field of this structure.

## The span is independent of the probe

`span` is the distance from the frame anchor to the supertile center along the
inward axis. It is supplied by the surrounding frame, not computed from the
probe body, and that independence is the point: the tip is then *derived* from
the body length and the spatial padding, and the relation

```text
Geometry.Position.translate inward.step tip = center
```

is a **theorem** (`translate_inward_tip`) obtained from span arithmetic. The
tip is not defined as `center - inward.step`, and the center is not defined as
`tip + inward.step`; either would make the endpoint-exactness claim circular,
and the spatial-padding control of `Controls.lean` would then be unable to
fail.

## Two paddings, deliberately different names and types

* **Binary padding** is the leading zeroes of a fixed-width numeral. It lives
  in `Binary.lean`, it is a property of a `List Bool`, and it has no lattice
  content.
* **Spatial padding** is `spatialPadding : ℕ`, a count of inward lattice steps
  separating the end of the counter body from the pre-center tip.

They are never identified, and no theorem converts one into the other.

## One canonical local orientation

The frame fixed here is a single local orientation: inward is `-y`, the row
axis is `+x`, and the micro-layer axis is `+z`. the source analysis is deliberately not a
rotation library, and **no claim is made that this layout directly instantiates
all four supersides of a supertile.**

What is provided is the local frame data a later four-case transport would
need: the three axes are exposed as named `Direction 3` values and proved
pairwise distinct (`frame_axes_pairwise_ne`), and the anchor, tip and center
are exposed as named positions. A genuine four-side version must rotate
positions, `Direction`s, *tile face functions*, assemblies and the inventory
orbit together — rotating coordinates alone is semantically false, because a
`TileType` is a function `Direction → Port`. That transport is a separate gate
and is not attempted here.

## One construction constant, flagged

`planesPerRow` and `scaffoldDepth` are the only construction-specific numbers
in this file. They record how many inward lattice planes the generated body is
intended to occupy per logical counter row, and for its launch scaffold. They
are **definitions, not theorems**: the geometry layer owes a proof that the
generated body really occupies `bodyDepth` inward planes, and until that proof
exists nothing here asserts it. Every other theorem in this module is
independent of their values.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Layout

/-! ## 1. The canonical local frame -/

/-- A lattice point of `ℤ³`, written in Cartesian order. -/
def pt (a b c : ℤ) : Geometry.Position 3 := ![a, b, c]

/-- The `x` coordinate of a written lattice point. -/
@[simp] theorem pt_zero (a b c : ℤ) : pt a b c 0 = a := rfl
/-- The `y` coordinate of a written lattice point; `y` is the inward axis. -/
@[simp] theorem pt_one (a b c : ℤ) : pt a b c 1 = b := rfl
/-- The `z` coordinate of a written lattice point; `z` carries the
micro-layers. -/
@[simp] theorem pt_two (a b c : ℤ) : pt a b c 2 = c := rfl

/-- **The inward direction**: the probe grows toward the supertile center along
`-y`. This is the canonical local orientation of the whole development. -/
def inward : Geometry.Direction 3 := ⟨1, .negative⟩

/-- **The row axis**: successive logical bits of one counter row are laid out
along `+x`. -/
def rowAxis : Geometry.Direction 3 := ⟨0, .positive⟩

/-- **The micro-layer axis**: the `z` coordinate carries the micro-layers that
separate a written bit from the reader that observes it. -/
def microAxis : Geometry.Direction 3 := ⟨2, .positive⟩

/-- The inward unit displacement, in coordinates. -/
theorem inward_step : inward.step = pt 0 (-1) 0 := by
  funext i
  fin_cases i <;>
    simp [inward, pt, Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-- The row-axis unit displacement, in coordinates. -/
theorem rowAxis_step : rowAxis.step = pt 1 0 0 := by
  funext i
  fin_cases i <;>
    simp [rowAxis, pt, Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-- The micro-axis unit displacement, in coordinates. -/
theorem microAxis_step : microAxis.step = pt 0 0 1 := by
  funext i
  fin_cases i <;>
    simp [microAxis, pt, Geometry.Direction.step, Geometry.AxisSign.coefficient]

/-- **The three frame axes are pairwise distinct axes of `ℤ³`.** This is the
orthogonality condition of the frame, stated on the underlying `Fin 3` axis
indices so that it survives any later change of sign convention. -/
theorem frame_axes_pairwise_ne :
    inward.axis ≠ rowAxis.axis ∧ inward.axis ≠ microAxis.axis ∧
      rowAxis.axis ≠ microAxis.axis := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## 2. Inward displacement arithmetic

Everything in this section is unconditional lattice arithmetic; no layout, no
body length and no padding appears. -/

/-- The point `n` inward steps from `anchor`. -/
def inwardPoint (anchor : Geometry.Position 3) (n : ℕ) : Geometry.Position 3 :=
  Geometry.Position.translate (pt 0 (-(n : ℤ)) 0) anchor

/-- Zero inward steps leave the anchor unmoved. -/
@[simp] theorem inwardPoint_zero (anchor : Geometry.Position 3) :
    inwardPoint anchor 0 = anchor := by
  have hzero : pt 0 (-((0 : ℕ) : ℤ)) 0 = (0 : Geometry.Position 3) := by
    funext i
    fin_cases i <;> simp [pt]
  rw [inwardPoint, hzero]
  funext i
  simp [Geometry.Position.translate]

/-- Taking one more inward step is one application of `inward.step`. This is
the only place the abstract count `n` is connected to the concrete direction,
and every endpoint theorem below routes through it. -/
theorem inwardPoint_succ (anchor : Geometry.Position 3) (n : ℕ) :
    inwardPoint anchor (n + 1) =
      Geometry.Position.translate inward.step (inwardPoint anchor n) := by
  rw [inwardPoint, inwardPoint, Geometry.Position.translate_translate,
    inward_step]
  congr 1
  funext i
  fin_cases i <;> simp [pt]

/-- The oriented form used by the endpoint theorems: one inward step from the
point at depth `n` reaches the point at depth `n + 1`. -/
theorem translate_inward_inwardPoint (anchor : Geometry.Position 3) (n : ℕ) :
    Geometry.Position.translate inward.step (inwardPoint anchor n) =
      inwardPoint anchor (n + 1) :=
  (inwardPoint_succ anchor n).symm

/-- How far a point lies inward of the anchor, as a signed integer. Positive
values are inward, i.e. toward the center. -/
def inwardDepth (anchor p : Geometry.Position 3) : ℤ := anchor 1 - p 1

/-- The depth of the point reached by `n` inward steps is exactly `n`; depth
and step count agree, which is what makes depth a usable separation invariant. -/
@[simp] theorem inwardDepth_inwardPoint (anchor : Geometry.Position 3)
    (n : ℕ) : inwardDepth anchor (inwardPoint anchor n) = (n : ℤ) := by
  simp only [inwardDepth, inwardPoint, Geometry.Position.translate_apply,
    pt_one]
  omega

/-- **Depth separates points.** Two points at different inward depths are
different points. This is the reusable criterion by which the geometry layer
proves that the center is absent from the body, the marker rail and the
pre-center stem: it suffices to bound their depths below the span. -/
theorem ne_of_inwardDepth_ne {anchor p q : Geometry.Position 3}
    (h : inwardDepth anchor p ≠ inwardDepth anchor q) : p ≠ q := by
  intro heq
  exact h (by rw [heq])

/-- Points at distinct inward counts are distinct. -/
theorem inwardPoint_injective (anchor : Geometry.Position 3) {m n : ℕ}
    (h : inwardPoint anchor m = inwardPoint anchor n) : m = n := by
  have hd := congrArg (inwardDepth anchor) h
  simp only [inwardDepth_inwardPoint] at hd
  exact_mod_cast hd

/-! ## 3. The construction constants, flagged as unproved intent -/

/-- The number of inward lattice planes one logical counter row is intended to
occupy: one plane for the decrement sweep and one for the non-arithmetic return
rail that restores the sweep direction.

This is a **definition recording design intent, not a theorem.** The geometry
layer owes a proof that the generated body occupies exactly this many planes
per row; no statement in this module asserts it. -/
def planesPerRow : ℕ := 2

/-- The number of inward lattice planes reserved for the fixed launch scaffold
that carries the encoded initial word. Design intent, not a theorem, exactly as
`planesPerRow`. -/
def scaffoldDepth : ℕ := 1

/-- The intended inward depth of the whole counter body for initial value `h`:
the launch scaffold followed by `h + 1` logical rows, since rows `0, …, h` are
all written before the zero row diverts into the stem.

Design intent, not a theorem. -/
def bodyDepth (h : ℕ) : ℕ := scaffoldDepth + planesPerRow * (h + 1)

/-! ## 4. The layout structure: input data and conditions only -/

/-- **The input data of one parametric counter probe.**

Fields are genuine inputs and the conditions those inputs must satisfy:

* `width` — the fixed number of logical bits per row, with `1 ≤ width`;
* `initial` — the value `h` the counter starts from, fitting in `width` bits;
* `anchor` — the frame origin from which the probe grows inward;
* `span` — the base-to-center distance along `inward`, supplied by the
  surrounding frame and *independent* of the probe body;
* `room` — the room condition: the body plus at least one further inward step
  must fit inside the span, so that a pre-center tip exists.

There is deliberately no field asserting decrement correctness, arrival at the
center, safety, readiness, or candidate completeness. -/
structure Data where
  /-- Number of logical bits in every row of the counter. -/
  width : ℕ
  /-- Rows are nonempty: a zero-bit counter has no least significant bit. -/
  one_le_width : 1 ≤ width
  /-- The value the counter counts down from. -/
  initial : ℕ
  /-- The initial value fits in `width` bits; this is the admissibility
  condition under which the arithmetic layer's row theorems apply. -/
  initial_lt : initial < 2 ^ width
  /-- The frame origin the probe grows inward from. -/
  anchor : Geometry.Position 3
  /-- The base-to-center distance along the inward axis, supplied by the
  surrounding frame. -/
  span : ℕ
  /-- Room condition: the counter body, plus at least one further inward step,
  fits within the span. -/
  room : bodyDepth initial + 1 ≤ span

namespace Data

variable (L : Data)

/-- **The supertile center**, `span` inward steps from the anchor. It comes
from the frame data alone; the probe never defines it. -/
def center : Geometry.Position 3 := inwardPoint L.anchor L.span

/-- **The spatial padding**: the number of inward lattice steps by which the
one-tile-wide stem extends the counter body before reaching the pre-center
tip. A count of lattice steps — not the leading zeroes of a numeral. -/
def spatialPadding : ℕ := L.span - 1 - bodyDepth L.initial

/-- **The pre-center tip**, generated from the body length and the spatial
padding. Note the direction of definition: the tip is built up from the body,
never subtracted back from the center. -/
def tip : Geometry.Position 3 :=
  inwardPoint L.anchor (bodyDepth L.initial + L.spatialPadding)

/-- The span is at least one inward step, so a pre-center tip exists. -/
theorem one_le_span : 1 ≤ L.span := by
  have := L.room
  omega

/-- **Body plus spatial padding is exactly one step short of the span.** This
is the arithmetic content of the room condition, and it is what makes the
endpoint theorem below exact rather than approximate. -/
theorem bodyDepth_add_spatialPadding :
    bodyDepth L.initial + L.spatialPadding = L.span - 1 := by
  have := L.room
  simp only [spatialPadding]
  omega

/-- The tip sits at inward depth `span - 1`. -/
theorem tip_eq_inwardPoint : L.tip = inwardPoint L.anchor (L.span - 1) := by
  rw [tip, bodyDepth_add_spatialPadding]

/-- **The required oriented endpoint equality.** One inward step from the
pre-center tip is exactly the independently specified center.

The proof is span arithmetic: the tip lies at depth `span - 1` by the room
condition, and one inward step increases depth by one. Neither endpoint was
defined in terms of the other. -/
theorem translate_inward_tip :
    Geometry.Position.translate inward.step L.tip = L.center := by
  rw [tip_eq_inwardPoint, translate_inward_inwardPoint, center]
  congr 1
  have := L.one_le_span
  omega

/-- The tip lies at inward depth `span - 1`, as an integer. -/
@[simp] theorem inwardDepth_tip :
    inwardDepth L.anchor L.tip = (L.span : ℤ) - 1 := by
  rw [tip_eq_inwardPoint, inwardDepth_inwardPoint]
  have := L.one_le_span
  omega

/-- The center lies at inward depth `span`. -/
@[simp] theorem inwardDepth_center :
    inwardDepth L.anchor L.center = (L.span : ℤ) := by
  rw [center, inwardDepth_inwardPoint]

/-- **The tip is not the center.** The two endpoints are genuinely distinct
cells, so "immediately adjacent to the center" is not silently the center
itself. -/
theorem tip_ne_center : L.tip ≠ L.center := by
  refine ne_of_inwardDepth_ne (anchor := L.anchor) ?_
  rw [inwardDepth_tip, inwardDepth_center]
  omega

/-- **The center-exclusion criterion.** Any cell strictly shallower than the
span is not the center.

This is the lemma the geometry layer applies to the body, the marker rail and
the pre-center stem: bounding their inward depth by `span - 1` discharges
center-absence for all of them at once, with no case analysis over cells. -/
theorem ne_center_of_inwardDepth_lt {p : Geometry.Position 3}
    (h : inwardDepth L.anchor p < (L.span : ℤ)) : p ≠ L.center := by
  refine ne_of_inwardDepth_ne (anchor := L.anchor) ?_
  rw [inwardDepth_center]
  omega

/-- Every cell at a nonnegative depth of at most `span - 1` avoids the center;
the `ℕ`-indexed form of the criterion, convenient for generated cells whose
depth is given as a count of inward steps. -/
theorem inwardPoint_ne_center {n : ℕ} (h : n < L.span) :
    inwardPoint L.anchor n ≠ L.center := by
  refine L.ne_center_of_inwardDepth_lt ?_
  rw [inwardDepth_inwardPoint]
  exact_mod_cast h

/-! ### The arithmetic side of the layout

These are the arithmetic-layer facts that hold for *this* layout's inputs, so
that later modules cite one named hypothesis instead of re-deriving the fitting
condition. -/

/-- Row `r ≤ h` of this layout represents `h - r`. -/
theorem value_rowWord {r : ℕ} (hr : r ≤ L.initial) :
    Binary.value (Binary.rowWord L.width L.initial r) = L.initial - r :=
  Binary.value_rowWord L.initial_lt hr

/-- The last row of this layout is the zero row. -/
theorem value_rowWord_last :
    Binary.value (Binary.rowWord L.width L.initial L.initial) = 0 :=
  Binary.value_rowWord_last L.initial_lt

/-- The last row of this layout has no decrement successor. -/
theorem subtractOne_rowWord_last :
    Binary.subtractOne (Binary.rowWord L.width L.initial L.initial) = none :=
  Binary.subtractOne_rowWord_last L.initial_lt

/-- Every earlier row of this layout decrements exactly to the next row. -/
theorem subtractOne_rowWord {r : ℕ} (hr : r < L.initial) :
    Binary.subtractOne (Binary.rowWord L.width L.initial r) =
      some (Binary.rowWord L.width L.initial (r + 1)) :=
  Binary.subtractOne_rowWord L.initial_lt hr

/-- Every row of this layout has exactly `width` logical digits. A statement
about digit counts only; the physical width is a geometry statement. -/
theorem length_rowWord (r : ℕ) :
    (Binary.rowWord L.width L.initial r).length = L.width :=
  Binary.length_rowWord _ _ _

end Data
end Layout
end CounterProbe
end Gadgets
end Tile
