/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Visibility
import Tile.ATAM.Transport2D

/-!
# MRW20 spans (Definitions 10 and 11; rows 40, 41)

MRW20 PLAN v10 §2 rows **40** (Definition 10, mrw. 2516–2525, remark mrw. 2524–2526 and
fn. 18 mrw. 2539–2540, X22: on a seed-glue column a span may fail to exist) and **41**
(Definition 11, mrw. 2529–2548, fn. 19–20), module map §5.2 (`MRW20/Spans`).

All visibility is the repaired row-12 visibility `GlueVisible` (obstacle set `O(P,σ)`, open
rays) of `MRW20/Visibility`; no second visibility predicate.  Indices are the paper's: glue
`a` is `glue(P_a P_{a+1})`, defined for `a + 1 < |P|` (built into `GlueVisible`).

* `bondDir P a`, `glueType P a` — the direction of `P_a → P_{a+1}` and the glue that `P_a`
  shows on that side (the glue type of `glue(P_a P_{a+1})`).  For an east-pointing glue it is
  the east port of `P_a`, as in `IsShield.same_glue` (`glueType_of_east`).
* `glueColumn P a`, `glueRow P a` — the integer `x` (resp. `y`) with the glue on glue column
  `x + 0.5` (resp. glue row `y + 0.5`), for a horizontal (resp. vertical) glue.
* `IsSpan S P s n` (Def. 10): `glue s` south-visible, `glue n` north-visible, both on one
  glue column (equal microgrid `x` of the midpoints).  `SpanOnColumn S P s n x` fixes that
  column.  `IsHorizontalSpan S P s n`: `glue s` west-visible, `glue n` east-visible, on one
  glue row; `HorizontalSpanOnRow`.
* Def. 11: orientation `s ≤ n` (up / right) as `spanUp s n : Bool`; pointing east / west
  (vertical spans) and north / south (horizontal spans) as four separate predicates (a span
  whose two glues point differently has no direction, fn. 20); the type `spanType P s n`
  (glue type of glue `min s n`, the first in growth order); the class
  `spanClass P s n = (spanUp s n, spanType P s n)`; the height `spanHeight P s n = y_{P_n} −
  y_{P_s}` and width `spanWidth P s n = x_{P_n} − x_{P_s}` by coordinates, never by index
  difference.
* Facts: the glues of a span are horizontal (`IsSpan.horizontal_s`, `.horizontal_n`), the
  height of a span is nonnegative (`IsSpan.height_nonneg`), and an east glue's column is the
  `x` of `P_a` (`glueColumn_of_east`).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*}

/-! ## Glue direction, type, column and row -/

section Glue

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The direction of the bond `P_a → P_{a+1}` (meaningful for `a + 1 < |P|`, where the two
positions are adjacent). -/
def bondDir (P : TypedPath 2 law) (a : ℕ) : Direction 2 :=
  if pathPos P (a + 1) 0 = pathPos P a 0 + 1 then east
  else if pathPos P (a + 1) 0 = pathPos P a 0 - 1 then west
  else if pathPos P (a + 1) 1 = pathPos P a 1 + 1 then north
  else south

/-- **Row 41 (type of a glue, mrw. 2544–2546).**  The glue type of `glue(P_a P_{a+1})`: the
glue that `P_a` shows towards `P_{a+1}`. -/
def glueType (P : TypedPath 2 law) (a : ℕ) : GluePort Label :=
  (pathNode P a).2 (bondDir P a)

/-- The integer `x` of the glue column `x + 0.5` of a horizontal glue. -/
def glueColumn (P : TypedPath 2 law) (a : ℕ) : ℤ := min (pathPos P a 0) (pathPos P (a + 1) 0)

/-- The integer `y` of the glue row `y + 0.5` of a vertical glue. -/
def glueRow (P : TypedPath 2 law) (a : ℕ) : ℤ := min (pathPos P a 1) (pathPos P (a + 1) 1)

theorem bondDir_of_east {P : TypedPath 2 law} {a : ℕ} (h : GluePoints P a east) :
    bondDir P a = east := by
  rw [gluePoints_east_iff] at h
  simp [bondDir, h.2.1]

theorem glueType_of_east {P : TypedPath 2 law} {a : ℕ} (h : GluePoints P a east) :
    glueType P a = (pathNode P a).2 east := by
  rw [glueType, bondDir_of_east h]

theorem glueColumn_of_east {P : TypedPath 2 law} {a : ℕ} (h : GluePoints P a east) :
    glueColumn P a = pathPos P a 0 := by
  rw [gluePoints_east_iff] at h
  simp [glueColumn, h.2.1]

theorem glueColumn_of_west {P : TypedPath 2 law} {a : ℕ} (h : GluePoints P a west) :
    glueColumn P a = pathPos P (a + 1) 0 := by
  rw [gluePoints_west_iff] at h
  rw [glueColumn, h.2.1]; omega

end Glue

/-! ## Definition 10: spans -/

section Spans

variable [DecidableEq Label] (S : System 2 Label)

/-- **Row 40 — Definition 10** (mrw. 2516–2525, repaired visibility).  `(s, n)` is a span of
`P`: `glue(P_s P_{s+1})` is visible from the south, `glue(P_n P_{n+1})` is visible from the
north, and both glues lie on one glue column. -/
def IsSpan (P : TypedPath 2 S.glue.interactionLaw) (s n : ℕ) : Prop :=
  GlueVisible S P s south ∧ GlueVisible S P n north ∧ (glueMid P s).1 = (glueMid P n).1

/-- **Row 40** ("the span of `P` on glue column `x`", mrw. 2524–2527). -/
def SpanOnColumn (P : TypedPath 2 S.glue.interactionLaw) (s n : ℕ) (x : ℤ) : Prop :=
  IsSpan S P s n ∧ glueColumn P s = x

/-- **Row 40 — Definition 10, horizontal span** (mrw. 2516–2525).  `glue(P_s P_{s+1})` is
visible from the west, `glue(P_n P_{n+1})` from the east, both on one glue row. -/
def IsHorizontalSpan (P : TypedPath 2 S.glue.interactionLaw) (s n : ℕ) : Prop :=
  GlueVisible S P s west ∧ GlueVisible S P n east ∧ (glueMid P s).2 = (glueMid P n).2

/-- **Row 40** (the horizontal span of `P` on glue row `y`). -/
def HorizontalSpanOnRow (P : TypedPath 2 S.glue.interactionLaw) (s n : ℕ) (y : ℤ) : Prop :=
  IsHorizontalSpan S P s n ∧ glueRow P s = y

end Spans

/-! ## Definition 11: orientation, pointing direction, type, height -/

section Properties

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 41 — orientation** (mrw. 2529–2531, fn. 19).  `true`: up (resp. right), `s ≤ n`
(including `s = n`); `false`: down (resp. left). -/
def spanUp (s n : ℕ) : Bool := decide (s ≤ n)

/-- **Row 41 — pointing east** (mrw. 2533–2535): both glues point east. -/
def SpanPointsEast (P : TypedPath 2 law) (s n : ℕ) : Prop :=
  GluePoints P s east ∧ GluePoints P n east

/-- **Row 41 — pointing west** (mrw. 2535–2537): both glues point west. -/
def SpanPointsWest (P : TypedPath 2 law) (s n : ℕ) : Prop :=
  GluePoints P s west ∧ GluePoints P n west

/-- **Row 41 — a horizontal span points north** (mrw. 2533–2535): both glues point north. -/
def SpanPointsNorth (P : TypedPath 2 law) (s n : ℕ) : Prop :=
  GluePoints P s north ∧ GluePoints P n north

/-- **Row 41 — a horizontal span points south** (mrw. 2535–2537): both glues point south. -/
def SpanPointsSouth (P : TypedPath 2 law) (s n : ℕ) : Prop :=
  GluePoints P s south ∧ GluePoints P n south

/-- **Row 41 — type** (mrw. 2543–2546): the type of the first glue in growth order,
`glue(P_s P_{s+1})` if `s ≤ n`, else `glue(P_n P_{n+1})`. -/
def spanType (P : TypedPath 2 law) (s n : ℕ) : GluePort Label := glueType P (min s n)

/-- **Rows 41/45b — class**: orientation and type. -/
def spanClass (P : TypedPath 2 law) (s n : ℕ) : Bool × GluePort Label :=
  (spanUp s n, spanType P s n)

/-- **Row 41 — height** (mrw. 2547): `y_{P_n} − y_{P_s}`, by coordinates. -/
def spanHeight (P : TypedPath 2 law) (s n : ℕ) : ℤ := pathPos P n 1 - pathPos P s 1

/-- **Row 41 — width of a horizontal span** (mrw. 2547–2548): `x_{P_n} − x_{P_s}`. -/
def spanWidth (P : TypedPath 2 law) (s n : ℕ) : ℤ := pathPos P n 0 - pathPos P s 0

theorem spanUp_eq_true_iff (s n : ℕ) : spanUp s n = true ↔ s ≤ n := by
  simp [spanUp]

theorem spanType_of_up {P : TypedPath 2 law} {s n : ℕ} (h : s ≤ n) :
    spanType P s n = glueType P s := by
  rw [spanType, Nat.min_eq_left h]

theorem spanType_of_down {P : TypedPath 2 law} {s n : ℕ} (h : n < s) :
    spanType P s n = glueType P n := by
  rw [spanType, Nat.min_eq_right h.le]

end Properties

/-! ## Basic facts -/

section Facts

variable [DecidableEq Label] {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}

/-- A glue visible from the south or the north is horizontal (`y_{P_{a+1}} = y_{P_a}`). -/
theorem GlueVisible.horizontal {a : ℕ} {d : AxisSign} (h : GlueVisible S P a ⟨1, d⟩) :
    pathPos P (a + 1) 1 = pathPos P a 1 :=
  horizontal_of_visible (pathPos_adjacent P h.1)
    (pathObstacles_subset S P (bond_mem P h.1)) h.2

theorem IsSpan.horizontal_s {s n : ℕ} (h : IsSpan S P s n) :
    pathPos P (s + 1) 1 = pathPos P s 1 := GlueVisible.horizontal h.1

theorem IsSpan.horizontal_n {s n : ℕ} (h : IsSpan S P s n) :
    pathPos P (n + 1) 1 = pathPos P n 1 := GlueVisible.horizontal h.2.1

/-- The microgrid `y` of the midpoint of a horizontal glue is `4 y_{P_a}`. -/
theorem glueMid_snd_of_horizontal {a : ℕ} (h : pathPos P (a + 1) 1 = pathPos P a 1) :
    (glueMid P a).2 = 4 * pathPos P a 1 := by
  simp only [glueMid, scale4Midpoint, h]; ring

/-- **Row 41.**  The height of a span is nonnegative: the north-visible glue is not below the
south-visible one (else the south ray of `glue s` meets `glue n`). -/
theorem IsSpan.height_nonneg {s n : ℕ} (h : IsSpan S P s n) : 0 ≤ spanHeight P s n := by
  unfold spanHeight
  by_contra hneg
  have hs := h.horizontal_s
  have hn := h.horizontal_n
  refine h.1.2 _ (pathObstacles_subset S P (bond_mem P h.2.1.1)) (glueMid P n) ?_
    (hits_mid (pathPos_adjacent P h.2.1.1))
  refine ⟨4 * (pathPos P s 1 - pathPos P n 1), by omega, ?_, ?_⟩
  · rw [stepVector_south]; simp only [mul_zero, add_zero]
    exact h.2.2.symm
  · rw [stepVector_south]
    have e1 := glueMid_snd_of_horizontal hs
    have e2 := glueMid_snd_of_horizontal hn
    simp only [glueMid] at e1 e2 ⊢
    rw [e1, e2]; ring

end Facts

/-! ## Non-vacuity: the east line `(1,0), (2,0), (3,0)` beside the seed `(0,0)` -/

namespace SpanExample

open ATAM.Transport2D.Example (planeSystem east3 seedRaw seedRaw_support)

/-- Every segment of `O(P,σ)` for the east line lies on row `0`. -/
theorem obstacles_row_zero :
    ∀ s ∈ obstacles planeSystem east3, s.1 1 = 0 ∧ s.2 1 = 0 := by
  have hseed : planeSystem.seed.support = {ATAM.Transport2D.Example.pt2 0 0} := seedRaw_support
  rintro s ((hs | hs) | hs)
  · simp only [pathObstacles, Set.mem_setOf_eq, positionPath, LatticePath.bonds, east3,
      List.map_cons, List.map_nil, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [ATAM.Transport2D.Example.pt2]
  · obtain ⟨-, h1, h2⟩ := hs
    rw [hseed, Set.mem_singleton_iff] at h1 h2
    rw [h1, h2]; simp [ATAM.Transport2D.Example.pt2]
  · obtain ⟨h1, -, h2⟩ := hs
    rw [hseed, Set.mem_singleton_iff] at h2
    rw [h1, h2]; simp [east3, TypedPath.head, ATAM.Transport2D.Example.pt2]

/-- A vertical open ray from a point of row `0` misses every segment of row `0`. -/
theorem visible_of_row_zero {e : Direction 2} (he : e = north ∨ e = south) {p q : Position 2}
    (hp : p 1 = 0) (hq : q 1 = 0) : VisibleFrom (obstacles planeSystem east3) e p q := by
  intro s hs x hx hhit
  obtain ⟨h1, h2⟩ := obstacles_row_zero s hs
  obtain ⟨k, hk, -, hx2⟩ := hx
  have hy : x.2 = 0 := by
    have := hhit.2
    simp only [scale4Position, h1, h2, mul_zero] at this
    omega
  rcases he with rfl | rfl
  · rw [stepVector_north] at hx2; simp [scale4Midpoint, hp, hq] at hx2; omega
  · rw [stepVector_south] at hx2; simp [scale4Midpoint, hp, hq] at hx2; omega

theorem east3_pos0 : pathPos east3 0 = ATAM.Transport2D.Example.pt2 1 0 := by
  rw [pathPos_eq_getElem _ (by simp [east3])]; rfl

theorem east3_pos1 : pathPos east3 1 = ATAM.Transport2D.Example.pt2 2 0 := by
  rw [pathPos_eq_getElem _ (by simp [east3])]; rfl

/-- Rows 40, 41: `(0, 0)` is a span of the east line on glue column `1`; it points east,
is up, has height `0`. -/
example : SpanOnColumn planeSystem east3 0 0 1 ∧ SpanPointsEast east3 0 0 ∧
    spanUp 0 0 = true ∧ spanHeight east3 0 0 = 0 := by
  have hv : ∀ e, e = north ∨ e = south → GlueVisible planeSystem east3 0 e := fun e he =>
    ⟨by simp [east3], visible_of_row_zero he (by rw [east3_pos0]; rfl)
      (by rw [east3_pos1]; rfl)⟩
  have heast : GluePoints east3 0 east := by
    rw [gluePoints_east_iff, east3_pos0, east3_pos1]
    exact ⟨by simp [east3], by simp [ATAM.Transport2D.Example.pt2], by
        simp [ATAM.Transport2D.Example.pt2]⟩
  refine ⟨⟨⟨hv south (Or.inr rfl), hv north (Or.inl rfl), rfl⟩, ?_⟩, ⟨heast, heast⟩, rfl,
    by simp [spanHeight]⟩
  rw [glueColumn_of_east heast, east3_pos0]; rfl

end SpanExample

end MRW20
end Tile
