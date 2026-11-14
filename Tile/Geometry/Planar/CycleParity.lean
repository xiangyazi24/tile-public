/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.Lattice
import Tile.Geometry.WalkConstancy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Finite closed-walk parity on the planar microgrid (GEO1, GEO2)

Plan node **GEO1** (PLAN v9 line 1615; §7.10 row `Geometry/Planar/CycleParity`,
declaration `closedWalk_parity`).  Paper proof: P r06 D4.3, accepting F r02 D9; the
closed-walk-with-multiplicity form of D r07 C1.4 and P r07 C2.5; the K3 probe text of
F r08 E.3 / D r08 E with the P r09 E3 additions (an immediate retrace contributes zero
modulo two; a simple square has the expected interior and exterior parity).

Let `c` be a finite closed nearest-neighbour walk on the microgrid `ℤ × ℤ`.  For the dual
cell `(a, b)`, whose centre is `(a + 1/2, b + 1/2)`, its *parity* `π(a, b) ∈ ZMod 2` is the
number, modulo two and **counted with traversal multiplicity**, of steps of `c` along a
horizontal edge `(a, y)`–`(a + 1, y)` with `y ≤ b`, i.e. of crossings of the downward ray
from the cell centre.  The proved facts are purely finite:

1. every vertex cut (any Boolean side predicate) is crossed an even number of times;
2. two neighbouring dual cells differ in parity by the traversal multiplicity, modulo two,
   of their common primal edge;
3. the four dual cells at a vertex not visited by `c` have equal parity, so the induced
   vertex parity is constant along every lattice walk avoiding `c`;
4. every dual cell whose centre lies outside an axis-parallel box containing `c` has
   parity zero (the above-box case uses the full vertical-line even cut).

"Edge on the walk" in (2) means odd traversal multiplicity: a two-step backtrack traverses
an edge but changes no parity (`backtrack_membership_counterexample`).  For a simple cycle
the multiplicity is at most one, so (2) becomes ordinary edge membership
(`simpleCycle_parity_north_ne_iff`, `simpleCycle_parity_east_ne_iff`).  Nothing here is a
Jordan or two-component theorem, and no contact or orientation conclusion is drawn.

## Exported declarations

GEO1 (plan node GEO1, §7.10 `closedWalk_parity`):
* `Tile.Geometry.Planar.closedWalk_parity` — the bundled GEO1 statement (1)–(4).
* `Tile.Geometry.Planar.ClosedWalk.cutCount_even` — GEO1 even cuts.
* `Tile.Geometry.Planar.ClosedWalk.parity_north`,
  `Tile.Geometry.Planar.ClosedWalk.parity_east` — GEO1 local difference by multiplicity.
* `Tile.Geometry.Planar.ClosedWalk.parity_around_of_not_visits`,
  `Tile.Geometry.Planar.ClosedWalk.vertexParity_eq_of_unitStep`,
  `Tile.Geometry.Planar.ClosedWalk.vertexParity_eq_of_avoiding` — GEO1 off-walk constancy.
* `Tile.Geometry.Planar.ClosedWalk.parity_eq_zero_of_cellOutside`,
  `Tile.Geometry.Planar.ClosedWalk.exists_box` — GEO1 exterior zero.
* `Tile.Geometry.Planar.ClosedWalk.multiplicity_le_one`,
  `Tile.Geometry.Planar.ClosedWalk.cast_multiplicity_eq_one_iff`,
  `Tile.Geometry.Planar.ClosedWalk.simpleCycle_parity_north_ne_iff`,
  `Tile.Geometry.Planar.ClosedWalk.simpleCycle_parity_east_ne_iff` — GEO1 simple-cycle
  membership corollary.
* `Tile.Geometry.Planar.ClosedWalk.backtrack_membership_counterexample`,
  `Tile.Geometry.Planar.ClosedWalk.parity_append`,
  `Tile.Geometry.Planar.ClosedWalk.parity_append_backtrack` — GEO1 / K3 multiplicity probe
  (immediate retrace contributes zero modulo two).
* `Tile.Geometry.Planar.ClosedWalk.unitSquare_interior_exterior` — GEO1 / K3 simple-square
  specialization.

GEO2 (plan node GEO2, §7.10 `simpleCycle_sideParity`; paper P r02 E5, F r03 §C.4,
P r06 D4.3 item 5, D r07 C1.4 scope: simple-cycle local side parity only):
* `Tile.Geometry.Planar.simpleCycle_sideParity` — the bundled GEO2 statement: the right and
  left cells of every step differ in parity; left-side and right-side parity are constant
  around the cycle.
* `Tile.Geometry.Planar.ClosedWalk.leftCell_parity_eq_of_turn` — straight/left/right
  vertex consistency, the local GEO2 lemma.
* `Tile.Geometry.Planar.ClosedWalk.IsSimple.no_backtrack`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.incident`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.leftCell_parity_succ`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.rightCell_parity`,
  `Tile.Geometry.Planar.ClosedWalk.IsSimple.leftCell_parity_const` — GEO2 steps.
* `Tile.Geometry.Planar.ClosedWalk.unitSquare_leftCell_parity` — GEO2 non-vacuity witness
  (left side of the counterclockwise unit square is its interior, parity one).
* `Tile.Geometry.Planar.leftCell`, `Tile.Geometry.Planar.rightCell` and their evaluations
  `leftCell_east`, `leftCell_west`, `leftCell_north`, `leftCell_south`, `leftCell_from_west`,
  `leftCell_from_east`, `leftCell_from_south`, `leftCell_from_north`, `rightCell_east`,
  `rightCell_west`, `rightCell_north`, `rightCell_south` (GEO2 definitions).

Supporting definitions and lemmas (GEO1): `Tile.Geometry.Planar.ind`, `ind_add_self`,
`ind_congr`, `Tile.Geometry.Planar.gridGraph`, `Tile.Geometry.Planar.UnitEdge` (`base`,
`tip`, `Traverses`, `traverses_comm`, `exists_traverses`), `Tile.Geometry.Planar.Cell`
(`north`, `east`, `northEdge`, `eastEdge`), `Tile.Geometry.Planar.RayCross`,
`Tile.Geometry.Planar.rayCross_iff`, `ind_rayCross_comm`, `ind_rayCross_north`,
`Tile.Geometry.Planar.StripIn`, `ind_rayCross_east`, `ind_rayCross_above`,
`Tile.Geometry.Planar.Box` (`Contains`, `CellOutside`), `Tile.Geometry.Planar.ClosedWalk`
(`Visits`, `stepSum`, `multiplicity`, `OnWalk`, `crossingCount`, `parity`, `vertexParity`,
`cutCount`, `InBox`, `IsSimple`, `cast_card_eq_stepSum`, `parity_eq_stepSum`,
`cast_multiplicity_eq_stepSum`, `stepSum_congr`, `stepSum_add`, `stepSum_ind_add_ind`,
`multiplicity_eq_zero_of_not_visits`, `parity_east_of_not_visits`,
`parity_north_of_not_visits`, `onWalk_iff_pos`, `backtrack`, `backtrack_vertex_zero`,
`backtrack_parity`, `appendVertex`, `appendVertex_left`, `appendVertex_right`, `append`,
`stepSum_append`, `unitSquare`, `unitSquare_isSimple`).

Reuse (plan D13): the avoiding-walk constancy is obtained from
`Tile.Geometry.value_eq_end_of_walk` (`Geometry/WalkConstancy`) after the local invariance
`vertexParity_eq_of_unitStep` has been proved.
-/

namespace Tile
namespace Geometry
namespace Planar

open Finset

/-- The indicator of a decidable proposition in `ZMod 2`. -/
def ind (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

theorem ind_add_self (P : Prop) [Decidable P] : ind P + ind P = 0 := by
  unfold ind; split_ifs <;> decide

theorem ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; split_ifs <;> simp_all

private theorem zmod2_eq_of_decide_eq {a b : ZMod 2} (h : decide (a = 1) = decide (b = 1)) :
    a = b := by
  revert a b; decide

private theorem zmod2_add_ne_self_iff (a m : ZMod 2) : a + m ≠ a ↔ m = 1 := by
  revert a m; decide

/-- The microgrid as a simple graph; its walks are the lattice walks of GEO1. -/
def gridGraph : SimpleGraph Point where
  Adj := UnitStep
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p => UnitStep.irrefl p⟩

/-- A primal unit edge of the microgrid: `horizontal b` joins `b` and `b + (1, 0)`,
`vertical b` joins `b` and `b + (0, 1)`. -/
inductive UnitEdge
  | horizontal (base : Point)
  | vertical (base : Point)
  deriving DecidableEq

namespace UnitEdge

/-- The lower-left endpoint. -/
def base : UnitEdge → Point
  | horizontal b => b
  | vertical b => b

/-- The other endpoint. -/
def tip : UnitEdge → Point
  | horizontal b => (b.1 + 1, b.2)
  | vertical b => (b.1, b.2 + 1)

/-- A step `p → q` runs along the edge, in either direction. -/
def Traverses (e : UnitEdge) (p q : Point) : Prop :=
  (p = e.base ∧ q = e.tip) ∨ (p = e.tip ∧ q = e.base)

instance (e : UnitEdge) (p q : Point) : Decidable (e.Traverses p q) := by
  unfold Traverses; infer_instance

theorem traverses_comm (e : UnitEdge) (p q : Point) : e.Traverses p q ↔ e.Traverses q p := by
  unfold Traverses; tauto

/-- Every unit step runs along some unit edge. -/
theorem exists_traverses {p q : Point} (h : UnitStep p q) : ∃ e : UnitEdge, e.Traverses p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨horizontal (x, y), Or.inl ⟨rfl, by simp [tip, h1, h2]⟩⟩
  · exact ⟨horizontal (x', y'), Or.inr ⟨by simp [tip, h1, h2], rfl⟩⟩
  · exact ⟨vertical (x, y), Or.inl ⟨rfl, by simp [tip, h1, h2]⟩⟩
  · exact ⟨vertical (x', y'), Or.inr ⟨by simp [tip, h1, h2], rfl⟩⟩

end UnitEdge

/-- A dual cell `(a, b)`: the unit square with centre `(a + 1/2, b + 1/2)`. -/
abbrev Cell := ℤ × ℤ

/-- The dual cell above. -/
def Cell.north (c : Cell) : Cell := (c.1, c.2 + 1)

/-- The dual cell to the right. -/
def Cell.east (c : Cell) : Cell := (c.1 + 1, c.2)

/-- The primal edge separating `c` from `c.north`. -/
def Cell.northEdge (c : Cell) : UnitEdge := .horizontal (c.1, c.2 + 1)

/-- The primal edge separating `c` from `c.east`. -/
def Cell.eastEdge (c : Cell) : UnitEdge := .vertical (c.1 + 1, c.2)

/-- The step `p → q` crosses the downward ray from the centre of the dual cell `c`. -/
def RayCross (c : Cell) (p q : Point) : Prop :=
  p.2 = q.2 ∧ p.2 ≤ c.2 ∧ ((p.1 = c.1 ∧ q.1 = c.1 + 1) ∨ (p.1 = c.1 + 1 ∧ q.1 = c.1))

instance (c : Cell) (p q : Point) : Decidable (RayCross c p q) := by
  unfold RayCross; infer_instance

/-- Ray crossings are exactly traversals of a horizontal edge `(c.1, y)`–`(c.1 + 1, y)`
at a height `y ≤ c.2`. -/
theorem rayCross_iff (c : Cell) (p q : Point) :
    RayCross c p q ↔ ∃ y ≤ c.2, (UnitEdge.horizontal (c.1, y)).Traverses p q := by
  constructor
  · rintro ⟨hy, hb, hx | hx⟩
    · exact ⟨p.2, hb, Or.inl ⟨Prod.ext hx.1 rfl, Prod.ext hx.2 hy.symm⟩⟩
    · exact ⟨p.2, hb, Or.inr ⟨Prod.ext hx.1 rfl, Prod.ext hx.2 hy.symm⟩⟩
  · rintro ⟨y, hyb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, hyb, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, hyb, Or.inr ⟨rfl, rfl⟩⟩

theorem ind_rayCross_comm (c : Cell) (p q : Point) :
    ind (RayCross c p q) = ind (RayCross c q p) := by
  apply ind_congr
  unfold RayCross
  constructor <;> intro h <;> omega

/-- Per-step form of the vertical local difference. -/
theorem ind_rayCross_north (c : Cell) (p q : Point) :
    ind (RayCross c.north p q) = ind (RayCross c p q) + ind (c.northEdge.Traverses p q) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  unfold ind
  by_cases h1 : RayCross (Cell.north (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.northEdge (a, b)).Traverses (x, y) (x', y') <;>
  simp only [h1, h2, h3, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.north, Cell.northEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, Prod.mk.injEq] at h1 h2 h3
       omega)

/-- Membership in the half-column `{(c.1 + 1, y) | y ≤ c.2}` below the east neighbour. -/
def StripIn (c : Cell) (r : Point) : Prop := r.1 = c.1 + 1 ∧ r.2 ≤ c.2

instance (c : Cell) (r : Point) : Decidable (StripIn c r) := by
  unfold StripIn; infer_instance

/-- Per-step form of the horizontal local difference: the extra term is the cut indicator
of the half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem ind_rayCross_east (c : Cell) {p q : Point} (h : UnitStep p q) :
    ind (RayCross c.east p q) = ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
      (ind (StripIn c p) + ind (StripIn c q)) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  unfold ind
  by_cases h1 : RayCross (Cell.east (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.eastEdge (a, b)).Traverses (x, y) (x', y') <;>
  by_cases h4 : StripIn (a, b) (x, y) <;>
  by_cases h5 : StripIn (a, b) (x', y') <;>
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.east, Cell.eastEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, StripIn, Prod.mk.injEq] at h1 h2 h3 h4 h5
       omega)

/-- Per-step form of the above-box case: below the cell's height a ray crossing is a
crossing of the full vertical line `x = c.1 + 1/2`. -/
theorem ind_rayCross_above (c : Cell) {p q : Point} (h : UnitStep p q) (hp : p.2 ≤ c.2) :
    ind (RayCross c p q) = ind (p.1 ≤ c.1) + ind (q.1 ≤ c.1) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  simp only at hp
  unfold ind
  by_cases h1 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h2 : x ≤ a <;>
  by_cases h3 : x' ≤ a <;>
  simp only [h1, h2, h3, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross] at h1
       omega)

/-- An axis-parallel closed box `[xmin, xmax] × [ymin, ymax]`. -/
structure Box where
  xmin : ℤ
  xmax : ℤ
  ymin : ℤ
  ymax : ℤ

/-- The box contains a lattice point. -/
def Box.Contains (b : Box) (p : Point) : Prop :=
  b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧ b.ymin ≤ p.2 ∧ p.2 ≤ b.ymax

instance (b : Box) (p : Point) : Decidable (b.Contains p) := by
  unfold Box.Contains; infer_instance

/-- The centre `(c.1 + 1/2, c.2 + 1/2)` of the dual cell lies outside the box. -/
def Box.CellOutside (b : Box) (c : Cell) : Prop :=
  c.1 < b.xmin ∨ b.xmax ≤ c.1 ∨ c.2 < b.ymin ∨ b.ymax ≤ c.2

/-- A finite closed nearest-neighbour walk `vertex 0, …, vertex length = vertex 0`.
Values of `vertex` beyond `length` are irrelevant. -/
structure ClosedWalk where
  length : ℕ
  vertex : ℕ → Point
  step : ∀ i < length, UnitStep (vertex i) (vertex (i + 1))
  closed : vertex length = vertex 0

namespace ClosedWalk

variable (w : ClosedWalk)

/-- The walk visits a lattice point. -/
def Visits (p : Point) : Prop := ∃ i ≤ w.length, w.vertex i = p

/-- Sum over the steps of the walk of a per-step value. -/
def stepSum (F : Point → Point → ZMod 2) : ZMod 2 :=
  ∑ i ∈ range w.length, F (w.vertex i) (w.vertex (i + 1))

/-- Traversal multiplicity of an edge: the number of steps along it, either direction. -/
def multiplicity (e : UnitEdge) : ℕ :=
  #{i ∈ range w.length | e.Traverses (w.vertex i) (w.vertex (i + 1))}

/-- Plain membership of an edge in the walk (traversed at least once). -/
def OnWalk (e : UnitEdge) : Prop := ∃ i < w.length, e.Traverses (w.vertex i) (w.vertex (i + 1))

/-- Crossings, with multiplicity, of the downward ray from the centre of `c`. -/
def crossingCount (c : Cell) : ℕ :=
  #{i ∈ range w.length | RayCross c (w.vertex i) (w.vertex (i + 1))}

/-- The GEO1 dual-cell parity `π(c)`. -/
def parity (c : Cell) : ZMod 2 := (w.crossingCount c : ZMod 2)

/-- Parity attached to a lattice point: that of the dual cell to its upper right. -/
def vertexParity (p : Point) : ZMod 2 := w.parity p

/-- Number of steps crossing the cut of a Boolean side predicate. -/
def cutCount (S : Point → Bool) : ℕ :=
  #{i ∈ range w.length | S (w.vertex i) ≠ S (w.vertex (i + 1))}

/-- The walk lies in the box. -/
def InBox (b : Box) : Prop := ∀ i ≤ w.length, b.Contains (w.vertex i)

/-- A simple cycle: at least three steps and no repeated vertex before closing. -/
def IsSimple : Prop :=
  3 ≤ w.length ∧ ∀ i < w.length, ∀ j < w.length, w.vertex i = w.vertex j → i = j

theorem cast_card_eq_stepSum (P : Point → Point → Prop) [∀ p q, Decidable (P p q)] :
    ((#{i ∈ range w.length | P (w.vertex i) (w.vertex (i + 1))} : ℕ) : ZMod 2) =
      w.stepSum (fun p q => ind (P p q)) := by
  rw [natCast_card_filter]; rfl

theorem parity_eq_stepSum (c : Cell) :
    w.parity c = w.stepSum (fun p q => ind (RayCross c p q)) :=
  w.cast_card_eq_stepSum (fun p q => RayCross c p q)

theorem cast_multiplicity_eq_stepSum (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = w.stepSum (fun p q => ind (e.Traverses p q)) :=
  w.cast_card_eq_stepSum (fun p q => e.Traverses p q)

theorem stepSum_congr {F G : Point → Point → ZMod 2}
    (h : ∀ i < w.length, F (w.vertex i) (w.vertex (i + 1)) = G (w.vertex i) (w.vertex (i + 1))) :
    w.stepSum F = w.stepSum G :=
  Finset.sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem stepSum_add (F G : Point → Point → ZMod 2) :
    w.stepSum (fun p q => F p q + G p q) = w.stepSum F + w.stepSum G :=
  Finset.sum_add_distrib

/-- Telescoping: the endpoint indicators of a closed walk sum to zero modulo two. -/
theorem stepSum_ind_add_ind (A : Point → Prop) [DecidablePred A] :
    w.stepSum (fun p q => ind (A p) + ind (A q)) = 0 := by
  have h : ∀ i, ind (A (w.vertex i)) + ind (A (w.vertex (i + 1))) =
      ind (A (w.vertex (i + 1))) - ind (A (w.vertex i)) := by
    intro i; unfold ind; split_ifs <;> decide
  calc w.stepSum (fun p q => ind (A p) + ind (A q))
      = ∑ i ∈ range w.length, ((fun k => ind (A (w.vertex k))) (i + 1) -
          (fun k => ind (A (w.vertex k))) i) := Finset.sum_congr rfl fun i _ => h i
    _ = ind (A (w.vertex w.length)) - ind (A (w.vertex 0)) := Finset.sum_range_sub _ _
    _ = 0 := by rw [w.closed, sub_self]

/-- **GEO1, even cuts.** A closed walk crosses the cut of any side predicate an even number
of times. -/
theorem cutCount_even (S : Point → Bool) : Even (w.cutCount S) := by
  have h : ∀ p q : Point, ind (S p ≠ S q) = ind (S p = true) + ind (S q = true) := by
    intro p q
    generalize S p = s
    generalize S q = t
    cases s <;> cases t <;> decide
  have key : ((w.cutCount S : ℕ) : ZMod 2) = 0 := by
    refine (w.cast_card_eq_stepSum (fun p q => S p ≠ S q)).trans ?_
    calc w.stepSum (fun p q => ind (S p ≠ S q))
        = w.stepSum (fun p q => ind (S p = true) + ind (S q = true)) :=
          w.stepSum_congr fun i _ => h _ _
      _ = 0 := w.stepSum_ind_add_ind (fun p => S p = true)
  exact (ZMod.natCast_eq_zero_iff_even).mp key

/-- **GEO1, local difference (vertical neighbours).** -/
theorem parity_north (c : Cell) :
    w.parity c.north = w.parity c + w.multiplicity c.northEdge := by
  rw [w.parity_eq_stepSum c.north, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum,
    ← stepSum_add]
  exact w.stepSum_congr fun i _ => ind_rayCross_north c _ _

/-- **GEO1, local difference (horizontal neighbours).** Uses the even cut of the
half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem parity_east (c : Cell) :
    w.parity c.east = w.parity c + w.multiplicity c.eastEdge := by
  rw [w.parity_eq_stepSum c.east, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum]
  have hz := w.stepSum_ind_add_ind (StripIn c)
  calc w.stepSum (fun p q => ind (RayCross c.east p q))
      = w.stepSum (fun p q => ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
          (ind (StripIn c p) + ind (StripIn c q))) :=
        w.stepSum_congr fun i hi => ind_rayCross_east c (w.step i hi)
    _ = w.stepSum (fun p q => ind (RayCross c p q)) +
          w.stepSum (fun p q => ind (c.eastEdge.Traverses p q)) + 0 := by
        rw [stepSum_add, stepSum_add, ← hz]
    _ = _ := add_zero _

/-- An edge with an unvisited endpoint has multiplicity zero. -/
theorem multiplicity_eq_zero_of_not_visits {e : UnitEdge}
    (h : ¬w.Visits e.base ∨ ¬w.Visits e.tip) : w.multiplicity e = 0 := by
  unfold multiplicity
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi ht
  have hi' := mem_range.mp hi
  have v1 : w.Visits (w.vertex i) := ⟨i, hi'.le, rfl⟩
  have v2 : w.Visits (w.vertex (i + 1)) := ⟨i + 1, hi', rfl⟩
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at v1 <;> rw [h2] at v2 <;> tauto

theorem parity_east_of_not_visits (a b : ℤ)
    (h : ¬w.Visits (a + 1, b) ∨ ¬w.Visits (a + 1, b + 1)) :
    w.parity (a + 1, b) = w.parity (a, b) := by
  have := w.parity_east (a, b)
  rw [w.multiplicity_eq_zero_of_not_visits (e := Cell.eastEdge (a, b)) h, Nat.cast_zero,
    add_zero] at this
  exact this

theorem parity_north_of_not_visits (a b : ℤ)
    (h : ¬w.Visits (a, b + 1) ∨ ¬w.Visits (a + 1, b + 1)) :
    w.parity (a, b + 1) = w.parity (a, b) := by
  have := w.parity_north (a, b)
  rw [w.multiplicity_eq_zero_of_not_visits (e := Cell.northEdge (a, b)) h, Nat.cast_zero,
    add_zero] at this
  exact this

/-- **GEO1, off-walk vertices.** The four dual cells at an unvisited vertex `(a + 1, b + 1)`
have the same parity. -/
theorem parity_around_of_not_visits (a b : ℤ) (h : ¬w.Visits (a + 1, b + 1)) :
    w.parity (a, b) = w.parity (a + 1, b + 1) ∧ w.parity (a + 1, b) = w.parity (a + 1, b + 1) ∧
      w.parity (a, b + 1) = w.parity (a + 1, b + 1) := by
  have h1 := w.parity_east_of_not_visits a b (Or.inr h)
  have h2 := w.parity_north_of_not_visits a b (Or.inr h)
  have h3 := w.parity_east_of_not_visits a (b + 1) (Or.inl h)
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, h2]
  · rw [h3, h2, h1]
  · rw [h3]

/-- **GEO1, local constancy.** Adjacent unvisited lattice points have equal vertex parity. -/
theorem vertexParity_eq_of_unitStep {p q : Point} (hpq : UnitStep p q) (hp : ¬w.Visits p)
    (hq : ¬w.Visits q) : w.vertexParity p = w.vertexParity q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at hpq
  unfold vertexParity
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hq ⊢
  · exact (w.parity_east_of_not_visits x y (Or.inl hq)).symm
  · have := w.parity_east_of_not_visits (x - 1) y (Or.inl (by simpa using hp))
    simpa using this
  · exact (w.parity_north_of_not_visits x y (Or.inl hq)).symm
  · have := w.parity_north_of_not_visits x (y - 1) (Or.inl (by simpa using hp))
    simpa using this

/-- **GEO1, constancy along avoiding walks.** Reuses `Geometry.value_eq_end_of_walk`. -/
theorem vertexParity_eq_of_avoiding {p q : Point} (γ : gridGraph.Walk p q)
    (havoid : ∀ r ∈ γ.support, ¬w.Visits r) : w.vertexParity p = w.vertexParity q := by
  have h := value_eq_end_of_walk (fun r => decide (w.vertexParity r = 1)) γ
    (fun x y hx hy hxy => by
      simp only [w.vertexParity_eq_of_unitStep hxy (havoid x hx) (havoid y hy)])
    p γ.start_mem_support
  exact zmod2_eq_of_decide_eq h

/-- **GEO1, exterior zero.** A dual cell whose centre lies outside a box containing the
walk has parity zero. -/
theorem parity_eq_zero_of_cellOutside {b : Box} (hw : w.InBox b) {c : Cell}
    (hc : b.CellOutside c) : w.parity c = 0 := by
  rw [w.parity_eq_stepSum]
  rcases (show (c.1 < b.xmin ∨ b.xmax ≤ c.1 ∨ c.2 < b.ymin) ∨ b.ymax ≤ c.2 by
      unfold Box.CellOutside at hc; tauto) with hc | hc
  · -- left, right or below: no step crosses the ray
    calc w.stepSum (fun p q => ind (RayCross c p q)) = w.stepSum (fun _ _ => 0) :=
          w.stepSum_congr fun i hi => by
            have h1 := hw i hi.le
            have h2 := hw (i + 1) hi
            unfold ind
            rw [if_neg]
            intro hr
            unfold RayCross at hr
            unfold Box.Contains at h1 h2
            omega
      _ = 0 := Finset.sum_const_zero
  · -- above: the count is the full vertical-line cut, which is even
    calc w.stepSum (fun p q => ind (RayCross c p q))
        = w.stepSum (fun p q => ind (p.1 ≤ c.1) + ind (q.1 ≤ c.1)) :=
          w.stepSum_congr fun i hi => ind_rayCross_above c (w.step i hi)
            (le_trans (hw i hi.le).2.2.2 hc)
      _ = 0 := w.stepSum_ind_add_ind (fun r : Point => r.1 ≤ c.1)

/-- Every closed walk lies in some box. -/
theorem exists_box : ∃ b : Box, w.InBox b := by
  obtain ⟨R, hR⟩ : ∃ R : ℤ,
      R = ∑ i ∈ range (w.length + 1), (|(w.vertex i).1| + |(w.vertex i).2|) := ⟨_, rfl⟩
  refine ⟨⟨-R, R, -R, R⟩, fun i hi => ?_⟩
  have hle : |(w.vertex i).1| + |(w.vertex i).2| ≤ R := by
    rw [hR]
    exact Finset.single_le_sum (f := fun i => |(w.vertex i).1| + |(w.vertex i).2|)
      (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_range.mpr (by omega))
  have a1 := le_abs_self (w.vertex i).1
  have a2 := neg_abs_le (w.vertex i).1
  have a3 := le_abs_self (w.vertex i).2
  have a4 := neg_abs_le (w.vertex i).2
  have a5 := abs_nonneg (w.vertex i).1
  have a6 := abs_nonneg (w.vertex i).2
  unfold Box.Contains
  simp only
  omega

/-! ### Multiplicity versus membership -/

theorem onWalk_iff_pos (e : UnitEdge) : w.OnWalk e ↔ 0 < w.multiplicity e := by
  unfold OnWalk multiplicity
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi, ht⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_range.mpr hi, ht⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, ht⟩

/-- On a simple cycle every edge is traversed at most once. -/
theorem multiplicity_le_one (hs : w.IsSimple) (e : UnitEdge) : w.multiplicity e ≤ 1 := by
  unfold multiplicity
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  obtain ⟨hn, hinj⟩ := hs
  have succ_idx : ∀ k < w.length, ∃ k' < w.length, w.vertex (k + 1) = w.vertex k' ∧
      (k' = k + 1 ∨ (k + 1 = w.length ∧ k' = 0)) := by
    intro k hk
    by_cases hk1 : k + 1 < w.length
    · exact ⟨k + 1, hk1, rfl, Or.inl rfl⟩
    · refine ⟨0, by omega, ?_, Or.inr ⟨by omega, rfl⟩⟩
      rw [show k + 1 = w.length by omega, w.closed]
  obtain ⟨i', hi'n, hvi', hi'⟩ := succ_idx i hi.1
  obtain ⟨j', hj'n, hvj', hj'⟩ := succ_idx j hj.1
  rcases hi.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)

/-- On a simple cycle, odd multiplicity is ordinary edge membership. -/
theorem cast_multiplicity_eq_one_iff (hs : w.IsSimple) (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = 1 ↔ w.OnWalk e := by
  rw [w.onWalk_iff_pos]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (w.multiplicity_le_one hs e) with h | h <;>
    rw [h] <;> decide

/-- **GEO1, simple-cycle corollary (vertical neighbours).** -/
theorem simpleCycle_parity_north_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.north ≠ w.parity c ↔ w.OnWalk c.northEdge := by
  rw [w.parity_north, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]

/-- **GEO1, simple-cycle corollary (horizontal neighbours).** -/
theorem simpleCycle_parity_east_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.east ≠ w.parity c ↔ w.OnWalk c.eastEdge := by
  rw [w.parity_east, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]

/-- The two-step backtrack `p → q → p`. -/
def backtrack (p q : Point) (h : UnitStep p q) : ClosedWalk where
  length := 2
  vertex := fun i => if i = 1 then q else p
  step := by
    intro i hi
    interval_cases i
    · simpa using h
    · simpa using h.symm
  closed := by simp

theorem backtrack_vertex_zero (p q : Point) (h : UnitStep p q) :
    (backtrack p q h).vertex 0 = p := by
  simp [backtrack]

theorem backtrack_parity (p q : Point) (h : UnitStep p q) (c : Cell) :
    (backtrack p q h).parity c = 0 := by
  rw [parity_eq_stepSum]
  simp only [stepSum, backtrack, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [show (0 : ℕ) ≠ 1 by decide, show (1 : ℕ) + 1 ≠ 1 by decide, if_true, if_false]
  rw [ind_rayCross_comm c q p, ind_add_self]

/-- **GEO1 / K3, multiplicity probe.** The backtrack `p → q → p` traverses the edge of
`p q` (so the edge is a member of the walk), with multiplicity two, and every dual-cell
parity is zero: membership cannot replace odd multiplicity in the local difference. -/
theorem backtrack_membership_counterexample (p q : Point) (h : UnitStep p q) (e : UnitEdge)
    (he : e.Traverses p q) :
    (backtrack p q h).OnWalk e ∧ (backtrack p q h).multiplicity e = 2 ∧
      ∀ c : Cell, (backtrack p q h).parity c = 0 := by
  have hall : ∀ i ∈ range (backtrack p q h).length,
      e.Traverses ((backtrack p q h).vertex i) ((backtrack p q h).vertex (i + 1)) := by
    intro i hi
    have hi' : i < 2 := mem_range.mp hi
    interval_cases i
    · simpa [backtrack] using he
    · simpa [backtrack] using (e.traverses_comm p q).mp he
  refine ⟨⟨0, Nat.two_pos, hall 0 (by simp [backtrack])⟩, ?_, backtrack_parity p q h⟩
  unfold multiplicity
  rw [Finset.filter_true_of_mem hall, Finset.card_range]
  rfl

/-- Vertex function of the concatenation of two closed walks at a common base point. -/
def appendVertex (w₁ w₂ : ClosedWalk) (i : ℕ) : Point :=
  if i ≤ w₁.length then w₁.vertex i else w₂.vertex (i - w₁.length)

theorem appendVertex_left (w₁ w₂ : ClosedWalk) {i : ℕ} (hi : i ≤ w₁.length) :
    appendVertex w₁ w₂ i = w₁.vertex i := by
  simp [appendVertex, hi]

theorem appendVertex_right (w₁ w₂ : ClosedWalk) (h : w₂.vertex 0 = w₁.vertex 0) (j : ℕ) :
    appendVertex w₁ w₂ (w₁.length + j) = w₂.vertex j := by
  unfold appendVertex
  by_cases hj : j = 0
  · subst hj
    simp [w₁.closed, h]
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- Concatenation of two closed walks with the same base point. -/
def append (w₁ w₂ : ClosedWalk) (h : w₂.vertex 0 = w₁.vertex 0) : ClosedWalk where
  length := w₁.length + w₂.length
  vertex := appendVertex w₁ w₂
  step := by
    intro i hi
    by_cases hi1 : i < w₁.length
    · rw [appendVertex_left w₁ w₂ hi1.le, appendVertex_left w₁ w₂ hi1]
      exact w₁.step i hi1
    · obtain ⟨j, rfl⟩ : ∃ j, i = w₁.length + j := ⟨i - w₁.length, by omega⟩
      rw [appendVertex_right w₁ w₂ h j, add_assoc, appendVertex_right w₁ w₂ h (j + 1)]
      exact w₂.step j (by omega)
  closed := by
    rw [appendVertex_right w₁ w₂ h, w₂.closed, h, appendVertex_left w₁ w₂ (Nat.zero_le _)]

theorem stepSum_append (w₁ w₂ : ClosedWalk) (h : w₂.vertex 0 = w₁.vertex 0)
    (F : Point → Point → ZMod 2) :
    (append w₁ w₂ h).stepSum F = w₁.stepSum F + w₂.stepSum F := by
  unfold stepSum
  simp only [append]
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [appendVertex_left w₁ w₂ hi'.le, appendVertex_left w₁ w₂ hi']
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [appendVertex_right w₁ w₂ h j, add_assoc, appendVertex_right w₁ w₂ h (j + 1)]

/-- Parity is additive under concatenation of closed walks. -/
theorem parity_append (w₁ w₂ : ClosedWalk) (h : w₂.vertex 0 = w₁.vertex 0) (c : Cell) :
    (append w₁ w₂ h).parity c = w₁.parity c + w₂.parity c := by
  rw [parity_eq_stepSum, parity_eq_stepSum, parity_eq_stepSum, stepSum_append]

/-- **GEO1 / K3, immediate retrace.** Appending an immediate retrace `p → q → p` at the base
point leaves every dual-cell parity unchanged. -/
theorem parity_append_backtrack (q : Point) (h : UnitStep (w.vertex 0) q) (c : Cell) :
    (append w (backtrack (w.vertex 0) q h) (backtrack_vertex_zero _ _ _)).parity c =
      w.parity c := by
  rw [parity_append, backtrack_parity, add_zero]

/-- The unit square `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)`. -/
def unitSquare : ClosedWalk where
  length := 4
  vertex := fun i => if i = 1 then (1, 0) else if i = 2 then (1, 1) else
    if i = 3 then (0, 1) else (0, 0)
  step := by
    intro i hi
    interval_cases i <;> decide
  closed := by decide

theorem unitSquare_isSimple : unitSquare.IsSimple := by
  refine ⟨by decide, ?_⟩
  intro i hi j hj
  change i < 4 at hi
  change j < 4 at hj
  interval_cases i <;> interval_cases j <;> decide

/-- **GEO1 / K3, simple-square specialization.** The unit square has interior cell `(0,0)`
of parity one, and every other dual cell has parity zero (by exterior zero). -/
theorem unitSquare_interior_exterior :
    unitSquare.parity (0, 0) = 1 ∧ ∀ c : Cell, c ≠ (0, 0) → unitSquare.parity c = 0 := by
  constructor
  · rw [parity_eq_stepSum]
    decide
  · intro c hc
    have hbox : unitSquare.InBox ⟨0, 1, 0, 1⟩ := by
      intro i hi
      change i ≤ 4 at hi
      interval_cases i <;> decide
    refine unitSquare.parity_eq_zero_of_cellOutside hbox ?_
    obtain ⟨a, b⟩ := c
    simp only [ne_eq, Prod.mk.injEq] at hc
    unfold Box.CellOutside
    simp only
    omega

end ClosedWalk

/-- **GEO1 (`closedWalk_parity`).** For a finite closed nearest-neighbour walk, with
dual-cell parity counted with traversal multiplicity: every vertex cut is even; neighbouring
dual cells differ by the multiplicity, modulo two, of their common edge; the four cells at
an unvisited vertex agree, and vertex parity is constant along lattice walks avoiding the
walk; cells outside any containing box have parity zero. -/
theorem closedWalk_parity (w : ClosedWalk) :
    (∀ S : Point → Bool, Even (w.cutCount S)) ∧
    (∀ c : Cell, w.parity c.north = w.parity c + w.multiplicity c.northEdge ∧
      w.parity c.east = w.parity c + w.multiplicity c.eastEdge) ∧
    (∀ a b : ℤ, ¬w.Visits (a + 1, b + 1) →
      w.parity (a, b) = w.parity (a + 1, b + 1) ∧
        w.parity (a + 1, b) = w.parity (a + 1, b + 1) ∧
        w.parity (a, b + 1) = w.parity (a + 1, b + 1)) ∧
    (∀ (p q : Point) (γ : gridGraph.Walk p q), (∀ r ∈ γ.support, ¬w.Visits r) →
      w.vertexParity p = w.vertexParity q) ∧
    (∀ b : Box, w.InBox b → ∀ c : Cell, b.CellOutside c → w.parity c = 0) :=
  ⟨w.cutCount_even, fun c => ⟨w.parity_north c, w.parity_east c⟩,
    w.parity_around_of_not_visits, fun _ _ γ h => w.vertexParity_eq_of_avoiding γ h,
    fun _ hb _ hc => w.parity_eq_zero_of_cellOutside hb hc⟩

/-! ### GEO2: side parity along a simple cycle -/

/-- The dual cell on the left of the unit step `p → q` (sharing the step's edge). -/
def leftCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2 - 1)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1 - 1, p.2)
  else (p.1, p.2 - 1)

/-- The dual cell on the right of the unit step `p → q` (sharing the step's edge). -/
def rightCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2 - 1)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1, p.2)
  else (p.1 - 1, p.2 - 1)

section CellValues

variable (a b : ℤ)

theorem leftCell_east : leftCell (a, b) (a + 1, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_west : leftCell (a, b) (a - 1, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_north : leftCell (a, b) (a, b + 1) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_south : leftCell (a, b) (a, b - 1) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_from_west : leftCell (a - 1, b) (a, b) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_from_east : leftCell (a + 1, b) (a, b) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp
theorem leftCell_from_south : leftCell (a, b - 1) (a, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem leftCell_from_north : leftCell (a, b + 1) (a, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp
theorem rightCell_east : rightCell (a, b) (a + 1, b) = (a, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem rightCell_west : rightCell (a, b) (a - 1, b) = (a - 1, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem rightCell_north : rightCell (a, b) (a, b + 1) = (a, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
theorem rightCell_south : rightCell (a, b) (a, b - 1) = (a - 1, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

end CellValues

private theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  revert a b; decide

private theorem unitStep_to_cases {x q : Point} (h : UnitStep x q) :
    q = (x.1 + 1, x.2) ∨ q = (x.1 - 1, x.2) ∨ q = (x.1, x.2 + 1) ∨ q = (x.1, x.2 - 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := q
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

private theorem unitStep_from_cases {u x : Point} (h : UnitStep u x) :
    u = (x.1 - 1, x.2) ∨ u = (x.1 + 1, x.2) ∨ u = (x.1, x.2 - 1) ∨ u = (x.1, x.2 + 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := u
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

namespace ClosedWalk

variable (w : ClosedWalk)

/-- **GEO2, local turn consistency.** At a vertex `x` entered from `u` and left towards
`y ≠ u` (straight, left or right turn), if every walk edge at `x` is one of the two used
edges, the left cells of the two steps have equal parity. -/
theorem leftCell_parity_eq_of_turn {u x y : Point} (hux : UnitStep u x) (hxy : UnitStep x y)
    (hyu : y ≠ u)
    (hfree : ∀ e : UnitEdge, (e.base = x ∨ e.tip = x) → w.OnWalk e →
      e.Traverses u x ∨ e.Traverses x y) :
    w.parity (leftCell u x) = w.parity (leftCell x y) := by
  have hu := unitStep_from_cases hux
  have hy := unitStep_to_cases hxy
  obtain ⟨a, b⟩ := x
  simp only at hu hy
  have free : ∀ e : UnitEdge, (e.base = (a, b) ∨ e.tip = (a, b)) → ¬e.Traverses u (a, b) →
      ¬e.Traverses (a, b) y → (w.multiplicity e : ZMod 2) = 0 := by
    intro e he h1 h2
    have hn : ¬w.OnWalk e := fun hon => (hfree e he hon).elim h1 h2
    rw [w.onWalk_iff_pos, not_lt, Nat.le_zero] at hn
    rw [hn, Nat.cast_zero]
  have zN := free (.vertical (a, b)) (Or.inl rfl)
  have zE := free (.horizontal (a, b)) (Or.inl rfl)
  have zW := free (.horizontal (a - 1, b)) (Or.inr (by simp [UnitEdge.tip]))
  have zS := free (.vertical (a, b - 1)) (Or.inr (by simp [UnitEdge.tip]))
  have hN := w.parity_east (a - 1, b)
  have hE := w.parity_north (a, b - 1)
  have hW := w.parity_north (a - 1, b - 1)
  have hS := w.parity_east (a - 1, b - 1)
  simp only [Cell.east, Cell.north, Cell.eastEdge, Cell.northEdge, sub_add_cancel] at hN hE hW hS
  clear free hfree hux hxy
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hyu
    | (simp only [leftCell_from_west, leftCell_from_east, leftCell_from_south,
          leftCell_from_north, leftCell_east, leftCell_west, leftCell_north, leftCell_south] <;>
       (first
         | rw [zN (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hN
         | clear hN) <;>
       (first
         | rw [zE (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hE
         | clear hE) <;>
       (first
         | rw [zW (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hW
         | clear hW) <;>
       (first
         | rw [zS (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hS
         | clear hS) <;>
       (clear zN zE zW zS hyu
        generalize w.parity (a, b) = tNE at *
        generalize w.parity (a - 1, b) = tNW at *
        generalize w.parity (a - 1, b - 1) = tSW at *
        generalize w.parity (a, b - 1) = tSE at *
        subst_vars
        try rfl))

/-- On a simple cycle with `i + 1 < length` the walk does not immediately backtrack. -/
theorem IsSimple.no_backtrack {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) : w.vertex (i + 1 + 1) ≠ w.vertex i := by
  intro h
  by_cases h2 : i + 1 + 1 < w.length
  · have := hs.2 (i + 1 + 1) h2 i (by omega) h
    omega
  · have hn : i + 1 + 1 = w.length := by omega
    rw [hn, w.closed] at h
    have := hs.2 0 (by omega) i (by omega) h
    have := hs.1
    omega

/-- On a simple cycle the only walk edges at `vertex (i + 1)` are those of steps `i` and
`i + 1`. -/
theorem IsSimple.incident {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (e : UnitEdge) (he : e.base = w.vertex (i + 1) ∨ e.tip = w.vertex (i + 1))
    (hon : w.OnWalk e) :
    e.Traverses (w.vertex i) (w.vertex (i + 1)) ∨
      e.Traverses (w.vertex (i + 1)) (w.vertex (i + 1 + 1)) := by
  obtain ⟨m, hm, ht⟩ := hon
  have hx : w.vertex (i + 1) = w.vertex m ∨ w.vertex (i + 1) = w.vertex (m + 1) := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with he | he <;>
      first
      | exact Or.inl (he.symm.trans h1.symm)
      | exact Or.inr (he.symm.trans h2.symm)
  rcases hx with hx | hx
  · have : i + 1 = m := hs.2 (i + 1) hi m hm hx
    subst this
    exact Or.inr ht
  · by_cases hm1 : m + 1 < w.length
    · have h1 : i + 1 = m + 1 := hs.2 (i + 1) hi (m + 1) hm1 hx
      have : m = i := by omega
      subst this
      exact Or.inl ht
    · have hn : m + 1 = w.length := by omega
      rw [hn, w.closed] at hx
      have := hs.2 (i + 1) hi 0 (by omega) hx
      omega

/-- **GEO2, propagation step.** Consecutive steps of a simple cycle have equal left-side
parity. -/
theorem IsSimple.leftCell_parity_succ {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) :
    w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) :=
  w.leftCell_parity_eq_of_turn (w.step i (by omega)) (w.step (i + 1) hi) (hs.no_backtrack hi)
    (fun e he hon => hs.incident hi e he hon)

private theorem parity_ne_south {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.horizontal (a, b))) : w.parity (a, b - 1) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_north_ne_iff hs (a, b - 1)).mpr
    (by simp only [Cell.northEdge, sub_add_cancel]; exact h)
  simp only [Cell.north, sub_add_cancel] at h'
  exact Ne.symm h'

private theorem parity_ne_west {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.vertical (a, b))) : w.parity (a - 1, b) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_east_ne_iff hs (a - 1, b)).mpr
    (by simp only [Cell.eastEdge, sub_add_cancel]; exact h)
  simp only [Cell.east, sub_add_cancel] at h'
  exact Ne.symm h'

/-- **GEO2, opposite sides.** The right and left cells of every step of a simple cycle
have opposite parity. -/
theorem IsSimple.rightCell_parity {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i < w.length) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) + 1 := by
  have hstep := w.step i hi
  have htr : ∀ e : UnitEdge, e.Traverses (w.vertex i) (w.vertex (i + 1)) → w.OnWalk e :=
    fun e he => ⟨i, hi, he⟩
  have hq := unitStep_to_cases hstep
  generalize w.vertex (i + 1) = q at *
  generalize w.vertex i = p at *
  obtain ⟨a, b⟩ := p
  simp only at hq
  apply zmod2_eq_add_one_of_ne
  rcases hq with rfl | rfl | rfl | rfl
  · rw [rightCell_east, leftCell_east]
    exact parity_ne_south hs a b (htr _ (Or.inl ⟨rfl, rfl⟩))
  · rw [rightCell_west, leftCell_west]
    exact Ne.symm (parity_ne_south hs (a - 1) b
      (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩)))
  · rw [rightCell_north, leftCell_north]
    exact Ne.symm (parity_ne_west hs a b (htr _ (Or.inl ⟨rfl, rfl⟩)))
  · rw [rightCell_south, leftCell_south]
    exact parity_ne_west hs a (b - 1) (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩))

/-- **GEO2, constancy.** Left-side parity is the same at every step of a simple cycle. -/
theorem IsSimple.leftCell_parity_const {w : ClosedWalk} (hs : w.IsSimple) :
    ∀ i < w.length, w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex 0) (w.vertex 1)) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
      rw [← hs.leftCell_parity_succ (by omega : k + 1 < w.length)]
      exact ih (by omega)

/-- On the counterclockwise unit square the left side is the interior: every left cell has
parity one (non-vacuity witness for GEO2). -/
theorem unitSquare_leftCell_parity :
    ∀ i < unitSquare.length,
      unitSquare.parity (leftCell (unitSquare.vertex i) (unitSquare.vertex (i + 1))) = 1 := by
  intro i hi
  rw [unitSquare_isSimple.leftCell_parity_const i hi]
  have h0 : leftCell (unitSquare.vertex 0) (unitSquare.vertex 1) = (0, 0) := by decide
  rw [h0]
  exact unitSquare_interior_exterior.1

end ClosedWalk

/-- **GEO2 (`simpleCycle_sideParity`).** On a simple cycle the two dual cells beside every
step have opposite parity, and the left-side (hence also the right-side) parity is constant
around the cycle.  No two-component or orientation claim is made. -/
theorem simpleCycle_sideParity (w : ClosedWalk) (hs : w.IsSimple) :
    (∀ i < w.length, w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) + 1) ∧
    (∀ i < w.length, w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex 0) (w.vertex 1))) ∧
    (∀ i < w.length, w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (rightCell (w.vertex 0) (w.vertex 1))) := by
  refine ⟨fun i hi => hs.rightCell_parity hi, hs.leftCell_parity_const, fun i hi => ?_⟩
  rw [hs.rightCell_parity hi, hs.rightCell_parity (by have := hs.1; omega),
    hs.leftCell_parity_const i hi]

end Planar
end Geometry
end Tile

#print axioms Tile.Geometry.Planar.closedWalk_parity
#print axioms Tile.Geometry.Planar.ClosedWalk.simpleCycle_parity_north_ne_iff
#print axioms Tile.Geometry.Planar.ClosedWalk.simpleCycle_parity_east_ne_iff
#print axioms Tile.Geometry.Planar.ClosedWalk.backtrack_membership_counterexample
#print axioms Tile.Geometry.Planar.ClosedWalk.parity_append_backtrack
#print axioms Tile.Geometry.Planar.ClosedWalk.unitSquare_interior_exterior
#print axioms Tile.Geometry.Planar.ClosedWalk.exists_box
#print axioms Tile.Geometry.Planar.simpleCycle_sideParity
#print axioms Tile.Geometry.Planar.ClosedWalk.leftCell_parity_eq_of_turn
#print axioms Tile.Geometry.Planar.ClosedWalk.unitSquare_leftCell_parity
