/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Negative.ThreeD.Confinement
public import Tile.Negative.DoubleWindow
public import Tile.Geometry.Separator
public import Tile.Movies.Splice
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Foundations of the three-dimensional double window

This module is the three-dimensional counterpart of the first third of
`Tile/Negative/DoubleWindow.lean`.  The target of the negative argument stays
two-dimensional (`Witness.T18.system`, temperature two); only the *simulator*
lives in `ℤ³` and is decoded through `Blocks.SliceEmbedding.plane2In3`, whose
macroblock embedding is `p ↦ ![p 0, p 1, 0]`.

Four independent groups of facts are assembled here, in the order in which the
Figure-5/Figure-6 double-window argument consumes them.

* **A. Seed margin.**  A finite seed can always be placed strictly west of a
  scale-aligned sampling cut, with one clear cell of neighbour margin.  In
  three dimensions the only change is that a grid step now has three possible
  axes; two of them leave the `x` coordinate untouched, so the one-cell margin
  is if anything easier.

* **B. The corner base.**  The retained far field of the sampled window is a
  *southeast slab*: east of the arm cut and south of the critical-box midline,
  with the new `z` axis left completely free.  Keeping the base `z`-independent
  is a deliberate design decision, recorded below: it makes the base invariant
  under vertical steps, so the boundary of the window consists of the same two
  ray families as in the plane, each thickened into a slab.

* **C. The six-block descriptor.**  The finite patch carried by the window is
  the *repaired* critical region of `ThreeD/Critical.lean`: both macro-columns
  `column - 1` and `column`, at all three clean-legal macro-heights
  `z ∈ {-1, 0, 1}`.  This is the repair lane for the paper's page-20 planar
  picture — a represented keystone makes its `z = ±1` shadows legal clean fuzz,
  so a bond chain could otherwise bypass the drawn region.  The repair enlarges
  the region **only in `z`**: the descriptor still coincides with its corner
  base at every macro-row other than `0`, and the hook for that statement is
  `InCriticalBox3.blockRow_eq_zero`, a macro-row fact, never a height fact.

* **D. Prefix geometry and the region eliminators.**  `Tile/Negative/`
  `Elimination.lean` is hardwired to `Geometry.Position 2` and is unusable
  here, so the moat, far-east and far-south emptiness results are rebuilt from
  `ThreeD.Clean.not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace`
  together with the dimension-free
  `Witness.T18.Shape.PreFlagpole.no_target_neighbor_*` family.  That whole-column
  eliminator already quantifies over the macro-height, so the three-dimensional
  versions acquire **zero** extra `z`-cases: they are stated for an arbitrary
  macroblock whose `x` and `y` addresses lie in the forbidden planar range, at
  any height whatsoever, including the remote heights `|z| ≥ 2`.

Nothing in this file assumes flatness, planarity or absence of off-slice
growth.  Every macro-height bound that is used is derived, through
`ThreeD/Confinement.lean`, from `Blocks.MapsCleanlyTo`.

The classification core (the box-neighbour trichotomy, the two descriptors and
their agreement lemmas) and the capstone are deliberately *not* here; this file
stops at the end of group D and is importable on its own.
-/

namespace Tile
namespace Negative
namespace ThreeD

open Witness.T18

/-! ## A. Seed margin

The sampled windows of Figures 5 and 6 are cut far to the east of the fixed
finite seed.  The paper draws this; here it is proved, exactly as in the plane,
from finiteness of the seed support. -/

/-- A finite simulator support lies far enough west of a vertical *plane*
`x = xCut` that the support cells and all of their grid neighbours remain
strictly west of it.

Only the `x` coordinate is constrained: the seed may be spread arbitrarily in
`y` and in the new `z` direction.  This is the three-dimensional analogue of
`Negative.SupportWestWithNeighborMargin`. -/
def SupportWestWithNeighborMargin3 (support : Set (Geometry.Position 3))
    (xCut : ℤ) : Prop :=
  ∀ ⦃p⦄, p ∈ support → p 0 + 1 < xCut

/-- Moving the cutting plane further east preserves the margin. -/
theorem SupportWestWithNeighborMargin3.mono
    {support : Set (Geometry.Position 3)} {first second : ℤ}
    (hmargin : SupportWestWithNeighborMargin3 support first)
    (hcuts : first ≤ second) :
    SupportWestWithNeighborMargin3 support second := by
  intro p hp
  exact (hmargin hp).trans_le hcuts

/-- A finite three-dimensional configuration admits an arbitrarily far-east
scale-aligned cutting plane with one-cell neighbour margin.

This proves, rather than draws, the convention that a fixed finite seed can be
placed strictly west of every sampled window.  The proof only inspects the
`x` axis of the macroblock address, so the extra dimension costs nothing. -/
theorem exists_supportWestWithNeighborMargin3_ge
    {simulatorTile : Type*}
    {simulator : Configuration (Geometry.Position 3) simulatorTile}
    (hsupport : simulator.support.Finite) (scale : ℕ+) (minimum : ℤ) :
    ∃ base : ℤ, minimum ≤ base ∧
      SupportWestWithNeighborMargin3 simulator.support
        (Blocks.scaleInt scale * base) := by
  rcases Blocks.exists_blockIndex_axis_upperBound hsupport scale (0 : Fin 3)
      with ⟨bound, hbound⟩
  let base := max minimum (bound + 2)
  refine ⟨base, le_max_left _ _, ?_⟩
  intro cell hcell
  have hindex := hbound cell hcell
  have hcoordinate :=
    (Blocks.coordinate_bounds_of_blockIndex_eq scale cell (0 : Fin 3)
      (Blocks.blockIndex scale cell 0) rfl).2
  have hbase : bound + 1 < base := by
    have := le_max_right minimum (bound + 2)
    omega
  have hblock : Blocks.blockIndex scale cell 0 + 1 < base := by omega
  have hscaled := Int.mul_lt_mul_of_pos_left hblock
    (Blocks.scaleInt_pos scale)
  omega

/-- A grid neighbour can advance by at most one physical `x` coordinate.

This is the only statement of group A whose proof genuinely changes with the
dimension: `fin_cases` on the axis of the direction now produces **three**
branches instead of two.  The two new branches — steps along `y` and along the
new `z` axis — leave the `x` coordinate fixed, so they satisfy the bound with
room to spare. -/
theorem face_neighbor_x_le_add_one3 (face : Geometry.Face 3) :
    face.neighbor 0 ≤ face.cell 0 + 1 := by
  rcases face with ⟨cell, ⟨axis, sign⟩⟩
  fin_cases axis <;> cases sign <;>
    simp [Geometry.Face.neighbor, Geometry.Direction.step,
      Geometry.AxisSign.coefficient, Geometry.Position.translate] <;> omega

/-- A whole-support one-cell west margin rules out seed-owned boundary bonds
for any window known to be `false` strictly west of the cutting plane.

Both endpoints of a boundary face are then west of the cut, so the window takes
the same value on them and the face is not a boundary face after all.  The
argument is purely one-dimensional in `x`, which is why the vertical extent of
the seed is irrelevant. -/
theorem seedBondClear_of_supportWestWithNeighborMargin3
    {Label : Type*} [DecidableEq Label] (S : ATAM.System 3 Label)
    (final : S.State) (window : Geometry.Window 3) (xCut : ℤ)
    (hmargin : SupportWestWithNeighborMargin3 S.seed.support xCut)
    (hfalse : ∀ ⦃p⦄, p 0 < xCut → window p = false) :
    Movies.SeedBondClear S final window := by
  intro face hboundary _hpositive
  by_contra hseed
  have hsupport : face.cell ∈ S.seed.support := by
    change S.seed face.cell ≠ none
    exact hseed
  have hcellMargin := hmargin hsupport
  have hcellX : face.cell 0 < xCut := by omega
  have hneighborX : face.neighbor 0 < xCut :=
    (face_neighbor_x_le_add_one3 face).trans_lt hcellMargin
  exact hboundary ((hfalse hcellX).trans (hfalse hneighborX).symm)

/-! ## B. The corner base

### Design decision: the base is `z`-independent

The retained far field of the sampled window is the relative *southeast slab*
`{ xCut ≤ x } ∩ { y < yCut }`, with the macro-height left free.  There is a
genuine choice here, and it is taken once, in the definition below.

Restricting the base to the decoded plane (`z = 0`) would be wrong for exactly
the reason recorded in `ThreeD/Critical.lean`: legal clean fuzz can occupy the
`z = ±1` shadow of any represented cell, so a `z`-restricted window would put
its own boundary between a block and its own shadow and would have to
adjudicate bonds it has no information about.  Making the base `z`-independent
instead means:

* the base is invariant under every vertical grid step, so an oriented face
  along the `z` axis is **never** a boundary face of the base — the axis-2
  branch of the boundary classification below is vacuous;
* the boundary therefore still consists of the same two ray families as in the
  plane, each of them thickened into a slab by letting `z` range freely;
* consequently the base has no seams of its own in the new direction, and the
  only three-dimensional content of the double window is carried by the finite
  patch of group C, where it belongs.
-/

/-- Relative southeast slab.  Its boundary is a downward vertical *plane* and
a rightward horizontal *plane*, meeting along the line `x = xCut, y = yCut`
which runs parallel to the new `z` axis.

The predicate does not mention `p 2`: see the design discussion above. -/
def southeastBase3 (xCut yCut : ℤ)
    (p : Geometry.Position 3) : Bool :=
  decide (xCut ≤ p 0) && decide (p 1 < yCut)

/-- A scale-aligned horizontal translation moves the corner cut by the same
macroblock displacement.  The displacement `![delta, 0, 0]` is purely
horizontal, so the `y` test is untouched and the `z` coordinate does not enter
the statement at all. -/
theorem southeastBase3_translate_scale (scale : ℕ+) (cut delta : ℤ)
    (p : Geometry.Position 3) :
    southeastBase3 (Blocks.scaleInt scale * cut) 0 p =
      southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0
        (Geometry.Position.translate
          (Blocks.scaleVector scale ![delta, 0, 0]) p) := by
  have hx : Blocks.scaleInt scale * cut ≤ p 0 ↔
      Blocks.scaleInt scale * (cut + delta) ≤
        Blocks.scaleInt scale * delta + p 0 := by
    rw [mul_add]
    constructor <;> intro h <;> omega
  simp [southeastBase3, Blocks.scaleVector, Geometry.Position.translate, hx]
  rfl

/-- Oriented face on the vertical wall of a southeast slab.  Compared with the
planar version this is a two-parameter family — the macro-height `z` is free —
but it is still cut out by the same two coordinate conditions. -/
def OnSoutheastVerticalRay3 (xCut yCut : ℤ)
    (face : Geometry.Face 3) : Prop :=
  face.cell 1 < yCut ∧
    ((face.direction.axis = 0 ∧
        face.direction.sign = .positive ∧ face.cell 0 = xCut - 1) ∨
      (face.direction.axis = 0 ∧
        face.direction.sign = .negative ∧ face.cell 0 = xCut))

/-- Oriented face on the horizontal wall of a southeast slab, again with the
macro-height free. -/
def OnSoutheastHorizontalRay3 (xCut yCut : ℤ)
    (face : Geometry.Face 3) : Prop :=
  xCut ≤ face.cell 0 ∧
    ((face.direction.axis = 1 ∧
        face.direction.sign = .positive ∧ face.cell 1 = yCut - 1) ∨
      (face.direction.axis = 1 ∧
        face.direction.sign = .negative ∧ face.cell 1 = yCut))

/-- Boolean bookkeeping: a conjunction can only change when its varying factor
changes, and then the common factor must have been `true`. -/
private theorem bool_and_right_ne3 {first second common : Bool}
    (h : (first && common) ≠ (second && common)) :
    common = true ∧ first ≠ second := by
  cases first <;> cases second <;> cases common <;> simp_all

/-- Mirror image of `bool_and_right_ne3` for the left factor. -/
private theorem bool_and_left_ne3 {common first second : Bool}
    (h : (common && first) ≠ (common && second)) :
    common = true ∧ first ≠ second := by
  cases common <;> cases first <;> cases second <;> simp_all

/-- Complete classification of the infinite, unpatched corner boundary in three
dimensions.

There are **three** axes to consider and only two ray families in the
conclusion.  The axis-2 branch is vacuous: `southeastBase3` does not read the
`z` coordinate, so a vertical step cannot change its value and the hypothesis
`hcross` is already contradictory there.  This is the payoff of the
`z`-independence decision, and it is the reason the sampled window inherits its
planar boundary ledger unchanged. -/
theorem southeastBase3_ne_neighbor
    (xCut yCut : ℤ) (face : Geometry.Face 3)
    (hcross : southeastBase3 xCut yCut face.cell ≠
      southeastBase3 xCut yCut face.neighbor) :
    OnSoutheastVerticalRay3 xCut yCut face ∨
      OnSoutheastHorizontalRay3 xCut yCut face := by
  rcases face with ⟨cell, ⟨axis, sign⟩⟩
  fin_cases axis
  · cases sign
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_right_ne3 hcross
      have hy : cell 1 < yCut := of_decide_eq_true hparts.1
      have hx : cell 0 = xCut := by
        by_cases hcurrent : xCut ≤ cell 0 <;>
          by_cases hnext : 1 + xCut ≤ cell 0
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inl ⟨hy, Or.inr ⟨rfl, rfl, hx⟩⟩
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_right_ne3 hcross
      have hy : cell 1 < yCut := of_decide_eq_true hparts.1
      have hx : cell 0 = xCut - 1 := by
        by_cases hcurrent : xCut ≤ cell 0 <;>
          by_cases hnext : xCut ≤ 1 + cell 0
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inl ⟨hy, Or.inl ⟨rfl, rfl, hx⟩⟩
  · cases sign
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_left_ne3 hcross
      have hx : xCut ≤ cell 0 := of_decide_eq_true hparts.1
      have hy : cell 1 = yCut := by
        by_cases hcurrent : cell 1 < yCut <;>
          by_cases hnext : cell 1 < 1 + yCut
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inr ⟨hx, Or.inr ⟨rfl, rfl, hy⟩⟩
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_left_ne3 hcross
      have hx : xCut ≤ cell 0 := of_decide_eq_true hparts.1
      have hy : cell 1 = yCut - 1 := by
        by_cases hcurrent : cell 1 < yCut <;>
          by_cases hnext : 1 + cell 1 < yCut
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inr ⟨hx, Or.inl ⟨rfl, rfl, hy⟩⟩
  · -- Axis 2: a vertical step changes neither `p 0` nor `p 1`, so the base
    -- takes the same value on both endpoints and `hcross` is absurd.
    cases sign <;>
      simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross

/-! ## C. The six-block descriptor

The finite patch carried by the sampled window is the physical realization of
the **repaired** critical region `InCriticalBox3`: the two macro-columns
`column - 1` and `column`, each at the three clean-legal macro-heights
`z ∈ {-1, 0, 1}`.  Six macroblocks, not the two drawn on page 20.

The invariant that governs the repair is stated explicitly below as
`figure4WindowDescriptor3_eq_base_of_blockRow_ne_zero`: **the repair enlarges
the patch only in the `z` direction**.  The patch still lives entirely in
macro-row `0`, so away from that row the descriptor is literally its southeast
base.  The hook is the macro-row lemma `InCriticalBox3.blockRow_eq_zero`; the
hypothesis of that theorem is a macro-ROW condition and must never be weakened
into, or replaced by, a macro-height condition.  Heights are supplied by
cleanliness (`ThreeD/Confinement.lean`), rows are supplied by the geometry of
the picture, and confusing the two is exactly the error that the six-block
repair exists to correct. -/

/-- The six physical macroblocks used by the repaired critical event: the
prospective keystone macro-column and its western neighbour, at all three
clean-legal macro-heights.

Compare the planar `Negative.criticalBoxCells`, which lists two macroblocks.
The four extra blocks are the `z = ±1` shadows, and the two pairs play
different roles.

* The *keystone-column* pair `![column, 0, ±1]` is the essential one.
  `Witness.T18.Shape.PreFlagpole` permits `tail = .key`, so the keystone target
  cell may be represented; those two blocks then lie one macroblock face from
  represented support and are **legal clean fuzz**.  A positive-bond chain may
  occupy them and connect the two finger sides while the planar critical
  predicate is still false.  Deleting them would restore the planar gap.
* The *western* pair `![column - 1, 0, ±1]` is carried conservatively.  No
  claim is made that it is legal, and none that it is empty: when this
  descriptor is instantiated with `column = repeats + 1`, at `repeats = 0` the
  western column projects onto the represented seed cell, so those shadows are
  clean-legal as well.

All six are therefore a conservative, translation-stable, height-closed
superset, and **no emptiness of any shadow is assumed or used** anywhere in
this development. -/
def criticalBoxCells3 (scale : ℕ+) (column : ℤ) :
    Finset (Geometry.Position 3) :=
  Blocks.physicalCells scale
    {![column - 1, 0, -1], ![column - 1, 0, 0], ![column - 1, 0, 1],
      ![column, 0, -1], ![column, 0, 0], ![column, 0, 1]}

@[simp]
theorem mem_criticalBoxCells3_iff (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    p ∈ criticalBoxCells3 scale column ↔ InCriticalBox3 scale column p := by
  rw [inCriticalBox3_iff_six]
  simp only [criticalBoxCells3, Blocks.mem_physicalCells_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [Blocks.mem_cells_iff] at hp
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · rintro (hp | hp | hp | hp | hp | hp)
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩

/-- Six-block critical regions separated by at least two macroblock columns
have no physical cell in common.

Both sides are now three-shell towers, so the separation argument has to hold
column by column *at every height*.  It does, because the two towers occupy
the same macro-row `0` and the same three heights: only the macro-column
distinguishes them, and the hypothesis `2 ≤ delta` keeps the four column
addresses `{column - delta - 1, column - delta}` and `{column - 1, column}`
apart. -/
theorem criticalBoxCells3_disjoint_sub
    (scale : ℕ+) (column delta : ℤ) (hdelta : 2 ≤ delta) :
    Disjoint (criticalBoxCells3 scale (column - delta))
      (criticalBoxCells3 scale column) := by
  rw [Finset.disjoint_left]
  intro p hleft hright
  rw [mem_criticalBoxCells3_iff, inCriticalBox3_iff_coords] at hleft hright
  omega

/-- Exact covariance of the six-block critical region under a scale-aligned
*horizontal* translation.  The displacement `![delta, 0, 0]` moves neither the
macro-row nor the macro-height, so all three shells travel together. -/
theorem inCriticalBox3_translate_scale_iff
    (scale : ℕ+) (column delta : ℤ) (p : Geometry.Position 3) :
    InCriticalBox3 scale (column + delta)
        (Geometry.Position.translate
          (Blocks.scaleVector scale ![delta, 0, 0]) p) ↔
      InCriticalBox3 scale column p := by
  rw [inCriticalBox3_iff_coords, inCriticalBox3_iff_coords,
    Blocks.blockIndex_translate_scale]
  simp only [Geometry.Position.translate, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

/-- Every cell in the six-block critical region lies physically at or east of
the origin of its west macroblock column.  The bound is height-blind: it reads
only the macro-column, so all three shells satisfy it. -/
theorem physical_x_lower_of_inCriticalBox3
    (scale : ℕ+) (column : ℤ) {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    Blocks.scaleInt scale * (column - 1) ≤ p 0 := by
  rw [inCriticalBox3_iff_coords] at hp
  rcases hp.1 with hwest | heast
  · exact (Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
      (column - 1) hwest).1
  · have hright := (Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
      column heast).1
    have hcolumn : column - 1 ≤ column := by omega
    exact (Int.mul_le_mul_of_nonneg_left hcolumn
      (Blocks.scaleInt_pos scale).le).trans hright

/-- Desired side pattern on the two-tower orbit used by the first window.  The
real six-block region receives `color`; the west dummy tower receives the same
pattern pulled back from the real region by the pumping displacement. -/
def twoBoxDesired3 (scale : ℕ+) (column delta : ℤ)
    (color : Geometry.Position 3 → Bool) (p : Geometry.Position 3) : Bool :=
  if p ∈ criticalBoxCells3 scale column then color p
  else color (Geometry.Position.translate
    (Blocks.scaleVector scale ![delta, 0, 0]) p)

/-- Exact three-dimensional Figure-5 first-window descriptor: a southeast slab
patched at the six-block towers `P - c` and `P`.  Translating it by `c` yields
patches at `P` and `P + c`; no fourth tower is introduced. -/
def figure4WindowDescriptor3 (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) :
    Geometry.Window.FiniteOverride 3 :=
  Geometry.Window.FiniteOverride.ofRelativePatch
    (southeastBase3 (Blocks.scaleInt scale * cut) 0) 0
    (criticalBoxCells3 scale (column - delta) ∪
      criticalBoxCells3 scale column)
    (twoBoxDesired3 scale column delta color)

/-- On the real six-block region the descriptor shows exactly the separator
colour, at every one of the three shells. -/
@[simp]
theorem figure4WindowDescriptor3_at_criticalBox
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    (figure4WindowDescriptor3 scale cut column delta color).toWindow p =
      color p := by
  have hpCells : p ∈ criticalBoxCells3 scale column :=
    (mem_criticalBoxCells3_iff scale column p).mpr hp
  have hpRegion : p - 0 ∈
      criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column := by
    simpa only [sub_zero] using Finset.mem_union_right _ hpCells
  unfold figure4WindowDescriptor3
  rw [Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_mem
    _ _ _ _ hpRegion]
  simp [twoBoxDesired3, hpCells]

/-- On the west dummy tower the descriptor shows the colour of the
corresponding cell of the real tower.  Disjointness of the two towers is what
makes this unambiguous, and it is the six-block disjointness proved above. -/
@[simp]
theorem figure4WindowDescriptor3_at_westBox
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) (hdelta : 2 ≤ delta)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale (column - delta) p) :
    (figure4WindowDescriptor3 scale cut column delta color).toWindow p =
      color (Geometry.Position.translate
        (Blocks.scaleVector scale ![delta, 0, 0]) p) := by
  have hpWest : p ∈ criticalBoxCells3 scale (column - delta) :=
    (mem_criticalBoxCells3_iff scale (column - delta) p).mpr hp
  have hpNotCritical : p ∉ criticalBoxCells3 scale column :=
    Finset.disjoint_left.mp
      (criticalBoxCells3_disjoint_sub scale column delta hdelta) hpWest
  have hpRegion : p - 0 ∈
      criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column := by
    simpa only [sub_zero] using Finset.mem_union_left _ hpWest
  unfold figure4WindowDescriptor3
  rw [Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_mem
    _ _ _ _ hpRegion]
  simp [twoBoxDesired3, hpNotCritical]

/-- A positive face bond occupies the macroblock of its owner endpoint.

`Tile/Negative/DoubleWindow.lean:367` states this for a two-dimensional
assembly only; the body is dimension-agnostic, so re-proving it at dimension
three is accepted rather than duplicated API. -/
theorem occupiedBlock_cell_of_positiveBond3
    {PortState : Type*} (scale : ℕ+)
    {law : Model.InteractionLaw PortState}
    {assembly : ATAM.RawAssembly 3 PortState} {face : Geometry.Face 3}
    (hpositive : ATAM.PositiveBond law assembly face) :
    Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale face.cell) := by
  rcases ATAM.exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly _).mpr
  refine ⟨face.cell, (Blocks.mem_cells_iff scale _ _).mpr rfl, ?_⟩
  simp [Configuration.support, htile]

/-- A positive face bond also occupies the macroblock of its far endpoint.
The far endpoint may sit one macroblock away along **any** of the three axes,
including the new vertical one; nothing in the proof depends on which. -/
theorem occupiedBlock_neighbor_of_positiveBond3
    {PortState : Type*} (scale : ℕ+)
    {law : Model.InteractionLaw PortState}
    {assembly : ATAM.RawAssembly 3 PortState} {face : Geometry.Face 3}
    (hpositive : ATAM.PositiveBond law assembly face) :
    Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale face.neighbor) := by
  rcases ATAM.exists_neighbor_tile_of_positiveBond hpositive with
    ⟨tile, htile⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly _).mpr
  refine ⟨face.neighbor, (Blocks.mem_cells_iff scale _ _).mpr rfl, ?_⟩
  simp [Configuration.support, htile]

/-- In the real six-block region, a colour differing from the southeast base is
stored as an actual finite flip. -/
theorem figure4WindowDescriptor3_isOverride_at_criticalBox
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p)
    (hcolor : color p ≠
      southeastBase3 (Blocks.scaleInt scale * cut) 0 p) :
    (figure4WindowDescriptor3 scale cut column delta color).IsOverride p := by
  have hpCells : p ∈ criticalBoxCells3 scale column :=
    (mem_criticalBoxCells3_iff scale column p).mpr hp
  unfold figure4WindowDescriptor3
  apply (Geometry.Window.FiniteOverride.ofRelativePatch_isOverride_iff
    _ _ _ _ p).mpr
  constructor
  · simpa only [sub_zero] using Finset.mem_union_right _ hpCells
  · simpa [twoBoxDesired3, hpCells] using hcolor

/-- Every stored flip lies in one of the two declared six-block towers.  In
particular a flip can never be a stray shadow: the towers already contain all
three shells, so there is nothing outside them to flip. -/
theorem figure4WindowDescriptor3_override_boxes
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) {p : Geometry.Position 3}
    (hoverride :
      (figure4WindowDescriptor3 scale cut column delta color).IsOverride p) :
    InCriticalBox3 scale (column - delta) p ∨
      InCriticalBox3 scale column p := by
  have hregion :=
    (Geometry.Window.FiniteOverride.ofRelativePatch_isOverride_iff
      (southeastBase3 (Blocks.scaleInt scale * cut) 0) 0
      (criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column)
      (twoBoxDesired3 scale column delta color) p).mp (by
        simpa [figure4WindowDescriptor3] using hoverride)
  have hmembership : p ∈ criticalBoxCells3 scale (column - delta) ∪
      criticalBoxCells3 scale column := by
    simpa only [sub_zero] using hregion.1
  rcases Finset.mem_union.mp hmembership with hwest | heast
  · exact Or.inl ((mem_criticalBoxCells3_iff scale _ p).mp hwest)
  · exact Or.inr ((mem_criticalBoxCells3_iff scale _ p).mp heast)

/-- **The repair enlarges the patch only in `z`.**  Both towers occupy
macroblock row zero; at any other macro-ROW the finite descriptor is exactly
its southeast-slab base.

The hypothesis is deliberately a macro-row condition, `blockIndex scale p 1 ≠ 0`,
and the hook that discharges it is `InCriticalBox3.blockRow_eq_zero`.  It must
not be turned into a macro-height condition: the six-block region spans all
three heights on purpose, so an analogous statement with `blockIndex scale p 2`
in place of `blockIndex scale p 1` is simply false for `z = ±1`.  Keeping the
row/height distinction sharp here is what makes the three-dimensional window
inherit the planar boundary ledger of Figures 5--6. -/
theorem figure4WindowDescriptor3_eq_base_of_blockRow_ne_zero
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) {p : Geometry.Position 3}
    (hrow : Blocks.blockIndex scale p 1 ≠ 0) :
    (figure4WindowDescriptor3 scale cut column delta color).toWindow p =
      southeastBase3 (Blocks.scaleInt scale * cut) 0 p := by
  have hnotBox (boxColumn : ℤ) :
      p ∉ criticalBoxCells3 scale boxColumn := by
    intro hp
    exact hrow (InCriticalBox3.blockRow_eq_zero
      ((mem_criticalBoxCells3_iff scale boxColumn p).mp hp))
  unfold figure4WindowDescriptor3
  have hnotRegion : p - 0 ∉
      criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column := by
    simpa only [sub_zero, Finset.mem_union, not_or] using
      And.intro (hnotBox (column - delta)) (hnotBox column)
  simpa only [sub_zero] using
    Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_not_mem
      (southeastBase3 (Blocks.scaleInt scale * cut) 0) 0
      (criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column)
      (twoBoxDesired3 scale column delta color) hnotRegion

/-! ## D. Prefix geometry and the region eliminators

`Tile/Negative/Elimination.lean` bridges the exact target envelope of
`Tile/Witness/T18/Envelope.lean` to `Blocks.MapsCleanlyTo`, but it is hardwired
to `Geometry.Position 2` — its clean hypothesis is stated at
`Blocks.SliceEmbedding.sameDimension 2` — so it cannot be instantiated at a
three-dimensional simulator.  The three emptiness results that the double
window actually consumes are therefore rebuilt here.

The rebuild is the *cheapest* part of the three-dimensional port, and the
reason is worth recording.  The envelope lemmas
`Shape.PreFlagpole.no_target_neighbor_interiorMoat`, `…_farEast` and
`…_farSouth` are statements about the two-dimensional target only, and the
three-dimensional eliminator
`ThreeD.Clean.not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace`
already quantifies over the whole macroblock column above and below a planar
address.  Composing them gives emptiness for **every** macro-height at once:
the decoded `z = 0` block, both clean-legal shadows `z = ±1`, and the remote
heights `|z| ≥ 2`.  Not a single extra `z`-case appears below.

Accordingly each eliminator is stated for an arbitrary macroblock `b` with
hypotheses on `b 0` and `b 1` only.  Its height `b 2` is unconstrained, and
that is the whole point: an emptiness theorem that mentioned `b 2` would leave
the shadows alive and would be the three-dimensional form of the page-20 gap.
-/

section Eliminators

variable {scale : ℕ+} {SimulatorTile : Type*}
  {simulator : Configuration (Geometry.Position 3) SimulatorTile}

/-- The horizontal projection of a three-dimensional macroblock, in the
Cartesian notation used by the target envelope.  A pure change of notation,
isolated so that the eliminators below read as planar statements.  It is public
because `ThreeD/PathReplay.lean` needs the same normal form at a macroblock
address; keeping it private there forced a duplicate proof. -/
theorem plane2In3_project_eq_point (b : Geometry.Position 3) :
    Blocks.SliceEmbedding.plane2In3.project b = point (b 0) (b 1) := by
  ext i
  fin_cases i <;> simp

/-- E1 in three dimensions: every simulator macroblock over the one-row-high
central moat is empty, at every macro-height.

The planar footprint is the same as in the two-dimensional argument — one clear
column of margin on each side, `2 ≤ x ≤ repeats - 1`, and macro-rows `-1, 0, 1`
— but the conclusion now deletes an entire vertical column of macroblocks. -/
theorem figure4InteriorMoat3_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape))
    {b : Geometry.Position 3}
    (hwest : 2 ≤ b 0) (heast : b 0 ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ b 1) (htop : b 1 ≤ 1) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace hclean
    (c := point (b 0) (b 1)) ?_ ?_ (plane2In3_project_eq_point b)
  · intro horigin
    have hcoordinates := point_eq_origin.mp horigin
    omega
  · exact hshape.no_target_neighbor_interiorMoat hwest heast hbottom htop

/-- E5/E6 in three dimensions: two macro-columns beyond the possible
finger/keystone column every simulator macroblock is empty, at every
macro-height.  This is the fact that kills the forward pumped copy of the
replay region, including its `z = ±1` shadows. -/
theorem figure4FarEast3_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape))
    {b : Geometry.Position 3} (heast : (repeats : ℤ) + 3 ≤ b 0) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace hclean
    (c := point (b 0) (b 1)) ?_ ?_ (plane2In3_project_eq_point b)
  · intro horigin
    have hcoordinates := point_eq_origin.mp horigin
    omega
  · exact hshape.no_target_neighbor_farEast heast

/-- Southern half of E7 in three dimensions: five macro-rows below the lower
arm lane, outside the seed column, every macroblock is empty at every
macro-height. -/
theorem figure4FarSouth3_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape))
    {b : Geometry.Position 3} (hx : b 0 ≠ 0) (hsouth : b 1 ≤ -5) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace hclean
    (c := point (b 0) (b 1)) ?_ ?_ (plane2In3_project_eq_point b)
  · intro horigin
    exact hx (point_eq_origin.mp horigin).1
  · exact hshape.no_target_neighbor_farSouth hsouth

/-! ### Reconciling the three-shell flagpole column with the drawn one

`InFlagpoleColumn3` and `FlagpoleColumnOccupied3` quantify over all three
clean-legal macro-heights because they live in an assembly-generic file, where
the height of an occupied block is unknown.  On the clean pre-flagpole chain
that generality is inert: the two shadows are empty, so condition (2) says the
same thing at one shell as at three.  The two lemmas below record that, so the
three-shell form is never mistaken for a repair of a shadow bypass. -/

/-- **The flagpole column has no off-slice occupancy.**

`criticalEnvelope` caps the macro-column of every occupied pre-flagpole target
cell at `repeats + 1`; `flaggedEnvelope` extends it by exactly the flagpole and
flag cells `point (repeats+2) 0` and `point (repeats+3) 0`, which appear only
after the critical event.  So the flagpole address is unrepresented here, while
a macroblock at nonzero macro-height over it would, by no-diagonal-fuzz, force
its own horizontal projection to be represented.

This is a fact about the **repaired** simulator-L1 clean predicate.  The
printed clean-map condition zeroes the third coordinate, under which the shadow
would read as one face from the keystone and this lemma would fail.

No macro-row hypothesis is taken, and none is available to take: every disjunct
of `criticalEnvelope` caps the macro-column at `repeats + 1` whatever the row,
so the whole off-slice column `x = repeats + 2` is empty, not just its row-zero
part. -/
theorem not_occupiedBlock_flagpoleShadow_of_preFlagpole {shape : Shape}
    {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape))
    {b : Geometry.Position 3}
    (hcolumn : b 0 = (repeats : ℤ) + 2) (hoff : b 2 ≠ 0) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  intro hoccupied
  have hmem :=
    project_mem_support_of_occupiedBlock_offSlice hclean hoff hoccupied
  rw [plane2In3_project_eq_point b] at hmem
  have henv := hshape.support_subset_criticalEnvelope hmem
  have hx : (point (b 0) (b 1) : Geometry.Position 2) 0 = b 0 := by simp [point]
  rcases henv with horigin | ⟨hzero, -, -⟩ | ⟨-, heast, -⟩ | ⟨hkey, -, -⟩
  · have := congrArg (fun q => q 0) horigin
    simp [point] at this
    omega
  · rw [hx] at hzero; omega
  · rw [hx] at heast; omega
  · rw [hx] at hkey; omega

/-- Condition (2) has the same content at one shell as at three, on the clean
pre-flagpole chain.  The three-shell form is an interface convenience, not a
strengthening. -/
theorem flagpoleColumnOccupied3_iff_planar_of_preFlagpole {shape : Shape}
    {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape)) :
    FlagpoleColumnOccupied3 scale ((repeats : ℤ) + 1) simulator ↔
      Blocks.OccupiedBlock scale simulator ![(repeats : ℤ) + 2, 0, 0] := by
  -- `FlagpoleColumnOccupied3` unfolds to the block `![column + 1, 0, z]`, which
  -- at `column = repeats + 1` is `![repeats + 1 + 1, 0, z]`; that is not
  -- syntactically the `![repeats + 2, 0, z]` of the statement.
  have harith : (repeats : ℤ) + 1 + 1 = (repeats : ℤ) + 2 := by ring
  constructor
  · rintro ⟨z, -, -, hoccupied⟩
    rw [harith] at hoccupied
    by_cases hz : z = 0
    · subst hz
      exact hoccupied
    · exact absurd hoccupied
        (not_occupiedBlock_flagpoleShadow_of_preFlagpole hshape hclean
          (by simp) (by simpa using hz))
  · intro hoccupied
    refine ⟨0, by omega, by omega, ?_⟩
    rw [harith]
    exact hoccupied

end Eliminators

/-- Macro-column range of the complete three-dimensional replay region: it
occupies the keystone macro-column, its western neighbour, and the flagpole
macro-column, and nothing else.

Together with `InCriticalReplayRegion3.blockRow_bounds` this is all the planar
information the two pumping lemmas below need — the macro-height never enters,
which is why the pumped copies of all three shells die in one application. -/
theorem blockColumn_bounds_of_inCriticalReplayRegion3
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale column p) :
    column - 1 ≤ Blocks.blockIndex scale p 0 ∧
      Blocks.blockIndex scale p 0 ≤ column + 1 := by
  rcases hp with hcollar | hflagpole
  · rw [inCriticalCollar3_iff_coords] at hcollar
    omega
  · rw [inFlagpoleColumn3_iff_coords] at hflagpole
    omega

/-- All source facts needed by the three-dimensional Figure-5 boundary ledger.
Each field is semantic or arithmetic; the empty regions and the separator are
derived below rather than drawn.

The three-dimensional content sits in exactly two fields.  `clean` is stated at
`Blocks.SliceEmbedding.plane2In3`, which is what makes the height of every
occupied macroblock derivable instead of assumed.  `notCritical` negates
`CriticalEvent3`, the **repaired** event: its condition (1) ranges over the
six-block region and its condition (2) over all three shells of the flagpole
column, so assuming its failure is a strictly stronger hypothesis than
assuming the failure of the planar event drawn on page 20.  No flatness,
planarity, or macro-height field appears, and none may be added. -/
structure Figure4PrefixGeometry3 {PortState : Type*}
    (scale : ℕ+) (repeats : ℕ) (cut delta : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly 3 PortState) (shape : Shape) : Prop where
  preFlagpole : shape.PreFlagpole repeats
  clean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
    assembly (shapeAssembly shape)
  notCritical : ¬CriticalEvent3 scale ((repeats : ℤ) + 1) law assembly
  cut_west : 3 ≤ cut
  cut_east : cut + delta ≤ (repeats : ℤ) - 2
  gap : 3 ≤ delta

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- The six-block component separator is derived from minimality; it is not an
extra geometric assumption.  Its colouring is total on `Geometry.Position 3`,
so it adjudicates the `z = ±1` shadows of the keystone column exactly as it
adjudicates the drawn plane. -/
noncomputable def separator
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    BoxSeparator3 scale ((repeats : ℤ) + 1) law assembly :=
  Classical.choice (exists_boxSeparator3_of_not_boxPortCritical3 scale
    ((repeats : ℤ) + 1) law assembly
    (fun hcritical => context.notCritical (Or.inl hcritical)))

/-- E1, recovered uniformly from the exact target envelope.  Every height is
covered by the single application; see the section preamble. -/
theorem interiorMoat_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3}
    (hwest : 2 ≤ b 0) (heast : b 0 ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ b 1) (htop : b 1 ≤ 1) :
    ¬Blocks.OccupiedBlock scale assembly b :=
  figure4InteriorMoat3_empty context.preFlagpole context.clean
    hwest heast hbottom htop

/-- E4 in three dimensions: the prospective flagpole macro-column is empty
before the first critical event — **all three of its shells at once**, and in
fact at every macro-height whatsoever.

The route is `Confinement.flagpoleColumnOccupied3_of_occupiedBlock`: an
occupied macroblock over the flagpole address is turned into an instance of
condition (2) at whichever legal height it happens to sit, and cleanliness
supplies that height.  The three-shell form is needed because that seam is
assembly-generic and cannot know the height; it is *not* needed to close a
shadow bypass, since in this clean pre-flagpole setting the two shadows are
provably empty — see `not_occupiedBlock_flagpoleShadow_of_preFlagpole` above,
and the discussion at `InFlagpoleColumn3`. -/
theorem flagpole_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3}
    (hcolumn : b 0 = (repeats : ℤ) + 2) (hrow : b 1 = 0) :
    ¬Blocks.OccupiedBlock scale assembly b := by
  intro hoccupied
  refine context.notCritical (Or.inr ?_)
  exact flagpoleColumnOccupied3_of_occupiedBlock context.clean hoccupied
    (by omega) hrow

/-- E6: all macroblocks at least two macro-columns east of the critical column
are clean-forbidden, at every macro-height. -/
theorem farEast_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3} (heast : (repeats : ℤ) + 3 ≤ b 0) :
    ¬Blocks.OccupiedBlock scale assembly b :=
  figure4FarEast3_empty context.preFlagpole context.clean heast

/-- Southern half of E7 in the sampled positive-`x` range, at every
macro-height. -/
theorem farSouth_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3} (hx : b 0 ≠ 0) (hsouth : b 1 ≤ -5) :
    ¬Blocks.OccupiedBlock scale assembly b :=
  figure4FarSouth3_empty context.preFlagpole context.clean hx hsouth

/-- Arithmetic consequence of the two cut constraints: the sampled cut is
itself well inside the arm. -/
theorem cut_le_repeats_sub_two
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    cut ≤ (repeats : ℤ) - 2 := by
  have := context.cut_east
  have := context.gap
  omega

/-- The west copy of the six-block region is only a patch template.  All six of
its macroblocks lie in the proved empty moat: the two macro-columns are inside
the moat's `x` range, the macro-row is `0`, and the three heights are deleted
together because the moat eliminator does not read the height at all. -/
theorem westDummyBox_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale ((repeats : ℤ) + 1 - delta) p) :
    ¬Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale p) := by
  have hcutWest := context.cut_west
  have hcutEast := context.cut_east
  have hgap := context.gap
  rw [inCriticalBox3_iff_coords] at hp
  apply context.interiorMoat_empty <;> omega

/-- The east copy introduced by translating the first descriptor is empty by
the far-east envelope, again for all six of its macroblocks. -/
theorem eastDummyBox_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale ((repeats : ℤ) + 1 + delta) p) :
    ¬Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale p) := by
  have hgap := context.gap
  rw [inCriticalBox3_iff_coords] at hp
  apply context.farEast_empty
  omega

/-- E8: translating any first-event cell forward by the pumping displacement
lands in the proved far-east empty region.  The event region includes both
port rows, the flagpole block, and — new in three dimensions — every `z = ±1`
shadow of all of them; the single far-east application covers them all because
it never reads the height. -/
theorem forwardReplayRegion_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    ¬Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale (Geometry.Position.translate
        (Blocks.scaleVector scale ![delta, 0, 0]) p)) := by
  have hgap := context.gap
  have hcolumn := blockColumn_bounds_of_inCriticalReplayRegion3 hp
  rw [Blocks.blockIndex_translate_scale]
  apply context.farEast_empty
  simp only [Geometry.Position.translate, Pi.add_apply, Matrix.cons_val_zero]
  omega

/-- E9: translating any first-event cell backward by the pumping displacement
lands in the proved central empty moat.  As in E8 the argument is entirely
planar: the macro-column bound and the macro-row bound of the replay region are
enough, and all three shells are deleted by one application. -/
theorem backwardReplayRegion_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    ¬Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale (Movies.normalizePosition
        (Blocks.scaleVector scale ![delta, 0, 0]) p)) := by
  have hcutWest := context.cut_west
  have hcutEast := context.cut_east
  have hgap := context.gap
  have hcolumn := blockColumn_bounds_of_inCriticalReplayRegion3 hp
  have hrow := hp.blockRow_bounds
  unfold Movies.normalizePosition
  rw [Blocks.blockIndex_translate_neg_scale]
  apply context.interiorMoat_empty <;>
    simp only [Geometry.Position.translate, Pi.add_apply, Pi.neg_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    omega

/-- Cell-level form of E8, as consumed by the one-tile replay freshness
obligation. -/
theorem forwardReplayRegion_vacant
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    Configuration.Vacant assembly (Geometry.Position.translate
      (Blocks.scaleVector scale ![delta, 0, 0]) p) :=
  Blocks.vacant_of_not_occupiedBlock (context.forwardReplayRegion_empty hp)

/-- Cell-level form of E9. -/
theorem backwardReplayRegion_vacant
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalReplayRegion3 scale ((repeats : ℤ) + 1) p) :
    Configuration.Vacant assembly (Movies.normalizePosition
      (Blocks.scaleVector scale ![delta, 0, 0]) p) :=
  Blocks.vacant_of_not_occupiedBlock (context.backwardReplayRegion_empty hp)

end Figure4PrefixGeometry3

end ThreeD
end Negative
end Tile
