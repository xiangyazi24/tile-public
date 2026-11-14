/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.Geometry.Planar.CycleParity
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F14: planar toolkit (ANSWER-d6/d7 §1.2 (G), (LS), (LS-half), (SR); §2 (LP))

All curves of the paper (record prefixes, seed cells, attachment edges, half-edges, segments of
the half-integer line `l`) are closed walks on the **doubled lattice**: a tile cell `p` sits at
`dbl p = (2 p₀, 2 p₁)`, the midpoint of the lattice edge `p q` at `midP p q = p + q`, and a
segment of `l` (doubled abscissa odd) between two glue midpoints is a vertical run of unit steps.
A lattice edge `v → v⁺` is the two unit steps `dbl v → midP v v⁺ → dbl v⁺`; a half-edge is one of
them.  So a "simple closed curve" of the paper is a `ClosedWalk` with `IsSimple`.

The one parity lemma is GEO1 (`Tile.Geometry.Planar.closedWalk_parity`, port of batch1) with GEO2
(`simpleCycle_sideParity`).  The side of an off-curve point `z` is its parity
`w.vertexParity z ∈ ZMod 2`; parity `0` is the unbounded side (exterior zero).

* (G)  `side_eq_of_adjacent`, `side_eq_along`: tiles joined by lattice edges whose doubled cells and
  midpoints are off the curve are on the same side (a lattice path can only cross the curve where
  a midpoint of one of its edges is on the curve).
* (LS), (LS-half) `side_of_turn`: at a vertex `z` of a simple closed walk entered from `u` and left
  towards `b`, the edge to an off-curve neighbour `m` is on the right side (same parity as the
  right cell of `z → b`) iff `m` makes a right turn: `tauP (u - z) (b - z) < tauP (u - z) (m - z)`.
  In doubled coordinates `u - z = v⁻ - v`, `b - z = v⁺ - v`, `m - z = x - v`, and `tauP` is the
  frozen `tauIndex` (`tauIndex_eq_tauP`).  (LS-half) is the same statement: the curve need only
  reach the midpoint `b` of `v v⁺`.
  `vertexParity_eq_leftCell` identifies the side of the edge with that of its off-curve midpoint.
* (SR)  `sr_east`, `sr_west`: a horizontal step whose open south ray avoids the curve has its south
  cell on the exterior (parity 0) and its north cell inside (parity 1).
* (LP)  `parity_eq_zero_of_above`, `side_eq_zero_of_high`: if every vertex of the curve is at
  doubled height `≤ 2h - 2` (height `≤ h - 1`), every tile at height `≥ h` has parity 0.

Consumers (ANSWER §16): F16 (Claim U, Lemmas T, S), F11 (VIS).
-/

namespace MW17.Planar

open Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk

/-! ## Doubled coordinates and the turn index -/

/-- The doubled-lattice point of a tile cell. -/
def dbl (p : MW17.Pos) : Point := (2 * p 0, 2 * p 1)

/-- The doubled-lattice point of the midpoint of the lattice edge `p q`. -/
def midP (p q : MW17.Pos) : Point := (p 0 + q 0, p 1 + q 1)

theorem unitStep_dbl_midP {p q : MW17.Pos} (h : UnitStep (Point.ofPosition p) (Point.ofPosition q)) :
    UnitStep (dbl p) (midP p q) ∧ UnitStep (midP p q) (dbl q) := by
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd, dbl, midP] at h ⊢
  omega

/-- Clockwise quarter turn on points, `(x, y) ↦ (y, -x)` (frozen `rho`). -/
def rhoP (v : Point) : Point := (v.2, -v.1)

/-- Index of `x` in `τ = (ρu, ρ²u, ρ³u)` (`1, 2, 3`), `0` if absent (frozen `tauIndex`). -/
def tauP (u x : Point) : ℕ :=
  if x = rhoP u then 1 else if x = rhoP (rhoP u) then 2 else if x = rhoP (rhoP (rhoP u)) then 3
    else 0

theorem ofPosition_rho (v : MW17.Pos) : Point.ofPosition (MW17.rho v) = rhoP (Point.ofPosition v) := by
  simp [MW17.rho, rhoP, Point.ofPosition]

theorem tauIndex_eq_tauP (u x : MW17.Pos) :
    MW17.tauIndex u x = tauP (Point.ofPosition u) (Point.ofPosition x) := by
  have key : ∀ a b : MW17.Pos, a = b ↔ Point.ofPosition a = Point.ofPosition b :=
    fun a b => ⟨fun h => h ▸ rfl, fun h => Point.ofPosition_injective h⟩
  simp only [MW17.tauIndex, tauP, key x, ofPosition_rho]

/-! ## Translation of closed walks -/

theorem unitStep_add {p q : Point} (h : UnitStep p q) (t : Point) : UnitStep (p + t) (q + t) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨t1, t2⟩ := t
  simp only [UnitStep, Prod.mk_add_mk] at h ⊢
  omega

/-- The walk translated by `t`. -/
def shift (w : ClosedWalk) (t : Point) : ClosedWalk where
  length := w.length
  vertex j := w.vertex j + t
  step i hi := unitStep_add (w.step i hi) t
  closed := by
    show w.vertex w.length + t = w.vertex 0 + t
    rw [w.closed]

theorem rayCross_add (c : Cell) (p q t : Point) :
    RayCross c (p + t) (q + t) ↔ RayCross (c - t) p q := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨t1, t2⟩ := t
  simp only [RayCross, Prod.mk_add_mk, Prod.mk_sub_mk]
  constructor <;> intro h <;> omega

theorem parity_shift (w : ClosedWalk) (t : Point) (c : Cell) :
    (shift w t).parity c = w.parity (c - t) := by
  unfold ClosedWalk.parity ClosedWalk.crossingCount
  congr 2
  apply Finset.filter_congr
  intro j _
  exact rayCross_add c _ _ t

theorem isSimple_shift {w : ClosedWalk} (hs : w.IsSimple) (t : Point) : (shift w t).IsSimple :=
  ⟨hs.1, fun i hi j hj h => hs.2 i hi j hj (add_right_cancel h)⟩

theorem leftCell_add (p q t : Point) : leftCell (p + t) (q + t) = leftCell p q + t := by
  unfold leftCell
  simp only [Prod.fst_add, Prod.snd_add, add_left_inj]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem rightCell_add (p q t : Point) : rightCell (p + t) (q + t) = rightCell p q + t := by
  unfold rightCell
  simp only [Prod.fst_add, Prod.snd_add, add_left_inj]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

/-! ## Multiplicities at a vertex of a simple cycle -/

open Classical in
theorem cast_mult_eq_ind (w : ClosedWalk) (hs : w.IsSimple) (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = ind (w.OnWalk e) := by
  unfold ind
  split_ifs with h
  · exact (w.cast_multiplicity_eq_one_iff hs e).mpr h
  · have h' : (w.multiplicity e : ZMod 2) ≠ 1 := fun h'' =>
      h ((w.cast_multiplicity_eq_one_iff hs e).mp h'')
    generalize (w.multiplicity e : ZMod 2) = x at h' ⊢
    revert x
    decide

theorem cast_mult_at (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (e : UnitEdge) (he : e.base = w.vertex (i + 1) ∨ e.tip = w.vertex (i + 1)) :
    (w.multiplicity e : ZMod 2) =
      ind (e.Traverses (w.vertex i) (w.vertex (i + 1)) ∨
        e.Traverses (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) := by
  classical
  rw [cast_mult_eq_ind w hs e]
  apply ind_congr
  constructor
  · exact hs.incident hi e he
  · rintro (h | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨i + 1, hi, h⟩

theorem unitStep_to_zero {p : Point} (h : UnitStep p (0, 0)) :
    p = (-1, 0) ∨ p = (1, 0) ∨ p = (0, -1) ∨ p = (0, 1) := by
  obtain ⟨a, b⟩ := p
  simp only [UnitStep, Prod.mk.injEq] at h ⊢
  omega

theorem unitStep_from_zero {q : Point} (h : UnitStep (0, 0) q) :
    q = (1, 0) ∨ q = (-1, 0) ∨ q = (0, 1) ∨ q = (0, -1) := by
  obtain ⟨a, b⟩ := q
  simp only [UnitStep, Prod.mk.injEq] at h ⊢
  omega

/-! ## (LS), (LS-half) -/

/-- (LS) at a vertex placed at the origin. -/
theorem side_of_turn_zero (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (hz : w.vertex (i + 1) = (0, 0)) {m : Point} (hm : UnitStep (0, 0) m)
    (hmu : m ≠ w.vertex i) (hmb : m ≠ w.vertex (i + 1 + 1)) :
    w.parity (leftCell (0, 0) m) = w.parity (rightCell (0, 0) (w.vertex (i + 1 + 1))) ↔
      tauP (w.vertex i) (w.vertex (i + 1 + 1)) < tauP (w.vertex i) m := by
  have hu := w.step i (by omega)
  have hb := w.step (i + 1) hi
  have hub := hs.no_backtrack hi
  have r1 := w.parity_north (-1, -1)
  have r2 := w.parity_north (0, -1)
  have r3 := w.parity_east (-1, -1)
  have r4 := w.parity_east (-1, 0)
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r1
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r2
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r3
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r4
  rw [hz] at r1 r2 r3 r4 hu hb
  generalize w.vertex i = u at *
  generalize w.vertex (i + 1 + 1) = b at *
  rcases unitStep_to_zero hu with rfl | rfl | rfl | rfl <;>
  rcases unitStep_from_zero hb with rfl | rfl | rfl | rfl <;>
  rcases unitStep_from_zero hm with rfl | rfl | rfl | rfl <;>
  first
    | exact absurd rfl hub
    | exact absurd rfl hmu
    | exact absurd rfl hmb
    | (revert r1 r2 r3 r4
       simp only [Cell.north, Cell.east, Cell.northEdge, Cell.eastEdge]
       norm_num [leftCell, rightCell, tauP, rhoP, ind, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip] <;>
       (generalize w.parity (-1, -1) = A
        generalize w.parity (0, -1) = B
        generalize w.parity (-1, 0) = C
        generalize w.parity (0, 0) = D
        revert A B C D
        decide))

/-- **(LS), (LS-half).**  At the vertex `z = w.vertex (i+1)` of a simple closed walk, entered
from `u = w.vertex i` and left towards `b = w.vertex (i+2)`, a neighbour `m ∉ {u, b}` of `z` lies on
the right side of the walk (the parity of the right cell of `z → b`) iff it makes a right turn. -/
theorem side_of_turn (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    {m : Point} (hm : UnitStep (w.vertex (i + 1)) m)
    (hmu : m ≠ w.vertex i) (hmb : m ≠ w.vertex (i + 1 + 1)) :
    w.parity (leftCell (w.vertex (i + 1)) m) =
        w.parity (rightCell (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) ↔
      tauP (w.vertex i - w.vertex (i + 1)) (w.vertex (i + 1 + 1) - w.vertex (i + 1)) <
        tauP (w.vertex i - w.vertex (i + 1)) (m - w.vertex (i + 1)) := by
  set z := w.vertex (i + 1) with hzdef
  have hz' : (shift w (-z)).vertex (i + 1) = (0, 0) := by
    show w.vertex (i + 1) + -z = (0, 0)
    rw [← hzdef, add_neg_cancel]
    rfl
  have hm' : UnitStep (0, 0) (m + -z) := by
    have := unitStep_add hm (-z)
    rwa [add_neg_cancel] at this
  have key := side_of_turn_zero (shift w (-z)) (isSimple_shift hs (-z)) hi hz' hm'
    (fun h => hmu (add_right_cancel h)) (fun h => hmb (add_right_cancel h))
  have h0z : ((0, 0) : Point) + z = z := zero_add z
  have eL : leftCell (0, 0) (m + -z) - -z = leftCell z m := by
    have := leftCell_add (0, 0) (m + -z) z
    rw [h0z, neg_add_cancel_right] at this
    rw [sub_neg_eq_add, ← this]
  have eR : rightCell (0, 0) (w.vertex (i + 1 + 1) + -z) - -z =
      rightCell z (w.vertex (i + 1 + 1)) := by
    have := rightCell_add (0, 0) (w.vertex (i + 1 + 1) + -z) z
    rw [h0z, neg_add_cancel_right] at this
    rw [sub_neg_eq_add, ← this]
  rw [parity_shift, parity_shift] at key
  change w.parity (leftCell (0, 0) (m + -z) - -z) =
      w.parity (rightCell (0, 0) (w.vertex (i + 1 + 1) + -z) - -z) ↔
    tauP (w.vertex i + -z) (w.vertex (i + 1 + 1) + -z) < tauP (w.vertex i + -z) (m + -z) at key
  rw [eL, eR] at key
  simpa only [sub_eq_add_neg] using key

/-! ## Off-curve points and edges -/

/-- The four dual cells at an off-walk point all have its vertex parity. -/
theorem parity_eq_vertexParity_of_corner (w : ClosedWalk) {m : Point} (hm : ¬ w.Visits m)
    {c : Cell} (h1 : c.1 = m.1 - 1 ∨ c.1 = m.1) (h2 : c.2 = m.2 - 1 ∨ c.2 = m.2) :
    w.parity c = w.vertexParity m := by
  obtain ⟨a, b⟩ := m
  obtain ⟨c1, c2⟩ := c
  simp only at h1 h2
  have hm' : ¬ w.Visits ((a - 1) + 1, (b - 1) + 1) := by simpa using hm
  obtain ⟨e1, e2, e3⟩ := w.parity_around_of_not_visits (a - 1) (b - 1) hm'
  simp only [sub_add_cancel] at e1 e2 e3
  unfold ClosedWalk.vertexParity
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact e1
  · exact e3
  · exact e2
  · rfl

theorem leftCell_corner {z m : Point} (h : UnitStep z m) :
    ((leftCell z m).1 = m.1 - 1 ∨ (leftCell z m).1 = m.1) ∧
      ((leftCell z m).2 = m.2 - 1 ∨ (leftCell z m).2 = m.2) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨a, b⟩ := m
  simp only [UnitStep] at h
  unfold leftCell
  split_ifs <;> simp only <;> omega

/-- The side of the edge `z → m` (its left cell) is the side of its off-walk end `m`. -/
theorem vertexParity_eq_leftCell (w : ClosedWalk) {z m : Point} (h : UnitStep z m)
    (hm : ¬ w.Visits m) : w.vertexParity m = w.parity (leftCell z m) :=
  (parity_eq_vertexParity_of_corner w hm (leftCell_corner h).1 (leftCell_corner h).2).symm

/-! ## (G) -/

/-- **(G)** Adjacent tiles whose doubled cells and edge midpoint are off the walk are on the
same side. -/
theorem side_eq_of_adjacent (w : ClosedWalk) {p q : MW17.Pos}
    (h : UnitStep (Point.ofPosition p) (Point.ofPosition q)) (hp : ¬ w.Visits (dbl p))
    (hpq : ¬ w.Visits (midP p q)) (hq : ¬ w.Visits (dbl q)) :
    w.vertexParity (dbl p) = w.vertexParity (dbl q) :=
  (w.vertexParity_eq_of_unitStep (unitStep_dbl_midP h).1 hp hpq).trans
    (w.vertexParity_eq_of_unitStep (unitStep_dbl_midP h).2 hpq hq)

/-- **(G)** along a lattice path `f 0, …, f n` avoiding the walk. -/
theorem side_eq_along (w : ClosedWalk) (f : ℕ → MW17.Pos) (n : ℕ)
    (hstep : ∀ j < n, UnitStep (Point.ofPosition (f j)) (Point.ofPosition (f (j + 1))))
    (hcell : ∀ j ≤ n, ¬ w.Visits (dbl (f j)))
    (hmid : ∀ j < n, ¬ w.Visits (midP (f j) (f (j + 1)))) :
    w.vertexParity (dbl (f n)) = w.vertexParity (dbl (f 0)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [← ih (fun j hj => hstep j (by omega)) (fun j hj => hcell j (by omega))
      (fun j hj => hmid j (by omega))]
    exact (side_eq_of_adjacent w (hstep k (by omega)) (hcell k (by omega)) (hmid k (by omega))
      (hcell (k + 1) le_rfl)).symm

/-! ## (SR) -/

/-- A dual cell whose downward ray, on one of its two bounding columns, meets no vertex of the
walk has parity `0`. -/
theorem parity_eq_zero_of_ray (w : ClosedWalk) (c : Cell) (x : ℤ) (hx : x = c.1 ∨ x = c.1 + 1)
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = x → c.2 < (w.vertex j).2) : w.parity c = 0 := by
  have h0 : w.crossingCount c = 0 := by
    unfold ClosedWalk.crossingCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hc
    have hj' := Finset.mem_range.mp hj
    obtain ⟨hy, hle, hxs⟩ := hc
    have a1 := hray j hj'.le
    have a2 := hray (j + 1) hj'
    rcases hx with rfl | rfl <;> rcases hxs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (a1 h1) (by omega)
    · exact absurd (a2 h2) (by omega)
    · exact absurd (a2 h2) (by omega)
    · exact absurd (a1 h1) (by omega)
  unfold ClosedWalk.parity
  rw [h0, Nat.cast_zero]

/-- **(SR), eastward step.**  If the open south ray below the end `b` of an eastward step
`a → b` meets no vertex of the walk, the right (south) cell is exterior (parity 0) and, for a
simple walk, the left cell has parity 1. -/
theorem sr_east (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i < w.length)
    (hE : w.vertex (i + 1) = ((w.vertex i).1 + 1, (w.vertex i).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i + 1)).1 →
      (w.vertex (i + 1)).2 ≤ (w.vertex j).2) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 0 ∧
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 1 := by
  have hr : w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 0 := by
    have hc : rightCell (w.vertex i) (w.vertex (i + 1)) = ((w.vertex i).1, (w.vertex i).2 - 1) := by
      rw [hE]; exact rightCell_east _ _
    rw [hc]
    refine parity_eq_zero_of_ray w _ ((w.vertex i).1 + 1) (Or.inr rfl) fun j hj hjx => ?_
    have := hray j hj (by rw [hjx, hE])
    rw [hE] at this
    simp only at this ⊢
    omega
  refine ⟨hr, ?_⟩
  have h2 := hs.rightCell_parity hi
  rw [hr] at h2
  generalize w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = x at h2 ⊢
  revert x
  decide

/-- **(SR), westward step.**  Mirror image: the left (south) cell is exterior, the right cell
has parity 1. -/
theorem sr_west (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i < w.length)
    (hW : w.vertex (i + 1) = ((w.vertex i).1 - 1, (w.vertex i).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i + 1)).1 →
      (w.vertex (i + 1)).2 ≤ (w.vertex j).2) :
    w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 0 ∧
      w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 1 := by
  have hl : w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 0 := by
    have hc : leftCell (w.vertex i) (w.vertex (i + 1)) =
        ((w.vertex i).1 - 1, (w.vertex i).2 - 1) := by
      rw [hW]; exact leftCell_west _ _
    rw [hc]
    refine parity_eq_zero_of_ray w _ ((w.vertex i).1 - 1) (Or.inl rfl) fun j hj hjx => ?_
    have := hray j hj (by rw [hjx, hW])
    rw [hW] at this
    simp only at this ⊢
    omega
  refine ⟨hl, ?_⟩
  rw [hs.rightCell_parity hi, hl]
  decide

/-! ## (LP) -/

/-- **(LP)** A dual cell at or above the top of the walk has parity `0`. -/
theorem parity_eq_zero_of_above (w : ClosedWalk) {H : ℤ}
    (hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ H) (c : Cell) (hc : H ≤ c.2) : w.parity c = 0 := by
  obtain ⟨b, hb⟩ := w.exists_box
  refine w.parity_eq_zero_of_cellOutside (b := ⟨b.xmin, b.xmax, b.ymin, H⟩) ?_ ?_
  · intro j hj
    obtain ⟨h1, h2, h3, _⟩ := hb j hj
    exact ⟨h1, h2, h3, hlow j hj⟩
  · right; right; right
    exact hc

/-- **(LP)** in tile terms: if every vertex of the walk is at doubled height `≤ 2h - 2` (height
`≤ h - 1`), every tile at height `≥ h` is on the exterior side (parity 0). -/
theorem side_eq_zero_of_high (w : ClosedWalk) (h : ℤ)
    (hlow : ∀ j ≤ w.length, (w.vertex j).2 ≤ 2 * h - 2) (p : MW17.Pos) (hp : h ≤ p 1) :
    w.vertexParity (dbl p) = 0 :=
  parity_eq_zero_of_above w hlow _ (by simp only [dbl]; omega)

end MW17.Planar
