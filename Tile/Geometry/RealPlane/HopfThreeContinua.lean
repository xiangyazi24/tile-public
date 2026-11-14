/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.OpenPolygonalArc
import Tile.External.Schoenflies.JordanClosed

/-!
# The three-continua separation argument

The zero-height case is an intermediate value argument on a horizontal line.
The positive-height case requires the polygonal Jordan separator; it is not
asserted until that separator and its side labels have been constructed.
-/

namespace Tile.Geometry.RealPlane.Hopf

open Set

/-- The horizontal test rays in Hopf's separation argument. -/
def leftRay (p : Schoenflies.Plane) : Set Schoenflies.Plane :=
  {q | q 0 ≤ p 0 ∧ q 1 = p 1}

/-- The rightward horizontal test ray, including its initial point. -/
def rightRay (p : Schoenflies.Plane) : Set Schoenflies.Plane :=
  {q | p 0 ≤ q 0 ∧ q 1 = p 1}

theorem isClosed_leftRay (p : Schoenflies.Plane) : IsClosed (leftRay p) :=
  (isClosed_le (Schoenflies.Plane.continuous_coord 0) continuous_const).inter
    (isClosed_eq (Schoenflies.Plane.continuous_coord 1) continuous_const)

theorem isClosed_rightRay (p : Schoenflies.Plane) : IsClosed (rightRay p) :=
  (isClosed_le continuous_const (Schoenflies.Plane.continuous_coord 0)).inter
    (isClosed_eq (Schoenflies.Plane.continuous_coord 1) continuous_const)

theorem isConnected_leftRay (p : Schoenflies.Plane) : IsConnected (leftRay p) := by
  have hc : Convex ℝ (leftRay p) := by
    intro u hu v hv a b ha hb hab
    constructor
    · change a * u 0 + b * v 0 ≤ p 0
      have heq : a * p 0 + b * p 0 = p 0 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hu.1),
        mul_nonneg hb (sub_nonneg.mpr hv.1)]
    · change a * u 1 + b * v 1 = p 1
      rw [hu.2, hv.2, ← add_mul, hab, one_mul]
  exact hc.isConnected ⟨p, le_rfl, rfl⟩

theorem isConnected_rightRay (p : Schoenflies.Plane) : IsConnected (rightRay p) := by
  have hc : Convex ℝ (rightRay p) := by
    intro u hu v hv a b ha hb hab
    constructor
    · change p 0 ≤ a * u 0 + b * v 0
      have heq : a * p 0 + b * p 0 = p 0 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hu.1),
        mul_nonneg hb (sub_nonneg.mpr hv.1)]
    · change a * u 1 + b * v 1 = p 1
      rw [hu.2, hv.2, ← add_mul, hab, one_mul]
  exact hc.isConnected ⟨p, le_rfl, rfl⟩

theorem not_isBounded_leftRay (p : Schoenflies.Plane) :
    ¬Bornology.IsBounded (leftRay p) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Schoenflies.Plane)
  let t := max |p 0| |R| + 1
  have htp : |p 0| < t := by dsimp [t]; linarith [le_max_left |p 0| |R|]
  have htR : |R| < t := by dsimp [t]; linarith [le_max_right |p 0| |R|]
  have ht : 0 < t := lt_of_le_of_lt (abs_nonneg _) htp
  have hmem : Schoenflies.Plane.mk (-t) (p 1) ∈ leftRay p :=
    ⟨by change -t ≤ p 0; linarith [neg_abs_le (p 0)], rfl⟩
  have hnorm := mem_closedBall_zero_iff.mp (hR hmem)
  have hcoord := (Schoenflies.Plane.abs_zero_le_supNorm
    (Schoenflies.Plane.mk (-t) (p 1))).trans (Schoenflies.Plane.supNorm_le_norm _)
  change |-t| ≤ ‖Schoenflies.Plane.mk (-t) (p 1)‖ at hcoord
  simp only [abs_neg, abs_of_pos ht] at hcoord
  linarith [le_abs_self R]

theorem not_isBounded_rightRay (p : Schoenflies.Plane) :
    ¬Bornology.IsBounded (rightRay p) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Schoenflies.Plane)
  let t := max |p 0| |R| + 1
  have htp : |p 0| < t := by dsimp [t]; linarith [le_max_left |p 0| |R|]
  have htR : |R| < t := by dsimp [t]; linarith [le_max_right |p 0| |R|]
  have ht : 0 < t := lt_of_le_of_lt (abs_nonneg _) htp
  have hmem : Schoenflies.Plane.mk t (p 1) ∈ rightRay p :=
    ⟨by change p 0 ≤ t; linarith [le_abs_self (p 0)], rfl⟩
  have hnorm := mem_closedBall_zero_iff.mp (hR hmem)
  have hcoord := (Schoenflies.Plane.abs_zero_le_supNorm
    (Schoenflies.Plane.mk t (p 1))).trans (Schoenflies.Plane.supNorm_le_norm _)
  change |t| ≤ ‖Schoenflies.Plane.mk t (p 1)‖ at hcoord
  simp only [abs_of_pos ht] at hcoord
  linarith [le_abs_self R]

/-- Coordinate bounds on an affine segment, without a grid or axis restriction. -/
theorem coord_bounds_of_mem_segment {a b p : Schoenflies.Plane} (hp : p ∈ segment ℝ a b)
    (i : Fin 2) {lo hi : ℝ} (ha : lo ≤ a i ∧ a i ≤ hi)
    (hb : lo ≤ b i ∧ b i ≤ hi) : lo ≤ p i ∧ p i ≤ hi := by
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have heq : (AffineMap.lineMap a b t) i = (1 - t) * a i + t * b i := by
    rw [AffineMap.lineMap_apply_module]
    rfl
  rw [heq]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]

/-- Every point between two heights belongs to the vertical affine segment. -/
theorem mk_mem_vertical_segment {x lo hi y : ℝ} (hlh : lo < hi)
    (hy : lo ≤ y ∧ y ≤ hi) :
    Schoenflies.Plane.mk x y ∈
      segment ℝ (Schoenflies.Plane.mk x lo) (Schoenflies.Plane.mk x hi) := by
  rw [segment_eq_image_lineMap]
  have hd : 0 < hi - lo := sub_pos.mpr hlh
  refine ⟨(y - lo) / (hi - lo), ⟨div_nonneg (sub_nonneg.mpr hy.1) hd.le, ?_⟩, ?_⟩
  · apply (div_le_one₀ hd).mpr
    linarith [hy.2]
  · rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change (1 - (y - lo) / (hi - lo)) * x + (y - lo) / (hi - lo) * x = x
      ring
    · change (1 - (y - lo) / (hi - lo)) * lo + (y - lo) / (hi - lo) * hi = y
      field_simp [ne_of_gt hd]
      <;> ring

/-- The return from the lower endpoint to the upper endpoint goes down, left,
up past the whole central arc, right, and back down. -/
def returnVertices (a b : Schoenflies.Plane) (x lo hi : ℝ) : List Schoenflies.Plane :=
  [a, Schoenflies.Plane.mk (a 0) lo, Schoenflies.Plane.mk x lo,
    Schoenflies.Plane.mk x hi, Schoenflies.Plane.mk (b 0) hi, b]

/-- Expand the five genuine edges before simplifying the final two-point list. -/
theorem poly_returnVertices (a b : Schoenflies.Plane) (x lo hi : ℝ) :
    Schoenflies.poly (returnVertices a b x lo hi) =
      segment ℝ a (Schoenflies.Plane.mk (a 0) lo) ∪
      (segment ℝ (Schoenflies.Plane.mk (a 0) lo) (Schoenflies.Plane.mk x lo) ∪
      (segment ℝ (Schoenflies.Plane.mk x lo) (Schoenflies.Plane.mk x hi) ∪
      (segment ℝ (Schoenflies.Plane.mk x hi) (Schoenflies.Plane.mk (b 0) hi) ∪
      segment ℝ (Schoenflies.Plane.mk (b 0) hi) b))) := by
  unfold returnVertices
  rw [Schoenflies.poly_cons_cons, Schoenflies.poly_cons_cons,
    Schoenflies.poly_cons_cons, Schoenflies.poly_cons_cons, Schoenflies.poly_pair]

/-- The explicit five-segment return is a simple arc. The two endpoint heights
are strictly ordered; its upper/lower horizontal pieces and far-left vertical
piece are strictly outside the relevant supporting bounds. -/
theorem isArcBetween_return {a b : Schoenflies.Plane} {x lo hi : ℝ}
    (hab : a 1 < b 1) (hlo : lo < a 1) (hhi : b 1 < hi)
    (hxa : x < a 0) (hxb : x < b 0) :
    Schoenflies.IsArcBetween (Schoenflies.poly (returnVertices a b x lo hi)) a b := by
  let aL := Schoenflies.Plane.mk (a 0) lo
  let xL := Schoenflies.Plane.mk x lo
  let xH := Schoenflies.Plane.mk x hi
  let bH := Schoenflies.Plane.mk (b 0) hi
  have hlohi : lo < hi := hlo.trans (hab.trans hhi)
  have hA {p : Schoenflies.Plane} (hp : p ∈ segment ℝ a aL) :
      p 0 = a 0 ∧ lo ≤ p 1 ∧ p 1 ≤ a 1 := by
    have hx := coord_bounds_of_mem_segment hp 0 (lo := a 0) (hi := a 0)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    exact ⟨le_antisymm hx.2 hx.1,
      coord_bounds_of_mem_segment hp 1 ⟨hlo.le, le_rfl⟩ ⟨le_rfl, hlo.le⟩⟩
  have hB {p : Schoenflies.Plane} (hp : p ∈ segment ℝ aL xL) :
      x ≤ p 0 ∧ p 0 ≤ a 0 ∧ p 1 = lo := by
    have hy := coord_bounds_of_mem_segment hp 1 (lo := lo) (hi := lo)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hx := coord_bounds_of_mem_segment hp 0 ⟨hxa.le, le_rfl⟩ ⟨le_rfl, hxa.le⟩
    exact ⟨hx.1, hx.2, le_antisymm hy.2 hy.1⟩
  have hC {p : Schoenflies.Plane} (hp : p ∈ segment ℝ xL xH) :
      p 0 = x ∧ lo ≤ p 1 ∧ p 1 ≤ hi := by
    have hx := coord_bounds_of_mem_segment hp 0 (lo := x) (hi := x)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    exact ⟨le_antisymm hx.2 hx.1,
      coord_bounds_of_mem_segment hp 1 ⟨le_rfl, hlohi.le⟩ ⟨hlohi.le, le_rfl⟩⟩
  have hD {p : Schoenflies.Plane} (hp : p ∈ segment ℝ xH bH) :
      x ≤ p 0 ∧ p 0 ≤ b 0 ∧ p 1 = hi := by
    have hy := coord_bounds_of_mem_segment hp 1 (lo := hi) (hi := hi)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hx := coord_bounds_of_mem_segment hp 0 ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩
    exact ⟨hx.1, hx.2, le_antisymm hy.2 hy.1⟩
  have hE {p : Schoenflies.Plane} (hp : p ∈ segment ℝ bH b) :
      p 0 = b 0 ∧ b 1 ≤ p 1 ∧ p 1 ≤ hi := by
    have hx := coord_bounds_of_mem_segment hp 0 (lo := b 0) (hi := b 0)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    exact ⟨le_antisymm hx.2 hx.1,
      coord_bounds_of_mem_segment hp 1 ⟨hhi.le, le_rfl⟩ ⟨le_rfl, hhi.le⟩⟩
  have ne {p q : Schoenflies.Plane} (i : Fin 2) (h : p i ≠ q i) : p ≠ q :=
    fun heq => h (congrArg (fun z => z i) heq)
  have h01 : Schoenflies.IsArcBetween (segment ℝ a aL) a aL :=
    Schoenflies.isArcBetween_segment (ne 1 hlo.ne')
  have h12 : Schoenflies.IsArcBetween (segment ℝ aL xL) aL xL :=
    Schoenflies.isArcBetween_segment (ne 0 hxa.ne')
  have h23 : Schoenflies.IsArcBetween (segment ℝ xL xH) xL xH :=
    Schoenflies.isArcBetween_segment (ne 1 hlohi.ne)
  have h34 : Schoenflies.IsArcBetween (segment ℝ xH bH) xH bH :=
    Schoenflies.isArcBetween_segment (ne 0 hxb.ne)
  have h45 : Schoenflies.IsArcBetween (segment ℝ bH b) bH b :=
    Schoenflies.isArcBetween_segment (ne 1 hhi.ne')
  have h012 : Schoenflies.IsArcBetween (segment ℝ a aL ∪ segment ℝ aL xL) a xL :=
    h01.concatenate h12 (by
      intro p hp hp'
      have h1 := hA hp
      have h2 := hB hp'
      ext i; fin_cases i
      · exact h1.1
      · exact h2.2.2)
  have h0123 := h012.concatenate h23 (by
    intro p hp hp'
    have hc := hC hp'
    rcases hp with hp | hp
    · have ha := hA hp
      exact (hxa.ne (hc.1.symm.trans ha.1)).elim
    · have hb := hB hp
      ext i; fin_cases i
      · exact hc.1
      · exact hb.2.2)
  have h01234 := h0123.concatenate h34 (by
    intro p hp hp'
    have hd := hD hp'
    rcases hp with (hp | hp) | hp
    · have ha := hA hp
      exact (not_le_of_gt (hab.trans hhi) (hd.2.2 ▸ ha.2.2)).elim
    · have hb := hB hp
      exact (hlohi.ne (hb.2.2.symm.trans hd.2.2)).elim
    · have hc := hC hp
      ext i; fin_cases i
      · exact hc.1
      · exact hd.2.2)
  have h012345 := h01234.concatenate h45 (by
    intro p hp hp'
    have he := hE hp'
    rcases hp with ((hp | hp) | hp) | hp
    · have ha := hA hp
      exact (not_le_of_gt hab (he.2.1.trans ha.2.2)).elim
    · have hb := hB hp
      exact (not_le_of_gt (hlo.trans hab) (hb.2.2 ▸ he.2.1)).elim
    · have hc := hC hp
      exact (hxb.ne (hc.1.symm.trans he.1)).elim
    · have hd := hD hp
      ext i; fin_cases i
      · exact he.1
      · exact hd.2.2)
  simpa only [poly_returnVertices, union_assoc] using h012345

/-- Every return point is on one of its five axis-parallel pieces. -/
theorem mem_return_cases {a b p : Schoenflies.Plane} {x lo hi : ℝ}
    (hab : a 1 < b 1) (hlo : lo < a 1) (hhi : b 1 < hi)
    (hxa : x < a 0) (hxb : x < b 0)
    (hp : p ∈ Schoenflies.poly (returnVertices a b x lo hi)) :
    (p 0 = a 0 ∧ lo ≤ p 1 ∧ p 1 ≤ a 1) ∨
    (x ≤ p 0 ∧ p 0 ≤ a 0 ∧ p 1 = lo) ∨
    (p 0 = x ∧ lo ≤ p 1 ∧ p 1 ≤ hi) ∨
    (x ≤ p 0 ∧ p 0 ≤ b 0 ∧ p 1 = hi) ∨
    (p 0 = b 0 ∧ b 1 ≤ p 1 ∧ p 1 ≤ hi) := by
  rw [poly_returnVertices] at hp
  rcases hp with hp | hp | hp | hp | hp
  · have hx := coord_bounds_of_mem_segment hp 0 (lo := a 0) (hi := a 0)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    exact Or.inl ⟨le_antisymm hx.2 hx.1,
      coord_bounds_of_mem_segment hp 1 ⟨hlo.le, le_rfl⟩ ⟨le_rfl, hlo.le⟩⟩
  · have hy := coord_bounds_of_mem_segment hp 1 (lo := lo) (hi := lo)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hx := coord_bounds_of_mem_segment hp 0 ⟨hxa.le, le_rfl⟩ ⟨le_rfl, hxa.le⟩
    exact Or.inr (Or.inl ⟨hx.1, hx.2, le_antisymm hy.2 hy.1⟩)
  · have hx := coord_bounds_of_mem_segment hp 0 (lo := x) (hi := x)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hlohi := (hlo.trans (hab.trans hhi)).le
    exact Or.inr (Or.inr (Or.inl ⟨le_antisymm hx.2 hx.1,
      coord_bounds_of_mem_segment hp 1 ⟨le_rfl, hlohi⟩ ⟨hlohi, le_rfl⟩⟩))
  · have hy := coord_bounds_of_mem_segment hp 1 (lo := hi) (hi := hi)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hx := coord_bounds_of_mem_segment hp 0 ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx.1, hx.2, le_antisymm hy.2 hy.1⟩)))
  · have hx := coord_bounds_of_mem_segment hp 0 (lo := b 0) (hi := b 0)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨le_antisymm hx.2 hx.1,
      coord_bounds_of_mem_segment hp 1 ⟨hhi.le, le_rfl⟩ ⟨le_rfl, hhi.le⟩⟩)))

/-- A central arc in its endpoint strip and the outside return form a Jordan
curve. This records exactly the intersection condition needed by Jordan. -/
theorem isJordanCurve_with_return {A : Set Schoenflies.Plane} {a b : Schoenflies.Plane}
    (harc : Schoenflies.IsArcBetween A a b)
    (hstrip : ∀ p ∈ A, a 1 ≤ p 1 ∧ p 1 ≤ b 1)
    {x lo hi : ℝ} (hheight : a 1 < b 1) (hlo : lo < a 1) (hhi : b 1 < hi)
    (hleft : ∀ p ∈ A, x < p 0) :
    Schoenflies.IsJordanCurve (A ∪ Schoenflies.poly (returnVertices a b x lo hi)) := by
  have hxa := hleft a harc.left_mem
  have hxb := hleft b harc.right_mem
  apply Schoenflies.IsJordanCurve.of_two_arcs harc
    (isArcBetween_return hheight hlo hhi hxa hxb).reverse
  intro p hp hpRet
  have hbounds := hstrip p hp
  rcases mem_return_cases hheight hlo hhi hxa hxb hpRet with h | h | h | h | h
  · left
    ext i; fin_cases i
    · exact h.1
    · exact le_antisymm h.2.2 hbounds.1
  · exact (hlo.not_ge (h.2.2 ▸ hbounds.1)).elim
  · exact ((hleft p hp).ne h.1.symm).elim
  · exact (hhi.not_ge (h.2.2 ▸ hbounds.2)).elim
  · right
    ext i; fin_cases i
    · exact h.1
    · exact le_antisymm hbounds.2 h.2.1

/-- Supporting-coordinate bounds keep the entire Jordan curve off an outer set.
Equality at an endpoint height is handled using that the endpoint is on `A`. -/
theorem disjoint_curve_of_support_bounds {A K : Set Schoenflies.Plane}
    {a b : Schoenflies.Plane} (harc : Schoenflies.IsArcBetween A a b)
    (hAK : Disjoint A K) {x lo hi : ℝ} (hheight : a 1 < b 1)
    (hlo : lo < a 1) (hhi : b 1 < hi) (hleft : ∀ p ∈ A, x < p 0)
    (hKx : ∀ p ∈ K, x < p 0) (hKy : ∀ p ∈ K, a 1 ≤ p 1 ∧ p 1 ≤ b 1) :
    Disjoint (A ∪ Schoenflies.poly (returnVertices a b x lo hi)) K := by
  apply Set.disjoint_left.mpr
  intro p hp hpK
  have hY := hKy p hpK
  rcases hp with hp | hp
  · exact Set.disjoint_left.mp hAK hp hpK
  · rcases mem_return_cases hheight hlo hhi (hleft a harc.left_mem)
      (hleft b harc.right_mem) hp with h | h | h | h | h
    · have heq : p = a := by
        ext i; fin_cases i
        · exact h.1
        · exact le_antisymm h.2.2 hY.1
      exact Set.disjoint_left.mp hAK harc.left_mem (heq ▸ hpK)
    · exact hlo.not_ge (h.2.2 ▸ hY.1)
    · exact (hKx p hpK).ne h.1.symm
    · exact hhi.not_ge (h.2.2 ▸ hY.2)
    · have heq : p = b := by
        ext i; fin_cases i
        · exact h.1
        · exact le_antisymm hY.2 h.2.1
      exact Set.disjoint_left.mp hAK harc.right_mem (heq ▸ hpK)

/-- The left test ray meets the curve only on the far-left return line. -/
theorem curve_leftRay_unique {A : Set Schoenflies.Plane} {a b p : Schoenflies.Plane}
    (harc : Schoenflies.IsArcBetween A a b) (hAR : Disjoint A (leftRay p))
    {x lo hi : ℝ} (hheight : a 1 < b 1) (hlo : lo < a 1) (hhi : b 1 < hi)
    (hleft : ∀ q ∈ A, x < q 0) (hpy : a 1 ≤ p 1 ∧ p 1 ≤ b 1)
    {q : Schoenflies.Plane}
    (hq : q ∈ A ∪ Schoenflies.poly (returnVertices a b x lo hi))
    (hqR : q ∈ leftRay p) : q = Schoenflies.Plane.mk x (p 1) := by
  rcases hq with hq | hq
  · exact (Set.disjoint_left.mp hAR hq hqR).elim
  · rcases mem_return_cases hheight hlo hhi (hleft a harc.left_mem)
      (hleft b harc.right_mem) hq with h | h | h | h | h
    · have haR : a ∈ leftRay p :=
        ⟨h.1 ▸ hqR.1, le_antisymm hpy.1 (hqR.2 ▸ h.2.2)⟩
      exact (Set.disjoint_left.mp hAR harc.left_mem haR).elim
    · have heq : lo = p 1 := h.2.2.symm.trans hqR.2
      exact (hlo.not_ge (heq.symm ▸ hpy.1)).elim
    · ext i; fin_cases i
      · exact h.1
      · exact hqR.2
    · have heq : hi = p 1 := h.2.2.symm.trans hqR.2
      exact (hhi.not_ge (heq.symm ▸ hpy.2)).elim
    · have hbR : b ∈ leftRay p :=
        ⟨h.1 ▸ hqR.1, le_antisymm (hqR.2 ▸ h.2.1) hpy.2⟩
      exact (Set.disjoint_left.mp hAR harc.right_mem hbR).elim

/-- The right test ray misses the whole curve, including endpoint-height ties. -/
theorem disjoint_curve_rightRay {A : Set Schoenflies.Plane} {a b p : Schoenflies.Plane}
    (harc : Schoenflies.IsArcBetween A a b) (hAR : Disjoint A (rightRay p))
    {x lo hi : ℝ} (hheight : a 1 < b 1) (hlo : lo < a 1) (hhi : b 1 < hi)
    (hleft : ∀ q ∈ A, x < q 0) (hpx : x < p 0) (hpy : a 1 ≤ p 1 ∧ p 1 ≤ b 1) :
    Disjoint (A ∪ Schoenflies.poly (returnVertices a b x lo hi)) (rightRay p) := by
  apply Set.disjoint_left.mpr
  intro q hq hqR
  rcases hq with hq | hq
  · exact Set.disjoint_left.mp hAR hq hqR
  · rcases mem_return_cases hheight hlo hhi (hleft a harc.left_mem)
      (hleft b harc.right_mem) hq with h | h | h | h | h
    · have haR : a ∈ rightRay p :=
        ⟨h.1 ▸ hqR.1, le_antisymm hpy.1 (hqR.2 ▸ h.2.2)⟩
      exact Set.disjoint_left.mp hAR harc.left_mem haR
    · have heq : lo = p 1 := h.2.2.symm.trans hqR.2
      exact hlo.not_ge (heq.symm ▸ hpy.1)
    · exact hpx.not_ge (h.1 ▸ hqR.1)
    · have heq : hi = p 1 := h.2.2.symm.trans hqR.2
      exact hhi.not_ge (heq.symm ▸ hpy.2)
    · have hbR : b ∈ rightRay p :=
        ⟨h.1 ▸ hqR.1, le_antisymm (hqR.2 ▸ h.2.1) hpy.2⟩
      exact Set.disjoint_left.mp hAR harc.right_mem hbR

/-- In a square away from the central arc and the four other return pieces,
the constructed curve is exactly the vertical line through the return. -/
theorem return_locally_vertical {A : Set Schoenflies.Plane} {a b : Schoenflies.Plane}
    (harc : Schoenflies.IsArcBetween A a b) {x lo hi t r : ℝ}
    (hheight : a 1 < b 1) (hlo : lo < a 1) (hhi : b 1 < hi) (hr : 0 < r)
    (hclear : ∀ p ∈ A, x + r ≤ p 0) (hbottom : lo < t - r) (htop : t + r < hi) :
    (A ∪ Schoenflies.poly (returnVertices a b x lo hi)) ∩
        Schoenflies.Plane.openSquare (Schoenflies.Plane.mk x t) r =
      {p | p ∈ Schoenflies.Plane.openSquare (Schoenflies.Plane.mk x t) r ∧ p 0 = x} := by
  have hxa : x < a 0 := lt_of_lt_of_le (by linarith) (hclear a harc.left_mem)
  have hxb : x < b 0 := lt_of_lt_of_le (by linarith) (hclear b harc.right_mem)
  have hbox {p : Schoenflies.Plane}
      (hp : p ∈ Schoenflies.Plane.openSquare (Schoenflies.Plane.mk x t) r) :
      (x - r < p 0 ∧ p 0 < x + r) ∧ (t - r < p 1 ∧ p 1 < t + r) := by
    rw [Schoenflies.Plane.openSquare_eq_inter] at hp
    change (x - r < p 0 ∧ p 0 < x + r) ∧ (t - r < p 1 ∧ p 1 < t + r) at hp
    exact hp
  ext p
  constructor
  · rintro ⟨hp, hpB⟩
    refine ⟨hpB, ?_⟩
    have hb := hbox hpB
    rcases hp with hp | hp
    · exact (not_lt_of_ge (hclear p hp) hb.1.2).elim
    · rcases mem_return_cases hheight hlo hhi hxa hxb hp with h | h | h | h | h
      · exact (not_lt_of_ge (h.1.symm ▸ hclear a harc.left_mem) hb.1.2).elim
      · exact (hbottom.not_ge (h.2.2 ▸ hb.2.1.le)).elim
      · exact h.1
      · exact (htop.not_ge (h.2.2 ▸ hb.2.2.le)).elim
      · exact (not_lt_of_ge (h.1.symm ▸ hclear b harc.right_mem) hb.1.2).elim
  · rintro ⟨hpB, hpx⟩
    refine ⟨Or.inr ?_, hpB⟩
    have hpY := (hbox hpB).2
    have hpEq : p = Schoenflies.Plane.mk x (p 1) := by
      ext i; fin_cases i
      · exact hpx
      · rfl
    have hv := mk_mem_vertical_segment (x := x)
      (hbottom.trans ((by linarith : t - r < t + r).trans htop))
      ⟨hbottom.le.trans hpY.1.le, hpY.2.le.trans htop.le⟩
    rw [hpEq]
    rw [poly_returnVertices]
    exact Or.inr (Or.inr (Or.inl hv))

/-- A local partition of the complement at a Jordan boundary point has the two
global sides in opposite order. At a flat vertical return edge, the local pieces
are the left and right open half-rectangles. Both sides meet every neighborhood
of the boundary point, which rules out putting both local pieces on one side. -/
theorem local_partition_opposite_sides
    {C B A D : Set Schoenflies.Plane} (hC : Schoenflies.IsSeparating C)
    (hB : IsOpen B) {z : Schoenflies.Plane} (hzB : z ∈ B) (hzC : z ∈ C)
    (hA : IsConnected A) (hD : IsConnected D) (hcover : B \ C = A ∪ D) :
    (A ⊆ Schoenflies.inside C ∧ D ⊆ Schoenflies.outside C) ∨
      (A ⊆ Schoenflies.outside C ∧ D ⊆ Schoenflies.inside C) := by
  have hsub : A ∪ D ⊆ Cᶜ := by
    rw [← hcover]
    exact fun _ hp => hp.2
  have hchoose {S : Set Schoenflies.Plane} (hS : IsConnected S) (hSC : S ⊆ Cᶜ) :
      S ⊆ Schoenflies.inside C ∨ S ⊆ Schoenflies.outside C := by
    obtain ⟨W, V, hpair, hSW⟩ := hC.exists_isRegionPair_subset hS.2 hS.1
      (Set.disjoint_left.mpr fun p hp hpC => hSC hp hpC)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hSW
    · exact Or.inr hSW
  have hnearInside : (B ∩ Schoenflies.inside C).Nonempty := by
    apply _root_.mem_closure_iff.mp
      (frontier_subset_closure (hC.frontier_inside.symm ▸ hzC)) B hB hzB
  have hnearOutside : (B ∩ Schoenflies.outside C).Nonempty := by
    apply _root_.mem_closure_iff.mp
      (frontier_subset_closure (hC.frontier_outside.symm ▸ hzC)) B hB hzB
  have hnotBothInside (ha : A ⊆ Schoenflies.inside C)
      (hd : D ⊆ Schoenflies.inside C) : False := by
    obtain ⟨p, hpB, hpOut⟩ := hnearOutside
    have hpAD : p ∈ A ∪ D := hcover ▸ ⟨hpB, hpOut.1⟩
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside
      (hpAD.elim (fun hp => ha hp) (fun hp => hd hp)) hpOut
  have hnotBothOutside (ha : A ⊆ Schoenflies.outside C)
      (hd : D ⊆ Schoenflies.outside C) : False := by
    obtain ⟨p, hpB, hpIn⟩ := hnearInside
    have hpAD : p ∈ A ∪ D := hcover ▸ ⟨hpB, hpIn.1⟩
    exact Set.disjoint_left.mp Schoenflies.disjoint_inside_outside hpIn
      (hpAD.elim (fun hp => ha hp) (fun hp => hd hp))
  rcases hchoose hA (fun p hp => hsub (Or.inl hp)) with ha | ha
  · rcases hchoose hD (fun p hp => hsub (Or.inr hp)) with hd | hd
    · exact (hnotBothInside ha hd).elim
    · exact Or.inl ⟨ha, hd⟩
  · rcases hchoose hD (fun p hp => hsub (Or.inr hp)) with hd | hd
    · exact Or.inr ⟨ha, hd⟩
    · exact (hnotBothOutside ha hd).elim

/-- At a locally vertical Jordan edge, the two open half-squares occupy opposite
global complementary regions. This derives the side change from both frontiers. -/
theorem vertical_edge_opposite_sides {C : Set Schoenflies.Plane}
    (hC : Schoenflies.IsSeparating C) (z : Schoenflies.Plane) {r : ℝ} (hr : 0 < r)
    (hlocal : C ∩ Schoenflies.Plane.openSquare z r =
      {p | p ∈ Schoenflies.Plane.openSquare z r ∧ p 0 = z 0}) :
    let A := Schoenflies.Plane.openSquare z r ∩ {p | p 0 < z 0}
    let D := Schoenflies.Plane.openSquare z r ∩ {p | z 0 < p 0}
    (A ⊆ Schoenflies.inside C ∧ D ⊆ Schoenflies.outside C) ∨
      (A ⊆ Schoenflies.outside C ∧ D ⊆ Schoenflies.inside C) := by
  let B := Schoenflies.Plane.openSquare z r
  let A := B ∩ {p | p 0 < z 0}
  let D := B ∩ {p | z 0 < p 0}
  have hcenter : z ∈ B := by
    change Schoenflies.Plane.supDist z z < r
    simpa using hr
  have hzC : z ∈ C := by
    have hz : z ∈ {p | p ∈ B ∧ p 0 = z 0} := ⟨hcenter, rfl⟩
    exact (show z ∈ C ∩ B from hlocal.symm ▸ hz).1
  have hinBox (s : ℝ) (hs : -r < s ∧ s < r) :
      Schoenflies.Plane.mk (z 0 + s) (z 1) ∈ B := by
    change Schoenflies.Plane.mk (z 0 + s) (z 1) ∈ Schoenflies.Plane.openSquare z r
    rw [Schoenflies.Plane.openSquare_eq_inter]
    change (z 0 - r < z 0 + s ∧ z 0 + s < z 0 + r) ∧
      (z 1 - r < z 1 ∧ z 1 < z 1 + r)
    constructor <;> constructor <;> linarith [hs.1, hs.2]
  have hA : IsConnected A :=
    ((Schoenflies.Plane.convex_openSquare z r).inter
      (Schoenflies.Plane.convex_coord_lt 0 (z 0))).isConnected
      ⟨Schoenflies.Plane.mk (z 0 - r / 2) (z 1),
        by simpa only [neg_div, sub_eq_add_neg] using hinBox (-r / 2) ⟨by linarith, by linarith⟩,
        by change z 0 - r / 2 < z 0; linarith⟩
  have hD : IsConnected D :=
    ((Schoenflies.Plane.convex_openSquare z r).inter
      (Schoenflies.Plane.convex_coord_gt 0 (z 0))).isConnected
      ⟨Schoenflies.Plane.mk (z 0 + r / 2) (z 1),
        hinBox (r / 2) ⟨by linarith, by linarith⟩,
        by change z 0 < z 0 + r / 2; linarith⟩
  have hiff (p : Schoenflies.Plane) (hpB : p ∈ B) : p ∈ C ↔ p 0 = z 0 := by
    constructor
    · intro hpC
      exact (show p ∈ {q | q ∈ B ∧ q 0 = z 0} from hlocal ▸ ⟨hpC, hpB⟩).2
    · intro hp
      exact (show p ∈ C ∩ B from hlocal.symm ▸ ⟨hpB, hp⟩).1
  have hcover : B \ C = A ∪ D := by
    ext p
    constructor
    · rintro ⟨hpB, hpC⟩
      rcases lt_or_gt_of_ne (fun heq => hpC ((hiff p hpB).mpr heq)) with h | h
      · exact Or.inl ⟨hpB, h⟩
      · exact Or.inr ⟨hpB, h⟩
    · rintro (⟨hpB, hp⟩ | ⟨hpB, hp⟩)
      · exact ⟨hpB, fun hpC => hp.ne ((hiff p hpB).mp hpC)⟩
      · exact ⟨hpB, fun hpC => hp.ne' ((hiff p hpB).mp hpC)⟩
  exact local_partition_opposite_sides hC (Schoenflies.Plane.isOpen_openSquare z r)
    hcenter hzC hA hD hcover

/-- A connected unbounded set avoiding a separating curve is on its outside. -/
theorem unbounded_connected_subset_outside {C S : Set Schoenflies.Plane}
    (hC : Schoenflies.IsSeparating C) (hS : IsConnected S) (hdis : Disjoint S C)
    (hunbounded : ¬Bornology.IsBounded S) : S ⊆ Schoenflies.outside C := by
  obtain ⟨W, V, hpair, hSW⟩ := hC.exists_isRegionPair_subset hS.2 hS.1 hdis
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hunbounded (hC.isBounded_inside.subset hSW)).elim
  · exact hSW

/-- Re-extract an arc between the vertical extrema of a polygonal path. The
whole new arc lies between its endpoints' heights. This lets a closing return
path stay outside the arc's vertical range, without clamping or slicing paths. -/
theorem exists_extremal_simple_poly {vs : List Schoenflies.Plane} (hvs : vs ≠ [])
    {qMinus qPlus : Schoenflies.Plane} (hqMinus : qMinus ∈ Schoenflies.poly vs)
    (hqPlus : qPlus ∈ Schoenflies.poly vs) (hheight : qMinus 1 < qPlus 1) :
    ∃ (pMinus pPlus : Schoenflies.Plane) (ws : List Schoenflies.Plane) (hws : ws ≠ []),
      pMinus 1 ≤ qMinus 1 ∧ qPlus 1 ≤ pPlus 1 ∧ pMinus 1 < pPlus 1 ∧
      ws.head hws = pMinus ∧ ws.getLast hws = pPlus ∧
      Schoenflies.poly ws ⊆ Schoenflies.poly vs ∧
      Schoenflies.IsArcBetween (Schoenflies.poly ws) pMinus pPlus ∧
      ∀ p ∈ Schoenflies.poly ws, pMinus 1 ≤ p 1 ∧ p 1 ≤ pPlus 1 := by
  obtain ⟨pMinus, hpMinus, hmin⟩ :=
    (Schoenflies.isCompact_poly vs).exists_isMinOn ⟨qMinus, hqMinus⟩
      (Schoenflies.Plane.continuous_coord 1).continuousOn
  obtain ⟨pPlus, hpPlus, hmax⟩ :=
    (Schoenflies.isCompact_poly vs).exists_isMaxOn ⟨qPlus, hqPlus⟩
      (Schoenflies.Plane.continuous_coord 1).continuousOn
  have hlow := isMinOn_iff.mp hmin qMinus hqMinus
  have hhigh := isMaxOn_iff.mp hmax qPlus hqPlus
  have hstrict : pMinus 1 < pPlus 1 := lt_of_le_of_lt hlow (hheight.trans_le hhigh)
  have hne : pMinus ≠ pPlus := fun h => hstrict.ne (congrArg (fun p => p 1) h)
  obtain ⟨ws, hws, hhead, hlast, hsub, harc⟩ :=
    Schoenflies.exists_simple_poly_of_poly (Schoenflies.isConnected_poly hvs).2
      hne hpMinus hpPlus
  refine ⟨pMinus, pPlus, ws, hws, hlow, hhigh, hstrict, hhead, hlast, hsub, harc, ?_⟩
  intro p hp
  exact ⟨isMinOn_iff.mp hmin p (hsub hp), isMaxOn_iff.mp hmax p (hsub hp)⟩

/-- A connected set on a horizontal line contains the points between any two
of its points. This uses connectedness, without a path-connectedness premise. -/
theorem mem_of_between_first_of_fixed_second {C : Set Schoenflies.Plane}
    (hC : IsPreconnected C) {a b q : Schoenflies.Plane} (ha : a ∈ C) (hb : b ∈ C)
    {y : ℝ} (hy : ∀ p ∈ C, p 1 = y) (hqy : q 1 = y)
    (hq : q 0 ∈ Icc (a 0) (b 0)) : q ∈ C := by
  obtain ⟨p, hp, hpq⟩ := hC.intermediate_value ha hb
    (Schoenflies.Plane.continuous_coord 0).continuousOn hq
  have heq : p = q := by
    ext i
    fin_cases i
    · exact hpq
    · exact (hy p hp).trans hqy.symm
  exact heq ▸ hp

/-- Degenerate vertical span in the three-continua configuration. If `L` and
`R` met, their connected union would contain the intervening point of `M`. -/
theorem disjoint_of_horizontal_extrema_of_fixed_second
    {L M R : Set Schoenflies.Plane} (hL : IsConnected L) (hR : IsConnected R)
    (hM : M.Nonempty) (hML : Disjoint M L) (hMR : Disjoint M R)
    {pL pR : Schoenflies.Plane} (hpL : pL ∈ L) (hpR : pR ∈ R)
    (hleft : ∀ q ∈ M, pL 0 ≤ q 0) (hright : ∀ q ∈ M, q 0 ≤ pR 0)
    {y : ℝ} (hy : ∀ p ∈ L ∪ M ∪ R, p 1 = y) : Disjoint L R := by
  by_contra h
  have hmeet : (L ∩ R).Nonempty := Set.not_disjoint_iff.mp h
  have hLR : IsConnected (L ∪ R) := IsConnected.union hmeet hL hR
  obtain ⟨q, hqM⟩ := hM
  have hqLR : q ∈ L ∪ R := mem_of_between_first_of_fixed_second hLR.2
    (Or.inl hpL) (Or.inr hpR)
    (fun p hp => hy p (hp.elim (fun h => Or.inl (Or.inl h)) Or.inr))
    (hy q (Or.inl (Or.inr hqM))) ⟨hleft q hqM, hright q hqM⟩
  rcases hqLR with hqL | hqR
  · exact Set.disjoint_left.mp hML hqM hqL
  · exact Set.disjoint_left.mp hMR hqM hqR

/-- Hopf's three-continua lemma, including non-strict supporting extrema. The
middle continuum carries both vertical extrema and misses the other two; the
left/right continua carry the respective horizontal extrema and cannot meet. -/
theorem three_continua {L M R : Set Schoenflies.Plane}
    (hLc : IsCompact L) (hMc : IsCompact M) (hRc : IsCompact R)
    (hL : IsConnected L) (hM : IsConnected M) (hR : IsConnected R)
    (hML : Disjoint M L) (hMR : Disjoint M R)
    {pL pR qMinus qPlus : Schoenflies.Plane}
    (hpL : pL ∈ L) (hpR : pR ∈ R) (hqMinus : qMinus ∈ M) (hqPlus : qPlus ∈ M)
    (hxMin : ∀ p ∈ L ∪ M ∪ R, pL 0 ≤ p 0)
    (hxMax : ∀ p ∈ L ∪ M ∪ R, p 0 ≤ pR 0)
    (hyMin : ∀ p ∈ L ∪ M ∪ R, qMinus 1 ≤ p 1)
    (hyMax : ∀ p ∈ L ∪ M ∪ R, p 1 ≤ qPlus 1) : Disjoint L R := by
  have hqle : qMinus 1 ≤ qPlus 1 := hyMin qPlus (Or.inl (Or.inr hqPlus))
  rcases hqle.eq_or_lt with hheight | hheight
  · apply disjoint_of_horizontal_extrema_of_fixed_second hL hR hM.1 hML hMR hpL hpR
      (fun p hp => hxMin p (Or.inl (Or.inr hp)))
      (fun p hp => hxMax p (Or.inl (Or.inr hp)))
    intro p hp
    exact le_antisymm (hheight.symm ▸ hyMax p hp) (hyMin p hp)
  have hMLray : Disjoint M (leftRay pL) := by
    apply Set.disjoint_left.mpr
    intro p hp hpRay
    have heq : p = pL := by
      ext i; fin_cases i
      · exact le_antisymm hpRay.1 (hxMin p (Or.inl (Or.inr hp)))
      · exact hpRay.2
    exact Set.disjoint_left.mp hML hp (heq.symm ▸ hpL)
  have hMRray : Disjoint M (rightRay pR) := by
    apply Set.disjoint_left.mpr
    intro p hp hpRay
    have heq : p = pR := by
      ext i; fin_cases i
      · exact le_antisymm (hxMax p (Or.inl (Or.inr hp))) hpRay.1
      · exact hpRay.2
    exact Set.disjoint_left.mp hMR hp (heq.symm ▸ hpR)
  let bad := (L ∪ R) ∪ leftRay pL ∪ rightRay pR
  have hbadClosed : IsClosed bad :=
    ((hLc.isClosed.union hRc.isClosed).union (isClosed_leftRay pL)).union
      (isClosed_rightRay pR)
  have hMbad : M ⊆ badᶜ := by
    intro p hp hbad
    rcases hbad with ((hpL | hpR) | hpLray) | hpRray
    · exact Set.disjoint_left.mp hML hp hpL
    · exact Set.disjoint_left.mp hMR hp hpR
    · exact Set.disjoint_left.mp hMLray hp hpLray
    · exact Set.disjoint_left.mp hMRray hp hpRray
  obtain ⟨ρ, hρ, hUbad⟩ := hMc.exists_thickening_subset_open hbadClosed.isOpen_compl hMbad
  have hqTube {q : Schoenflies.Plane} (hq : q ∈ M) : q ∈ Metric.thickening ρ M :=
    Metric.mem_thickening_iff.mpr ⟨q, hq, by simpa using hρ⟩
  obtain ⟨vs, hvs, hvsU, hhead, hlast⟩ :=
    Schoenflies.exists_poly_of_isPreconnected Metric.isOpen_thickening
      (isConnected_thickening hM hρ).2 (hqTube hqMinus) (hqTube hqPlus)
  obtain ⟨a, b, ws, hws, haLow, hbHigh, hab, -, -, hsub, harc, hstrip⟩ :=
    exists_extremal_simple_poly hvs (hhead ▸ Schoenflies.head_mem_poly hvs)
      (hlast ▸ Schoenflies.getLast_mem_poly hvs) hheight
  let A := Schoenflies.poly ws
  have hAU : A ⊆ Metric.thickening ρ M := hsub.trans hvsU
  have hAcompact : IsCompact A := Schoenflies.isCompact_poly ws
  have hAbad : A ⊆ badᶜ := hAU.trans hUbad
  have hALR : Disjoint A (L ∪ R) := Set.disjoint_left.mpr
    (fun p hp hLR => hAbad hp (Or.inl (Or.inl hLR)))
  have hALray : Disjoint A (leftRay pL) := Set.disjoint_left.mpr
    (fun p hp hpRay => hAbad hp (Or.inl (Or.inr hpRay)))
  have hARray : Disjoint A (rightRay pR) := Set.disjoint_left.mpr
    (fun p hp hpRay => hAbad hp (Or.inr hpRay))
  obtain ⟨xmin, hxmin, hxminBound⟩ :=
    (hAcompact.union (hLc.union hRc)).exists_isMinOn
      ⟨a, Or.inl harc.left_mem⟩ (Schoenflies.Plane.continuous_coord 0).continuousOn
  let x := xmin 0 - 1
  let lo := a 1 - 1
  let hi := b 1 + 1
  have hxBound (p : Schoenflies.Plane) (hp : p ∈ A ∪ (L ∪ R)) : x + 1 ≤ p 0 := by
    have hh := isMinOn_iff.mp hxminBound p hp
    dsimp [x]
    linarith only [hh]
  have hleft : ∀ p ∈ A, x < p 0 := fun p hp =>
    lt_of_lt_of_le (by linarith) (hxBound p (Or.inl hp))
  have hLx : x + 1 ≤ pL 0 := hxBound pL (Or.inr (Or.inl hpL))
  have hRx : x + 1 ≤ pR 0 := hxBound pR (Or.inr (Or.inr hpR))
  have hKy (p : Schoenflies.Plane) (hp : p ∈ L ∪ R) : a 1 ≤ p 1 ∧ p 1 ≤ b 1 := by
    have hpAll : p ∈ L ∪ M ∪ R := hp.elim (fun hp => Or.inl (Or.inl hp)) Or.inr
    exact ⟨haLow.trans (hyMin p hpAll), (hyMax p hpAll).trans hbHigh⟩
  have hpLy := hKy pL (Or.inl hpL)
  have hpRy := hKy pR (Or.inr hpR)
  have hlo : lo < a 1 := by dsimp [lo]; linarith
  have hhi : b 1 < hi := by dsimp [hi]; linarith
  let J := A ∪ Schoenflies.poly (returnVertices a b x lo hi)
  have hJ : Schoenflies.IsSeparating J := Schoenflies.jordan_curve_theorem
    (isJordanCurve_with_return harc hstrip hab hlo hhi hleft)
  have hJK : Disjoint J (L ∪ R) := disjoint_curve_of_support_bounds harc hALR
    hab hlo hhi hleft (fun p hp => lt_of_lt_of_le (by linarith) (hxBound p (Or.inr hp))) hKy
  have hJright : Disjoint J (rightRay pR) := disjoint_curve_rightRay harc hARray
    hab hlo hhi hleft (by linarith only [hRx]) hpRy
  have hpRout : pR ∈ Schoenflies.outside J :=
    unbounded_connected_subset_outside hJ (isConnected_rightRay pR) hJright.symm
      (not_isBounded_rightRay pR) ⟨le_rfl, rfl⟩
  let z := Schoenflies.Plane.mk x (pL 1)
  let ell := Schoenflies.Plane.mk (x - 1 / 4) (pL 1)
  let right := Schoenflies.Plane.mk (x + 1 / 4) (pL 1)
  have hJlocal : J ∩ Schoenflies.Plane.openSquare z (1 / 2) =
      {p | p ∈ Schoenflies.Plane.openSquare z (1 / 2) ∧ p 0 = z 0} :=
    return_locally_vertical harc hab hlo hhi (by norm_num)
      (fun p hp => by linarith only [hxBound p (Or.inl hp)])
      (by dsimp [lo]; linarith only [hpLy.1])
      (by dsimp [hi]; linarith only [hpLy.2])
  have hLeftMiss : Disjoint (leftRay ell) J := by
    apply Set.disjoint_left.mpr
    intro p hpRay hpJ
    have hpLR : p ∈ leftRay pL := ⟨by
      change p 0 ≤ x - 1 / 4 ∧ p 1 = pL 1 at hpRay
      linarith only [hpRay.1, hLx], hpRay.2⟩
    have heq := curve_leftRay_unique harc hALray hab hlo hhi hleft hpLy hpJ hpLR
    have hx := congrArg (fun q : Schoenflies.Plane => q 0) heq
    change p 0 = x at hx
    change p 0 ≤ x - 1 / 4 ∧ p 1 = pL 1 at hpRay
    linarith only [hpRay.1, hx]
  have hellOut : ell ∈ Schoenflies.outside J :=
    unbounded_connected_subset_outside hJ (isConnected_leftRay ell) hLeftMiss
      (not_isBounded_leftRay ell) ⟨le_rfl, rfl⟩
  have htestBox (s : ℝ) (hs : -1 / 2 < s ∧ s < 1 / 2) :
      Schoenflies.Plane.mk (x + s) (pL 1) ∈ Schoenflies.Plane.openSquare z (1 / 2) := by
    rw [Schoenflies.Plane.openSquare_eq_inter]
    change (x - 1 / 2 < x + s ∧ x + s < x + 1 / 2) ∧
      (pL 1 - 1 / 2 < pL 1 ∧ pL 1 < pL 1 + 1 / 2)
    constructor <;> constructor <;> linarith only [hs.1, hs.2]
  have hellHalf : ell ∈ Schoenflies.Plane.openSquare z (1 / 2) ∩ {p | p 0 < z 0} :=
    ⟨by simpa only [ell, neg_div, sub_eq_add_neg] using htestBox (-1 / 4) (by norm_num),
      by change x - 1 / 4 < x; linarith⟩
  have hrightHalf : right ∈ Schoenflies.Plane.openSquare z (1 / 2) ∩ {p | z 0 < p 0} :=
    ⟨htestBox (1 / 4) (by norm_num), by change x < x + 1 / 4; linarith⟩
  have hrightIn : right ∈ Schoenflies.inside J := by
    rcases vertical_edge_opposite_sides hJ z (by norm_num : (0 : ℝ) < 1 / 2) hJlocal
      with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside (hl hellHalf) hellOut).elim
    · exact hr hrightHalf
  have hsegMiss : segment ℝ right pL ⊆ Jᶜ := by
    intro p hp hpJ
    have hx := coord_bounds_of_mem_segment hp 0
      ⟨le_rfl, by change x + 1 / 4 ≤ pL 0; linarith only [hLx]⟩
      ⟨by change x + 1 / 4 ≤ pL 0; linarith only [hLx], le_rfl⟩
    have hy := coord_bounds_of_mem_segment hp 1 (lo := pL 1) (hi := pL 1)
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    have hpLR : p ∈ leftRay pL := ⟨hx.2, le_antisymm hy.2 hy.1⟩
    have heq := curve_leftRay_unique harc hALray hab hlo hhi hleft hpLy hpJ hpLR
    have hpx := congrArg (fun q : Schoenflies.Plane => q 0) heq
    change p 0 = x at hpx
    have hxLower : x + 1 / 4 ≤ p 0 := hx.1
    linarith only [hxLower, hpx]
  have hpLin : pL ∈ Schoenflies.inside J :=
    Schoenflies.connectedComponentIn_subset_inside hrightIn
      ((convex_segment right pL).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ right pL) hsegMiss (right_mem_segment ℝ right pL))
  have hLinside : L ⊆ Schoenflies.inside J :=
    (hL.2.subset_connectedComponentIn hpL (fun p hp hpJ =>
      Set.disjoint_left.mp hJK hpJ (Or.inl hp))).trans
        (Schoenflies.connectedComponentIn_subset_inside hpLin)
  have hRoutside : R ⊆ Schoenflies.outside J :=
    (hR.2.subset_connectedComponentIn hpR (fun p hp hpJ =>
      Set.disjoint_left.mp hJK hpJ (Or.inr hp))).trans
        (Schoenflies.connectedComponentIn_subset_outside hpRout)
  exact Schoenflies.disjoint_inside_outside.mono hLinside hRoutside

end Tile.Geometry.RealPlane.Hopf
