/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.RealPlane.PolyPath
import Tile.Geometry.Planar.TwoEndedCutSides
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

/-!
# The lattice-to-real join

against PolyPath at
893bfcf3f; compiled unchanged.
Coordinates here are at the scale of the supplied integer grid.
-/

namespace Tile.Geometry.RealPlane

open Set Function Filter Topology
open scoped unitInterval Topology

noncomputable section

/-- Scale-one realization of the pair-based planar grid. -/
def pointToReal (p : Planar.Point) : Plane :=
  ((p.1 : ℝ), (p.2 : ℝ))

@[simp]
theorem pointToReal_fst (p : Planar.Point) :
    (pointToReal p).1 = (p.1 : ℝ) := rfl

@[simp]
theorem pointToReal_snd (p : Planar.Point) :
    (pointToReal p).2 = (p.2 : ℝ) := rfl

@[simp]
theorem pointToReal_ofPosition (p : Position 2) :
    pointToReal (Planar.Point.ofPosition p) = toReal p := rfl

/-- A closed vertical ray, including its lattice base point. -/
def closedVerticalRay (p : Planar.Point) (d : AxisSign) : Set Plane :=
  {x | x.1 = (p.1 : ℝ) ∧
    0 ≤ (d.coefficient : ℝ) * (x.2 - (p.2 : ℝ))}

/-- The union of the closed real segments of precisely the selected edges. -/
def gridEdgeCarrier (wall : Planar.UnitEdge → Prop) : Set Plane :=
  {x | ∃ e : Planar.UnitEdge, wall e ∧
    x ∈ segment ℝ (pointToReal e.base) (pointToReal e.tip)}

/-- The upper-right cell convention at lattice lines and lattice vertices. -/
def floorCell (x : Plane) : Planar.Cell := (⌊x.1⌋, ⌊x.2⌋)

/-- The real center of a unit dual cell. -/
def cellCenter (c : Planar.Cell) : Plane :=
  ((c.1 : ℝ) + 1 / 2, (c.2 : ℝ) + 1 / 2)

@[simp]
theorem floorCell_fst (x : Plane) : (floorCell x).1 = ⌊x.1⌋ := rfl

@[simp]
theorem floorCell_snd (x : Plane) : (floorCell x).2 = ⌊x.2⌋ := rfl

theorem closedVerticalRay_isClosed (p : Planar.Point) (d : AxisSign) :
    IsClosed (closedVerticalRay p d) := by
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_const
      (continuous_const.mul (continuous_snd.sub continuous_const)))

theorem segment_isClosed (a b : Plane) :
    IsClosed (segment ℝ a b) := by
  rw [← range_segmentPath]
  exact (isCompact_range (segmentPath a b).continuous).isClosed

theorem gridEdgeCarrier_congr {wall wall' : Planar.UnitEdge → Prop}
    (h : ∀ e, wall e ↔ wall' e) :
    gridEdgeCarrier wall = gridEdgeCarrier wall' := by
  ext x
  simp only [gridEdgeCarrier, Set.mem_ofPred_eq, h]

@[simp]
theorem floorCell_pointToReal (p : Planar.Point) :
    floorCell (pointToReal p) = p := by
  ext <;> simp [floorCell, pointToReal]

@[simp]
theorem floorCell_cellCenter (c : Planar.Cell) :
    floorCell (cellCenter c) = c := by
  apply Prod.ext
  · change ⌊(c.1 : ℝ) + 1 / 2⌋ = c.1
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  · change ⌊(c.2 : ℝ) + 1 / 2⌋ = c.2
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

theorem floor_lt_int {x : ℝ} {z : ℤ} (h : x < (z : ℝ)) :
    ⌊x⌋ < z := Int.floor_lt.mpr h

theorem int_lt_floor_add_one {x : ℝ} {z : ℤ} (h : (z : ℝ) < x) :
    z < ⌊x⌋ + 1 := by
  have hupper := Int.lt_floor_add_one x
  have hcast : (z : ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    exact h.trans hupper
  exact_mod_cast hcast


theorem pointToReal_injective : Function.Injective pointToReal := by
  intro p q h
  have hf : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
  have hs : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
  apply Prod.ext
  · exact_mod_cast hf
  · exact_mod_cast hs

theorem mem_horizontal_segment_iff (p : Planar.Point) (x : Plane) :
    x ∈ segment ℝ (pointToReal p) (pointToReal (p.1 + 1, p.2)) ↔
      x.2 = (p.2 : ℝ) ∧ (p.1 : ℝ) ≤ x.1 ∧ x.1 ≤ (p.1 : ℝ) + 1 := by
  simp only [pointToReal, Int.cast_add, Int.cast_one]
  rw [← Prod.image_mk_segment_left, segment_eq_Icc (by linarith)]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨rfl, hr.1, hr.2⟩
  · rintro ⟨hy, hlo, hhi⟩
    exact ⟨x.1, ⟨hlo, hhi⟩, Prod.ext rfl hy.symm⟩

theorem mem_vertical_segment_iff (p : Planar.Point) (x : Plane) :
    x ∈ segment ℝ (pointToReal p) (pointToReal (p.1, p.2 + 1)) ↔
      x.1 = (p.1 : ℝ) ∧ (p.2 : ℝ) ≤ x.2 ∧ x.2 ≤ (p.2 : ℝ) + 1 := by
  simp only [pointToReal, Int.cast_add, Int.cast_one]
  rw [← Prod.image_mk_segment_right, segment_eq_Icc (by linarith)]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨rfl, hr.1, hr.2⟩
  · rintro ⟨hx, hlo, hhi⟩
    exact ⟨x.2, ⟨hlo, hhi⟩, Prod.ext hx.symm rfl⟩

/-- An integer lattice point on a canonical unit segment is an endpoint. -/
theorem pointToReal_mem_unitEdge_segment_iff
    (e : Planar.UnitEdge) (p : Planar.Point) :
    pointToReal p ∈ segment ℝ (pointToReal e.base) (pointToReal e.tip) ↔
      p = e.base ∨ p = e.tip := by
  constructor
  · intro h
    cases e with
    | horizontal q =>
        have hh := (mem_horizontal_segment_iff q (pointToReal p)).mp h
        simp only [pointToReal] at hh
        have hy : p.2 = q.2 := by exact_mod_cast hh.1
        have hlo : q.1 ≤ p.1 := by exact_mod_cast hh.2.1
        have hhi : p.1 ≤ q.1 + 1 := by exact_mod_cast hh.2.2
        have hx : p.1 = q.1 ∨ p.1 = q.1 + 1 := by omega
        rcases hx with hx | hx
        · exact Or.inl (Prod.ext hx hy)
        · exact Or.inr (Prod.ext hx hy)
    | vertical q =>
        have hv := (mem_vertical_segment_iff q (pointToReal p)).mp h
        simp only [pointToReal] at hv
        have hx : p.1 = q.1 := by exact_mod_cast hv.1
        have hlo : q.2 ≤ p.2 := by exact_mod_cast hv.2.1
        have hhi : p.2 ≤ q.2 + 1 := by exact_mod_cast hv.2.2
        have hy : p.2 = q.2 ∨ p.2 = q.2 + 1 := by omega
        rcases hy with hy | hy
        · exact Or.inl (Prod.ext hx hy)
        · exact Or.inr (Prod.ext hx hy)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- Closed unit intervals with integer endpoints coincide or meet at a common endpoint. -/
private theorem integer_unitIntervals_intersection
    (a b : ℤ) (x : ℝ)
    (ha : (a : ℝ) ≤ x ∧ x ≤ (a : ℝ) + 1)
    (hb : (b : ℝ) ≤ x ∧ x ≤ (b : ℝ) + 1) :
    a = b ∨
      (x = (a : ℝ) ∧ a = b + 1) ∨
      (x = (b : ℝ) ∧ b = a + 1) := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hgap : a + 1 ≤ b := by omega
    have hgapReal : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hgap
    have heqReal : (b : ℝ) = (a : ℝ) + 1 := by
      linarith [ha.2, hb.1]
    have heq : b = a + 1 := by exact_mod_cast heqReal
    exact Or.inr (Or.inr ⟨by linarith [ha.2, hb.1], heq⟩)
  · exact Or.inl hab
  · have hgap : b + 1 ≤ a := by omega
    have hgapReal : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgap
    have heqReal : (a : ℝ) = (b : ℝ) + 1 := by
      linarith [ha.1, hb.2]
    have heq : a = b + 1 := by exact_mod_cast heqReal
    exact Or.inr (Or.inl ⟨by linarith [ha.1, hb.2], heq⟩)

/-- The real intersection classifier for canonical undirected unit edges. -/
theorem unitEdge_segment_intersection
    {e f : Planar.UnitEdge} {x : Plane}
    (he : x ∈ segment ℝ (pointToReal e.base) (pointToReal e.tip))
    (hf : x ∈ segment ℝ (pointToReal f.base) (pointToReal f.tip)) :
    e = f ∨
      ∃ p : Planar.Point, x = pointToReal p ∧
        (p = e.base ∨ p = e.tip) ∧
        (p = f.base ∨ p = f.tip) := by
  cases e with
  | horizontal p =>
      have hp := (mem_horizontal_segment_iff p x).mp he
      cases f with
      | horizontal q =>
          have hq := (mem_horizontal_segment_iff q x).mp hf
          have hy : p.2 = q.2 := by
            exact_mod_cast hp.1.symm.trans hq.1
          rcases integer_unitIntervals_intersection p.1 q.1 x.1 hp.2 hq.2 with
            hx | ⟨hx, hcoord⟩ | ⟨hx, hcoord⟩
          · exact Or.inl (congrArg Planar.UnitEdge.horizontal (Prod.ext hx hy))
          · refine Or.inr ⟨p, Prod.ext hx hp.1, Or.inl rfl, Or.inr ?_⟩
            exact Prod.ext hcoord hy
          · refine Or.inr ⟨q, Prod.ext hx hq.1, Or.inr ?_, Or.inl rfl⟩
            exact Prod.ext hcoord hy.symm
      | vertical q =>
          have hq := (mem_vertical_segment_iff q x).mp hf
          have hxlo : p.1 ≤ q.1 := by
            exact_mod_cast
              (show (p.1 : ℝ) ≤ (q.1 : ℝ) by linarith [hp.2.1, hq.1])
          have hxhi : q.1 ≤ p.1 + 1 := by
            exact_mod_cast
              (show (q.1 : ℝ) ≤ (p.1 : ℝ) + 1 by linarith [hp.2.2, hq.1])
          have hylo : q.2 ≤ p.2 := by
            exact_mod_cast
              (show (q.2 : ℝ) ≤ (p.2 : ℝ) by linarith [hq.2.1, hp.1])
          have hyhi : p.2 ≤ q.2 + 1 := by
            exact_mod_cast
              (show (p.2 : ℝ) ≤ (q.2 : ℝ) + 1 by linarith [hq.2.2, hp.1])
          have hxend : q.1 = p.1 ∨ q.1 = p.1 + 1 := by omega
          have hyend : p.2 = q.2 ∨ p.2 = q.2 + 1 := by omega
          refine Or.inr ⟨(q.1, p.2), Prod.ext hq.1 hp.1, ?_, ?_⟩
          · rcases hxend with hxend | hxend
            · exact Or.inl (Prod.ext hxend rfl)
            · exact Or.inr (Prod.ext hxend rfl)
          · rcases hyend with hyend | hyend
            · exact Or.inl (Prod.ext rfl hyend)
            · exact Or.inr (Prod.ext rfl hyend)
  | vertical p =>
      have hp := (mem_vertical_segment_iff p x).mp he
      cases f with
      | horizontal q =>
          have hq := (mem_horizontal_segment_iff q x).mp hf
          have hxlo : q.1 ≤ p.1 := by
            exact_mod_cast
              (show (q.1 : ℝ) ≤ (p.1 : ℝ) by linarith [hq.2.1, hp.1])
          have hxhi : p.1 ≤ q.1 + 1 := by
            exact_mod_cast
              (show (p.1 : ℝ) ≤ (q.1 : ℝ) + 1 by linarith [hq.2.2, hp.1])
          have hylo : p.2 ≤ q.2 := by
            exact_mod_cast
              (show (p.2 : ℝ) ≤ (q.2 : ℝ) by linarith [hp.2.1, hq.1])
          have hyhi : q.2 ≤ p.2 + 1 := by
            exact_mod_cast
              (show (q.2 : ℝ) ≤ (p.2 : ℝ) + 1 by linarith [hp.2.2, hq.1])
          have hxend : p.1 = q.1 ∨ p.1 = q.1 + 1 := by omega
          have hyend : q.2 = p.2 ∨ q.2 = p.2 + 1 := by omega
          refine Or.inr ⟨(p.1, q.2), Prod.ext hp.1 hq.1, ?_, ?_⟩
          · rcases hyend with hyend | hyend
            · exact Or.inl (Prod.ext rfl hyend)
            · exact Or.inr (Prod.ext rfl hyend)
          · rcases hxend with hxend | hxend
            · exact Or.inl (Prod.ext hxend rfl)
            · exact Or.inr (Prod.ext hxend rfl)
      | vertical q =>
          have hq := (mem_vertical_segment_iff q x).mp hf
          have hx : p.1 = q.1 := by
            exact_mod_cast hp.1.symm.trans hq.1
          rcases integer_unitIntervals_intersection p.2 q.2 x.2 hp.2 hq.2 with
            hy | ⟨hy, hcoord⟩ | ⟨hy, hcoord⟩
          · exact Or.inl (congrArg Planar.UnitEdge.vertical (Prod.ext hx hy))
          · refine Or.inr ⟨p, Prod.ext hp.1 hy, Or.inl rfl, Or.inr ?_⟩
            exact Prod.ext hx hcoord
          · refine Or.inr ⟨q, Prod.ext hq.1 hy, Or.inr ?_, Or.inl rfl⟩
            exact Prod.ext hx.symm hcoord

/-- An intersection away from the first edge's endpoints forces equality of the edges. -/
theorem unitEdge_eq_of_interior_intersection
    {e f : Planar.UnitEdge} {x : Plane}
    (he : x ∈ segment ℝ (pointToReal e.base) (pointToReal e.tip))
    (hf : x ∈ segment ℝ (pointToReal f.base) (pointToReal f.tip))
    (hbase : x ≠ pointToReal e.base)
    (htip : x ≠ pointToReal e.tip) :
    e = f := by
  rcases unitEdge_segment_intersection he hf with h | ⟨p, hxp, hp, _⟩
  · exact h
  · rcases hp with rfl | rfl
    · exact (hbase hxp).elim
    · exact (htip hxp).elim

theorem unitEdge_segment_eq_of_traverses
    (e : Planar.UnitEdge) {a b : Planar.Point} (h : e.Traverses a b) :
    segment ℝ (pointToReal a) (pointToReal b) =
      segment ℝ (pointToReal e.base) (pointToReal e.tip) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _

theorem pointToReal_mem_unitStep_segment_iff
    {a b : Planar.Point} (hab : Planar.UnitStep a b) (p : Planar.Point) :
    pointToReal p ∈ segment ℝ (pointToReal a) (pointToReal b) ↔
      p = a ∨ p = b := by
  obtain ⟨e, he⟩ := Planar.UnitEdge.exists_traverses hab
  rw [unitEdge_segment_eq_of_traverses e he,
    pointToReal_mem_unitEdge_segment_iff]
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact or_comm

/-- The classifier in oriented endpoint form, for arbitrary unit lattice steps. -/
theorem unitStep_segment_intersection
    {a b c d : Planar.Point} {x : Plane}
    (hab : Planar.UnitStep a b) (hcd : Planar.UnitStep c d)
    (hx : x ∈ segment ℝ (pointToReal a) (pointToReal b))
    (hy : x ∈ segment ℝ (pointToReal c) (pointToReal d)) :
    ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∨
      ∃ p : Planar.Point, x = pointToReal p ∧
        (p = a ∨ p = b) ∧ (p = c ∨ p = d) := by
  obtain ⟨e, he⟩ := Planar.UnitEdge.exists_traverses hab
  obtain ⟨f, hf⟩ := Planar.UnitEdge.exists_traverses hcd
  rw [unitEdge_segment_eq_of_traverses e he] at hx
  rw [unitEdge_segment_eq_of_traverses f hf] at hy
  rcases unitEdge_segment_intersection hx hy with hsame | ⟨p, hp, hpe, hpf⟩
  · subst f
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      first
      | exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inl (Or.inr ⟨rfl, rfl⟩)
  · refine Or.inr ⟨p, hp, ?_, ?_⟩
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpe
      · exact hpe.symm
    · rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpf
      · exact hpf.symm

theorem toReal_mem_adjacent_segment_iff
    {a b : Position 2} (hab : Adjacent a b) (p : Position 2) :
    toReal p ∈ segment ℝ (toReal a) (toReal b) ↔ p = a ∨ p = b := by
  have h :=
    pointToReal_mem_unitStep_segment_iff
      (Planar.unitStep_ofPosition_iff.mpr hab) (Planar.Point.ofPosition p)
  constructor
  · intro hp
    rcases h.mp hp with hpa | hpb
    · exact Or.inl (Planar.Point.ofPosition_injective hpa)
    · exact Or.inr (Planar.Point.ofPosition_injective hpb)
  · rintro (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

theorem adjacent_segment_intersection
    {a b c d : Position 2} {x : Plane}
    (hab : Adjacent a b) (hcd : Adjacent c d)
    (hx : x ∈ segment ℝ (toReal a) (toReal b))
    (hy : x ∈ segment ℝ (toReal c) (toReal d)) :
    ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∨
      (x = toReal a ∨ x = toReal b) ∧
        (x = toReal c ∨ x = toReal d) := by
  rcases unitStep_segment_intersection
      (Planar.unitStep_ofPosition_iff.mpr hab)
      (Planar.unitStep_ofPosition_iff.mpr hcd) hx hy with
    hsame | ⟨p, hp, hleft, hright⟩
  · left
    rcases hsame with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl
        ⟨Planar.Point.ofPosition_injective hac,
          Planar.Point.ofPosition_injective hbd⟩
    · exact Or.inr
        ⟨Planar.Point.ofPosition_injective had,
          Planar.Point.ofPosition_injective hbc⟩
  · right
    constructor
    · rcases hleft with hleft | hleft
      · left
        simpa only [hleft, pointToReal_ofPosition] using hp
      · right
        simpa only [hleft, pointToReal_ofPosition] using hp
    · rcases hright with hright | hright
      · left
        simpa only [hright, pointToReal_ofPosition] using hp
      · right
        simpa only [hright, pointToReal_ofPosition] using hp

/-- Excluding the initial endpoint from the second edge leaves only the other endpoint. -/
private theorem adjacent_segment_intersection_right
    {a b c d : Position 2} {x : Plane}
    (hab : Adjacent a b) (hcd : Adjacent c d)
    (hx : x ∈ segment ℝ (toReal a) (toReal b))
    (hy : x ∈ segment ℝ (toReal c) (toReal d))
    (hac : a ≠ c) (had : a ≠ d) :
    x = toReal b := by
  rcases adjacent_segment_intersection hab hcd hx hy with
    (⟨hac', _⟩ | ⟨had', _⟩) | ⟨hleft, hright⟩
  · exact (hac hac').elim
  · exact (had had').elim
  · rcases hleft with hleft | hleft
    · rcases hright with hright | hright
      · exact (hac (toReal_injective (hleft.symm.trans hright))).elim
      · exact (had (toReal_injective (hleft.symm.trans hright))).elim
    · exact hleft

/-- A first unit segment meets a lattice chain omitting its initial vertex only at its end. -/
private theorem segment_polyCarrier_intersection_endpoint
    {a b : Position 2} (hab : Adjacent a b) :
    ∀ (c : Position 2) (rest : List (Position 2)),
      (c :: rest).IsChain Adjacent →
      a ∉ c :: rest →
      ∀ {x : Plane},
        x ∈ segment ℝ (toReal a) (toReal b) →
        x ∈ polyCarrier (toReal c) (rest.map toReal) →
        x = toReal b
  | c, [], _, havoid, x, hx, hy => by
      have hxc : x = toReal c := by simpa [polyCarrier] using hy
      rw [hxc] at hx
      rcases (toReal_mem_adjacent_segment_iff hab c).mp hx with hca | hcb
      · exfalso
        apply havoid
        simp [hca]
      · exact hxc.trans (congrArg toReal hcb)
  | c, [d], hchain, havoid, x, hx, hy => by
      have hcd : Adjacent c d := (List.isChain_cons_cons.mp hchain).1
      have hac : a ≠ c := fun h => havoid (by simp [h])
      have had : a ≠ d := fun h => havoid (by simp [h])
      apply adjacent_segment_intersection_right hab hcd hx
        (by simpa [polyCarrier] using hy) hac had
  | c, d :: e :: rest, hchain, havoid, x, hx, hy => by
      have hcd : Adjacent c d := (List.isChain_cons_cons.mp hchain).1
      have htail : (d :: e :: rest).IsChain Adjacent :=
        (List.isChain_cons_cons.mp hchain).2
      have hac : a ≠ c := fun h => havoid (by simp [h])
      have had : a ≠ d := fun h => havoid (by simp [h])
      change x ∈ segment ℝ (toReal c) (toReal d) ∪
        polyCarrier (toReal d) ((e :: rest).map toReal) at hy
      rcases hy with hy | hy
      · exact adjacent_segment_intersection_right hab hcd hx hy hac had
      · apply segment_polyCarrier_intersection_endpoint hab d (e :: rest)
          htail (fun h => havoid (List.mem_cons_of_mem _ h)) hx hy

/-- Unit adjacency and discrete simplicity imply the recursive real simplicity condition. -/
theorem simplePolyline_of_chain_nodup (a : Position 2) :
    ∀ rest : List (Position 2),
      (a :: rest).IsChain Adjacent →
      (a :: rest).Nodup →
      SimplePolyline (toReal a) (rest.map toReal)
  | [], _, _ => by
      trivial
  | [b], hchain, _ => by
      have hab : Adjacent a b := (List.isChain_cons_cons.mp hchain).1
      change toReal a ≠ toReal b
      exact fun h => hab.ne (toReal_injective h)
  | b :: c :: rest, hchain, hnodup => by
      have hpair := List.isChain_cons_cons.mp hchain
      have hdistinct := List.nodup_cons.mp hnodup
      change toReal a ≠ toReal b ∧
        Set.range (segmentPath (toReal a) (toReal b)) ∩
            Set.range (polyPath (toReal b) ((c :: rest).map toReal)) =
          ({toReal b} : Set Plane) ∧
        SimplePolyline (toReal b) ((c :: rest).map toReal)
      refine ⟨fun h => hpair.1.ne (toReal_injective h), ?_,
        simplePolyline_of_chain_nodup b (c :: rest) hpair.2 hdistinct.2⟩
      apply Set.ext
      intro x
      constructor
      · rintro ⟨hx, hy⟩
        apply Set.mem_singleton_iff.mpr
        apply segment_polyCarrier_intersection_endpoint hpair.1 b (c :: rest)
          hpair.2 hdistinct.1
        · simpa only [range_segmentPath] using hx
        · simpa only [range_polyPath] using hy
      · intro hx
        have hxb : x = toReal b := Set.mem_singleton_iff.mp hx
        subst x
        constructor
        · exact ⟨1, (segmentPath (toReal a) (toReal b)).target⟩
        · exact ⟨0, (polyPath (toReal b) ((c :: rest).map toReal)).source⟩

namespace SimpleLatticePolyline

/-- The canonical embedding of every simple nontrivial lattice polyline is injective. -/
theorem embedding_injective (P : SimpleLatticePolyline) :
    Function.Injective P.embedding :=
  P.embedding_injective_of_simple
    (simplePolyline_of_chain_nodup P.first P.rest P.chain P.nodup)

end SimpleLatticePolyline


theorem pointToReal_mem_gridEdgeCarrier_iff
    (wall : Planar.UnitEdge → Prop) (p : Planar.Point) :
    pointToReal p ∈ gridEdgeCarrier wall ↔
      ∃ e : Planar.UnitEdge, wall e ∧ (e.base = p ∨ e.tip = p) := by
  constructor
  · rintro ⟨e, he, hp⟩
    refine ⟨e, he, ?_⟩
    rcases (pointToReal_mem_unitEdge_segment_iff e p).mp hp with hbase | htip
    · exact Or.inl hbase.symm
    · exact Or.inr htip.symm
  · rintro ⟨e, he, hp⟩
    refine ⟨e, he, (pointToReal_mem_unitEdge_segment_iff e p).mpr ?_⟩
    exact hp.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

theorem cellCenter_not_mem_gridEdgeCarrier
    (wall : Planar.UnitEdge → Prop) (c : Planar.Cell) :
    cellCenter c ∉ gridEdgeCarrier wall := by
  rintro ⟨e, he, hx⟩
  cases e with
  | horizontal p =>
      have h := (mem_horizontal_segment_iff p (cellCenter c)).mp hx
      have heq : (c.2 : ℝ) + 1 / 2 = (p.2 : ℝ) := h.1
      have hf : ⌊(c.2 : ℝ) + 1 / 2⌋ = c.2 :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have hc : c.2 = p.2 := by
        rw [heq, Int.floor_intCast] at hf
        exact hf.symm
      have hcast : (c.2 : ℝ) = (p.2 : ℝ) := by exact_mod_cast hc
      linarith
  | vertical p =>
      have h := (mem_vertical_segment_iff p (cellCenter c)).mp hx
      have heq : (c.1 : ℝ) + 1 / 2 = (p.1 : ℝ) := h.1
      have hf : ⌊(c.1 : ℝ) + 1 / 2⌋ = c.1 :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have hc : c.1 = p.1 := by
        rw [heq, Int.floor_intCast] at hf
        exact hf.symm
      have hcast : (c.1 : ℝ) = (p.1 : ℝ) := by exact_mod_cast hc
      linarith


private theorem real_ne_int_of_unit_interval
    (a b : ℤ) (r : ℝ) (hlo : (a : ℝ) < r)
    (hhi : r < (a : ℝ) + 1) : r ≠ (b : ℝ) := by
  intro h
  have hab : a < b := by exact_mod_cast (hlo.trans_eq h)
  have hbaReal : (b : ℝ) < (a : ℝ) + 1 := by simpa only [h] using hhi
  have hba : b < a + 1 := by exact_mod_cast hbaReal
  omega

private theorem not_mem_gridEdgeCarrier_of_cellInterior
    (wall : Planar.UnitEdge → Prop) (c : Planar.Cell) (x : Plane)
    (hx : (c.1 : ℝ) < x.1 ∧ x.1 < (c.1 : ℝ) + 1)
    (hy : (c.2 : ℝ) < x.2 ∧ x.2 < (c.2 : ℝ) + 1) :
    x ∉ gridEdgeCarrier wall := by
  rintro ⟨e, _, hm⟩
  cases e with
  | horizontal p =>
      change x ∈ segment ℝ (pointToReal p)
        (pointToReal (p.1 + 1, p.2)) at hm
      exact (real_ne_int_of_unit_interval c.2 p.2 x.2 hy.1 hy.2)
        ((mem_horizontal_segment_iff p x).mp hm).1
  | vertical p =>
      change x ∈ segment ℝ (pointToReal p)
        (pointToReal (p.1, p.2 + 1)) at hm
      exact (real_ne_int_of_unit_interval c.1 p.1 x.1 hx.1 hx.2)
        ((mem_vertical_segment_iff p x).mp hm).1

private noncomputable def coordinateStar (r : ℝ) : Set ℝ :=
  if r = (⌊r⌋ : ℝ) then
    Set.Ioo ((⌊r⌋ : ℝ) - 1) ((⌊r⌋ : ℝ) + 1)
  else
    Set.Ioo (⌊r⌋ : ℝ) ((⌊r⌋ : ℝ) + 1)

private theorem coordinateStar_isOpen (r : ℝ) :
    IsOpen (coordinateStar r) := by
  unfold coordinateStar
  split_ifs <;> exact isOpen_Ioo

private theorem mem_coordinateStar_self (r : ℝ) :
    r ∈ coordinateStar r := by
  have hlo := Int.floor_le r
  have hhi := Int.lt_floor_add_one r
  unfold coordinateStar
  split_ifs with h
  · constructor <;> linarith
  · exact ⟨lt_of_le_of_ne hlo (Ne.symm h), hhi⟩

private theorem mem_coordinateStar_floor {r s : ℝ}
    (h : s ∈ coordinateStar r) :
    ⌊s⌋ = ⌊r⌋ ∨ (⌊s⌋ = ⌊r⌋ - 1 ∧ r = (⌊r⌋ : ℝ)) := by
  unfold coordinateStar at h
  split_ifs at h with hr
  · have hlo : ⌊r⌋ - 1 ≤ ⌊s⌋ := Int.le_floor.mpr (by simpa using h.1.le)
    have hhi : ⌊s⌋ < ⌊r⌋ + 1 := Int.floor_lt.mpr (by simpa using h.2)
    by_cases heq : ⌊s⌋ = ⌊r⌋
    · exact Or.inl heq
    · exact Or.inr ⟨by omega, hr⟩
  · exact Or.inl (Int.floor_eq_iff.mpr ⟨h.1.le, h.2⟩)

/-- Non-wall edge compatibility makes the floor-cell label locally constant off the wall. -/
theorem floorLabel_isLocallyConstant_gridEdgeCarrier
    (wall : Planar.UnitEdge → Prop) (label : Planar.Cell → ZMod 2)
    (hcompat : ∀ e, ¬wall e → label e.flankHi = label e.flankLo) :
    IsLocallyConstant
      (fun x : {x : Plane // x ∉ gridEdgeCarrier wall} =>
        label (floorCell x.1)) := by
  refine (IsLocallyConstant.iff_exists_open _).2 ?_
  intro x
  refine ⟨{y | y.1.1 ∈ coordinateStar x.1.1 ∧
      y.1.2 ∈ coordinateStar x.1.2}, ?_, ?_, ?_⟩
  · exact
      ((coordinateStar_isOpen x.1.1).preimage
        (continuous_fst.comp continuous_subtype_val)).inter
      ((coordinateStar_isOpen x.1.2).preimage
        (continuous_snd.comp continuous_subtype_val))
  · exact ⟨mem_coordinateStar_self _, mem_coordinateStar_self _⟩
  · intro y hy
    have west (hcol : x.1.1 = (⌊x.1.1⌋ : ℝ)) :
        label (⌊x.1.1⌋ - 1, ⌊x.1.2⌋) =
          label (⌊x.1.1⌋, ⌊x.1.2⌋) := by
      have he : ¬wall (.vertical (floorCell x.1)) := by
        intro he
        apply x.2
        refine ⟨.vertical (floorCell x.1), he, ?_⟩
        apply (mem_vertical_segment_iff (floorCell x.1) x.1).mpr
        exact ⟨hcol, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
      simpa only [Planar.UnitEdge.flankHi, Planar.UnitEdge.flankLo, floorCell]
        using (hcompat (.vertical (floorCell x.1)) he).symm
    have south (hrow : x.1.2 = (⌊x.1.2⌋ : ℝ)) :
        label (⌊x.1.1⌋, ⌊x.1.2⌋ - 1) =
          label (⌊x.1.1⌋, ⌊x.1.2⌋) := by
      have he : ¬wall (.horizontal (floorCell x.1)) := by
        intro he
        apply x.2
        refine ⟨.horizontal (floorCell x.1), he, ?_⟩
        apply (mem_horizontal_segment_iff (floorCell x.1) x.1).mpr
        exact ⟨hrow, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
      simpa only [Planar.UnitEdge.flankHi, Planar.UnitEdge.flankLo, floorCell]
        using (hcompat (.horizontal (floorCell x.1)) he).symm
    have southwest (hcol : x.1.1 = (⌊x.1.1⌋ : ℝ))
        (hrow : x.1.2 = (⌊x.1.2⌋ : ℝ)) :
        label (⌊x.1.1⌋ - 1, ⌊x.1.2⌋ - 1) =
          label (⌊x.1.1⌋, ⌊x.1.2⌋) := by
      let e : Planar.UnitEdge := .horizontal (⌊x.1.1⌋ - 1, ⌊x.1.2⌋)
      have he : ¬wall e := by
        intro he
        apply x.2
        refine ⟨e, he, ?_⟩
        apply (mem_horizontal_segment_iff
          (⌊x.1.1⌋ - 1, ⌊x.1.2⌋) x.1).mpr
        refine ⟨hrow, ?_, ?_⟩ <;> push_cast <;> linarith
      have hbottom :
          label (⌊x.1.1⌋ - 1, ⌊x.1.2⌋ - 1) =
            label (⌊x.1.1⌋ - 1, ⌊x.1.2⌋) := by
        simpa only [e, Planar.UnitEdge.flankHi, Planar.UnitEdge.flankLo]
          using (hcompat e he).symm
      exact hbottom.trans (west hcol)
    change label (⌊y.1.1⌋, ⌊y.1.2⌋) =
      label (⌊x.1.1⌋, ⌊x.1.2⌋)
    rcases mem_coordinateStar_floor hy.1 with hcol | ⟨hcol, hintcol⟩
    · rcases mem_coordinateStar_floor hy.2 with hrow | ⟨hrow, hintrow⟩
      · rw [hcol, hrow]
      · rw [hcol, hrow]
        exact south hintrow
    · rcases mem_coordinateStar_floor hy.2 with hrow | ⟨hrow, hintrow⟩
      · rw [hcol, hrow]
        exact west hintcol
      · rw [hcol, hrow]
        exact southwest hintcol hintrow

private theorem toward_half_mem_open (a : ℤ) (r t : ℝ)
    (hlo : (a : ℝ) ≤ r) (hhi : r < (a : ℝ) + 1)
    (ht : 0 < t) (htop : t ≤ 1) :
    (a : ℝ) < (1 - t) * r + t * ((a : ℝ) + 1 / 2) ∧
      (1 - t) * r + t * ((a : ℝ) + 1 / 2) < (a : ℝ) + 1 := by
  have hnonneg : 0 ≤ 1 - t := sub_nonneg.mpr htop
  have hloMul := mul_nonneg hnonneg (sub_nonneg.mpr hlo)
  have hhiMul := mul_nonneg hnonneg (sub_nonneg.mpr hhi.le)
  constructor <;> nlinarith

/-- The straight path to the floor-cell center lies in the open cell after its start. -/
theorem joined_floorCellCenter_gridEdgeCarrier
    (wall : Planar.UnitEdge → Prop) {x : Plane}
    (hx : x ∉ gridEdgeCarrier wall) :
    JoinedIn (gridEdgeCarrier wall)ᶜ x (cellCenter (floorCell x)) := by
  refine ⟨segmentPath x (cellCenter (floorCell x)), ?_⟩
  intro t
  change AffineMap.lineMap x (cellCenter (floorCell x)) (t : ℝ) ∉
    gridEdgeCarrier wall
  by_cases ht : (t : ℝ) = 0
  · rw [ht, AffineMap.lineMap_apply_zero]
    exact hx
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
  apply not_mem_gridEdgeCarrier_of_cellInterior wall (floorCell x)
  · simp only [AffineMap.fst_lineMap, AffineMap.lineMap_apply_ring,
      cellCenter, floorCell]
    exact toward_half_mem_open ⌊x.1⌋ x.1 (t : ℝ)
      (Int.floor_le _) (Int.lt_floor_add_one _) htpos t.2.2
  · simp only [AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring,
      cellCenter, floorCell]
    exact toward_half_mem_open ⌊x.2⌋ x.2 (t : ℝ)
      (Int.floor_le _) (Int.lt_floor_add_one _) htpos t.2.2

private theorem int_eq_of_midpoint_bounds {a b : ℤ}
    (hlo : (b : ℝ) ≤ (a : ℝ) + 1 / 2)
    (hhi : (a : ℝ) + 1 / 2 ≤ (b : ℝ) + 1) : b = a := by
  have hbaReal : (b : ℝ) < (a : ℝ) + 1 := by linarith
  have habReal : (a : ℝ) < (b : ℝ) + 1 := by linarith
  have hba : b < a + 1 := by exact_mod_cast hbaReal
  have hab : a < b + 1 := by exact_mod_cast habReal
  omega

private theorem int_eq_of_centered_half_bounds {a b : ℤ}
    (hlo : (a : ℝ) - 1 / 2 ≤ (b : ℝ))
    (hhi : (b : ℝ) ≤ (a : ℝ) + 1 / 2) : b = a := by
  have hloReal : (a : ℝ) - 1 < (b : ℝ) := by linarith
  have hhiReal : (b : ℝ) < (a : ℝ) + 1 := by linarith
  have hloInt : a - 1 < b := by exact_mod_cast hloReal
  have hhiInt : b < a + 1 := by exact_mod_cast hhiReal
  omega

private theorem avoid_horizontal_midpoint_strip
    (wall : Planar.UnitEdge → Prop) (p : Planar.Point)
    (he : ¬wall (.horizontal p)) (x : Plane)
    (hx : x.1 = (p.1 : ℝ) + 1 / 2)
    (hy : (p.2 : ℝ) - 1 / 2 ≤ x.2 ∧ x.2 ≤ (p.2 : ℝ) + 1 / 2) :
    x ∉ gridEdgeCarrier wall := by
  rintro ⟨e, hw, hm⟩
  cases e with
  | horizontal q =>
      change x ∈ segment ℝ (pointToReal q)
        (pointToReal (q.1 + 1, q.2)) at hm
      obtain ⟨hrow, hlo, hhi⟩ := (mem_horizontal_segment_iff q x).mp hm
      have hcol : q.1 = p.1 := int_eq_of_midpoint_bounds
        (by linarith) (by linarith)
      have hrow' : q.2 = p.2 := int_eq_of_centered_half_bounds
        (by linarith [hy.1]) (by linarith [hy.2])
      have hq : q = p := Prod.ext hcol hrow'
      subst q
      exact he hw
  | vertical q =>
      change x ∈ segment ℝ (pointToReal q)
        (pointToReal (q.1, q.2 + 1)) at hm
      exact (real_ne_int_of_unit_interval p.1 q.1 x.1
        (by linarith) (by linarith))
        ((mem_vertical_segment_iff q x).mp hm).1

private theorem avoid_vertical_midpoint_strip
    (wall : Planar.UnitEdge → Prop) (p : Planar.Point)
    (he : ¬wall (.vertical p)) (x : Plane)
    (hx : (p.1 : ℝ) - 1 / 2 ≤ x.1 ∧ x.1 ≤ (p.1 : ℝ) + 1 / 2)
    (hy : x.2 = (p.2 : ℝ) + 1 / 2) :
    x ∉ gridEdgeCarrier wall := by
  rintro ⟨e, hw, hm⟩
  cases e with
  | horizontal q =>
      change x ∈ segment ℝ (pointToReal q)
        (pointToReal (q.1 + 1, q.2)) at hm
      exact (real_ne_int_of_unit_interval p.2 q.2 x.2
        (by linarith) (by linarith))
        ((mem_horizontal_segment_iff q x).mp hm).1
  | vertical q =>
      change x ∈ segment ℝ (pointToReal q)
        (pointToReal (q.1, q.2 + 1)) at hm
      obtain ⟨hcol, hlo, hhi⟩ := (mem_vertical_segment_iff q x).mp hm
      have hcol' : q.1 = p.1 := int_eq_of_centered_half_bounds
        (by linarith [hx.1]) (by linarith [hx.2])
      have hrow : q.2 = p.2 := int_eq_of_midpoint_bounds
        (by linarith) (by linarith)
      have hq : q = p := Prod.ext hcol' hrow
      subst q
      exact he hw

/-- The straight center-to-center path crosses only the specified non-wall edge. -/
theorem joined_cellCenters_across_gridEdgeCarrier
    (wall : Planar.UnitEdge → Prop) (e : Planar.UnitEdge)
    (he : ¬wall e) :
    JoinedIn (gridEdgeCarrier wall)ᶜ
      (cellCenter e.flankLo) (cellCenter e.flankHi) := by
  refine ⟨segmentPath (cellCenter e.flankLo) (cellCenter e.flankHi), ?_⟩
  intro t
  change AffineMap.lineMap (cellCenter e.flankLo) (cellCenter e.flankHi)
    (t : ℝ) ∉ gridEdgeCarrier wall
  cases e with
  | horizontal p =>
      apply avoid_horizontal_midpoint_strip wall p he
      · simp only [AffineMap.fst_lineMap, AffineMap.lineMap_apply_ring,
          Planar.UnitEdge.flankLo, Planar.UnitEdge.flankHi, cellCenter]
        ring
      · simp only [AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring,
          Planar.UnitEdge.flankLo, Planar.UnitEdge.flankHi, cellCenter,
          Int.cast_sub, Int.cast_one]
        constructor <;> nlinarith [t.2.1, t.2.2]
  | vertical p =>
      apply avoid_vertical_midpoint_strip wall p he
      · simp only [AffineMap.fst_lineMap, AffineMap.lineMap_apply_ring,
          Planar.UnitEdge.flankLo, Planar.UnitEdge.flankHi, cellCenter,
          Int.cast_sub, Int.cast_one]
        constructor <;> nlinarith [t.2.1, t.2.2]
      · simp only [AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring,
          Planar.UnitEdge.flankLo, Planar.UnitEdge.flankHi, cellCenter]
        ring


/-- Unit-time affine interpolation of a doubly infinite lattice sequence. -/
noncomputable def gridInterpolation (f : ℤ → Planar.Point) (t : ℝ) : Plane :=
  AffineMap.lineMap (pointToReal (f ⌊t⌋)) (pointToReal (f (⌊t⌋ + 1)))
    (t - (⌊t⌋ : ℝ))

/-- The affine formula on each closed integer interval includes both endpoints. -/
theorem gridInterpolation_eq_piece (f : ℤ → Planar.Point) (k : ℤ)
    {t : ℝ} (hlo : (k : ℝ) ≤ t) (hhi : t ≤ (k : ℝ) + 1) :
    gridInterpolation f t =
      AffineMap.lineMap (pointToReal (f k)) (pointToReal (f (k + 1)))
        (t - (k : ℝ)) := by
  by_cases hend : t = (k : ℝ) + 1
  · have hend' : t = ((k + 1 : ℤ) : ℝ) := by simpa using hend
    rw [hend']
    have hparam : ((k + 1 : ℤ) : ℝ) - (k : ℝ) = 1 := by
      push_cast
      ring
    simp only [gridInterpolation, Int.floor_intCast, sub_self,
      AffineMap.lineMap_apply_zero, hparam, AffineMap.lineMap_apply_one]
  · have hlt : t < (k : ℝ) + 1 := by
      rcases lt_or_eq_of_le hhi with hstrict | heq
      · exact hstrict
      · exact (hend heq).elim
    have hfloor : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hlo, hlt⟩
    rw [gridInterpolation, hfloor]

/-- The closed integer unit intervals form a locally finite cover of the real line. -/
theorem locallyFinite_integerIntervals :
    LocallyFinite (fun k : ℤ => Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro x
  refine ⟨Ioo (x - 1) (x + 1),
    Ioo_mem_nhds (by linarith) (by linarith),
    (Set.finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset ?_⟩
  rintro k ⟨y, ⟨hky, hyk⟩, ⟨hxy, hyx⟩⟩
  have hfloor := Int.floor_le x
  have hceil := Int.lt_floor_add_one x
  constructor
  · have h : (((⌊x⌋ - 2 : ℤ)) : ℝ) ≤ (k : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  · have h : (k : ℝ) ≤ (((⌊x⌋ + 2 : ℤ)) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h

/-- Agreement at integer endpoints glues the affine pieces continuously. -/
theorem gridInterpolation_continuous (f : ℤ → Planar.Point) :
    Continuous (gridInterpolation f) := by
  have hcover : (⋃ k : ℤ, Icc (k : ℝ) ((k : ℝ) + 1)) = univ := by
    ext t
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    exact ⟨⌊t⌋, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  refine locallyFinite_integerIntervals.continuous hcover
    (fun _ => isClosed_Icc) ?_
  intro k
  have hc : Continuous (fun t : ℝ =>
      AffineMap.lineMap (pointToReal (f k)) (pointToReal (f (k + 1)))
        (t - (k : ℝ))) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  exact hc.continuousOn.congr
    (fun t ht => gridInterpolation_eq_piece f k ht.1 ht.2)

/-- Each value belongs to the segment selected by the floor of its parameter. -/
theorem gridInterpolation_mem_piece (f : ℤ → Planar.Point) (t : ℝ) :
    gridInterpolation f t ∈
      segment ℝ (pointToReal (f ⌊t⌋)) (pointToReal (f (⌊t⌋ + 1))) := by
  rw [segment_eq_image_lineMap]
  refine ⟨t - (⌊t⌋ : ℝ), ⟨?_, ?_⟩, rfl⟩
  · linarith [Int.floor_le t]
  · linarith [Int.lt_floor_add_one t]

/-- Every complete edge, including its right endpoint, is in the interpolation's range. -/
theorem range_gridInterpolation (f : ℤ → Planar.Point) :
    Set.range (gridInterpolation f) =
      ⋃ k : ℤ, segment ℝ (pointToReal (f k)) (pointToReal (f (k + 1))) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨⌊t⌋, gridInterpolation_mem_piece f t⟩
  · intro hx
    obtain ⟨k, hx⟩ := mem_iUnion.mp hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    refine ⟨(k : ℝ) + u, ?_⟩
    rw [gridInterpolation_eq_piece f k (by linarith [hu.1])
      (by linarith [hu.2])]
    congr 1
    ring

/-- A floor-selected half-open edge never realizes its right endpoint. -/
theorem gridInterpolation_ne_next (f : ℤ → Planar.Point)
    (hstep : ∀ k, Planar.UnitStep (f k) (f (k + 1))) (t : ℝ) :
    gridInterpolation f t ≠ pointToReal (f (⌊t⌋ + 1)) := by
  intro h
  have hne : pointToReal (f ⌊t⌋) ≠ pointToReal (f (⌊t⌋ + 1)) :=
    fun heq => (hstep ⌊t⌋).ne (pointToReal_injective heq)
  change AffineMap.lineMap (pointToReal (f ⌊t⌋))
    (pointToReal (f (⌊t⌋ + 1))) (t - (⌊t⌋ : ℝ)) =
      pointToReal (f (⌊t⌋ + 1)) at h
  have hparam := (AffineMap.lineMap_eq_right_iff.mp h).resolve_left hne
  linarith [Int.lt_floor_add_one t]

/-- A simple doubly infinite unit-grid sequence has an injective real interpolation. -/
theorem gridInterpolation_injective (f : ℤ → Planar.Point)
    (hstep : ∀ k, Planar.UnitStep (f k) (f (k + 1)))
    (hinj : Function.Injective f) : Function.Injective (gridInterpolation f) := by
  intro s t hst
  have hs := gridInterpolation_mem_piece f s
  have ht : gridInterpolation f s ∈
      segment ℝ (pointToReal (f ⌊t⌋)) (pointToReal (f (⌊t⌋ + 1))) := by
    rw [hst]
    exact gridInterpolation_mem_piece f t
  have hfloor : ⌊s⌋ = ⌊t⌋ := by
    rcases unitStep_segment_intersection (hstep ⌊s⌋) (hstep ⌊t⌋) hs ht with
      hsame | ⟨p, hpoint, hfirst, hsecond⟩
    · rcases hsame with ⟨hforward, _⟩ | ⟨hbackward, hbackward'⟩
      · exact hinj hforward
      · have hleft := hinj hbackward
        have hright := hinj hbackward'
        omega
    · have hpfirst : p = f ⌊s⌋ := by
        rcases hfirst with hp | hp
        · exact hp
        · exact False.elim ((gridInterpolation_ne_next f hstep s)
            (hpoint.trans (congrArg pointToReal hp)))
      have hpsecond : p = f ⌊t⌋ := by
        rcases hsecond with hp | hp
        · exact hp
        · exact False.elim ((gridInterpolation_ne_next f hstep t)
            (hst.symm.trans (hpoint.trans (congrArg pointToReal hp))))
      exact hinj (hpfirst.symm.trans hpsecond)
  unfold gridInterpolation at hst
  rw [hfloor] at hst
  have hne : pointToReal (f ⌊t⌋) ≠ pointToReal (f (⌊t⌋ + 1)) :=
    fun heq => (hstep ⌊t⌋).ne (pointToReal_injective heq)
  have hparam := AffineMap.lineMap_injective ℝ hne hst
  linarith

/-- The negative half-line is the incoming affine ray, with unit speed. -/
theorem gridInterpolation_cutPt_nonpos (κ : Planar.TwoEndedCut) (t : ℝ)
    (ht : t ≤ 0) :
    gridInterpolation κ.cutPt t =
      ((κ.X0 : ℝ), (κ.y0 : ℝ) - (κ.d0.coefficient : ℝ) * t) := by
  by_cases hzero : t = 0
  · subst t
    simp [gridInterpolation, pointToReal,
      κ.cutPt_ray0 (k := 0) (by omega)]
  · have htneg : t < 0 := by
      rcases lt_or_eq_of_le ht with hstrict | heq
      · exact hstrict
      · exact (hzero heq).elim
    have hfloor : ⌊t⌋ < (0 : ℤ) :=
      Int.floor_lt.mpr (by simpa using htneg)
    unfold gridInterpolation
    rw [κ.cutPt_ray0 (by omega), κ.cutPt_ray0 (by omega)]
    ext <;> simp [pointToReal, AffineMap.lineMap_apply_module] <;>
      simp only [Int.fract] <;> ring

/-- The half-line after the finite core is the outgoing affine ray, with unit speed. -/
theorem gridInterpolation_cutPt_ge (κ : Planar.TwoEndedCut) (t : ℝ)
    (ht : (κ.m : ℝ) ≤ t) :
    gridInterpolation κ.cutPt t =
      ((κ.X1 : ℝ), (κ.y1 : ℝ) +
        (κ.d1.coefficient : ℝ) * (t - (κ.m : ℝ))) := by
  have hfloor : (κ.m : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa using ht)
  unfold gridInterpolation
  rw [κ.cutPt_ray1 hfloor, κ.cutPt_ray1 (by omega)]
  ext <;> simp [pointToReal, AffineMap.lineMap_apply_module] <;>
    simp only [Int.fract] <;> ring

/-- The grid wall of a cut is the union of its consecutive real segments. -/
theorem twoEndedGridCarrier_eq_segments (κ : Planar.TwoEndedCut) :
    gridEdgeCarrier κ.isCutEdge =
      ⋃ k : ℤ, segment ℝ (pointToReal (κ.cutPt k))
        (pointToReal (κ.cutPt (k + 1))) := by
  ext x
  constructor
  · rintro ⟨e, ⟨k, htrav⟩, hx⟩
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rwa [unitEdge_segment_eq_of_traverses e htrav]
  · intro hx
    obtain ⟨k, hx⟩ := mem_iUnion.mp hx
    obtain ⟨e, htrav⟩ := Planar.UnitEdge.exists_traverses (κ.cutPt_unitStep k)
    refine ⟨e, ⟨k, htrav⟩, ?_⟩
    rwa [unitEdge_segment_eq_of_traverses e htrav] at hx

/-- The range consists exactly of the two closed rays and the finite-core segments. -/
theorem range_gridInterpolation_cutPt (κ : Planar.TwoEndedCut) :
    Set.range (gridInterpolation κ.cutPt) =
      (closedVerticalRay (κ.core.pt 0) κ.d0 ∪
        ⋃ i : Fin κ.m,
          segment ℝ (pointToReal (κ.core.pt i.1))
            (pointToReal (κ.core.pt (i.1 + 1)))) ∪
        closedVerticalRay (κ.core.pt κ.m) κ.d1 := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    by_cases hleft : t ≤ 0
    · left
      left
      change (gridInterpolation κ.cutPt t).1 = (κ.X0 : ℝ) ∧
        0 ≤ (κ.d0.coefficient : ℝ) *
          ((gridInterpolation κ.cutPt t).2 - (κ.y0 : ℝ))
      rw [gridInterpolation_cutPt_nonpos κ t hleft]
      constructor
      · rfl
      · rcases Planar.coeff_cases κ.d0 with hd | hd <;>
          simp only [hd, Int.cast_one, Int.cast_neg] <;> nlinarith
    · by_cases hright : (κ.m : ℝ) ≤ t
      · right
        change (gridInterpolation κ.cutPt t).1 = (κ.X1 : ℝ) ∧
          0 ≤ (κ.d1.coefficient : ℝ) *
            ((gridInterpolation κ.cutPt t).2 - (κ.y1 : ℝ))
        rw [gridInterpolation_cutPt_ge κ t hright]
        constructor
        · rfl
        · rcases Planar.coeff_cases κ.d1 with hd | hd <;>
            simp only [hd, Int.cast_one, Int.cast_neg] <;> nlinarith
      · left
        right
        have htpos : 0 ≤ t := le_of_lt (lt_of_not_ge hleft)
        have hfloor : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr htpos
        have hbound : ⌊t⌋ < (κ.m : ℤ) := by
          have h := (Int.floor_le t).trans_lt (lt_of_not_ge hright)
          exact_mod_cast h
        refine mem_iUnion.mpr ⟨⟨⌊t⌋.toNat, by omega⟩, ?_⟩
        have hpiece := gridInterpolation_mem_piece κ.cutPt t
        rw [κ.cutPt_core hfloor (by omega),
          κ.cutPt_core (by omega) (by omega)] at hpiece
        simpa only [show (⌊t⌋ + 1).toNat = ⌊t⌋.toNat + 1 by omega] using hpiece
  · rintro ((hx | hx) | hx)
    · change x.1 = (κ.X0 : ℝ) ∧
        0 ≤ (κ.d0.coefficient : ℝ) * (x.2 - (κ.y0 : ℝ)) at hx
      have ht : -(κ.d0.coefficient : ℝ) * (x.2 - (κ.y0 : ℝ)) ≤ 0 := by
        nlinarith [hx.2]
      refine ⟨-(κ.d0.coefficient : ℝ) * (x.2 - (κ.y0 : ℝ)), ?_⟩
      rw [gridInterpolation_cutPt_nonpos κ _ ht]
      apply Prod.ext
      · exact hx.1.symm
      · dsimp
        rcases Planar.coeff_cases κ.d0 with hd | hd <;>
          simp only [hd, Int.cast_one, Int.cast_neg] <;> ring
    · obtain ⟨i, hx⟩ := mem_iUnion.mp hx
      rw [range_gridInterpolation]
      refine mem_iUnion.mpr ⟨(i.1 : ℤ), ?_⟩
      have hfirst : κ.cutPt (i.1 : ℤ) = κ.core.pt i.1 :=
        κ.cutPt_nat i.isLt.le
      have hnext : κ.cutPt ((i.1 : ℤ) + 1) = κ.core.pt (i.1 + 1) := by
        have hcast : (i.1 : ℤ) + 1 = ((i.1 + 1 : ℕ) : ℤ) := by omega
        rw [hcast, κ.cutPt_nat (Nat.succ_le_of_lt i.isLt)]
      rwa [hfirst, hnext]
    · change x.1 = (κ.X1 : ℝ) ∧
        0 ≤ (κ.d1.coefficient : ℝ) * (x.2 - (κ.y1 : ℝ)) at hx
      have ht : (κ.m : ℝ) ≤
          (κ.m : ℝ) + (κ.d1.coefficient : ℝ) * (x.2 - (κ.y1 : ℝ)) := by
        linarith [hx.2]
      refine ⟨(κ.m : ℝ) +
        (κ.d1.coefficient : ℝ) * (x.2 - (κ.y1 : ℝ)), ?_⟩
      rw [gridInterpolation_cutPt_ge κ _ ht]
      apply Prod.ext
      · exact hx.1.symm
      · dsimp
        rcases Planar.coeff_cases κ.d1 with hd | hd <;>
          simp only [hd, Int.cast_one, Int.cast_neg] <;> ring

/-- Real/grid incidence for the entire carrier, including both ray origins. -/
theorem twoEndedGridCarrier_eq_geometric (κ : Planar.TwoEndedCut) :
    gridEdgeCarrier κ.isCutEdge =
      (closedVerticalRay (κ.core.pt 0) κ.d0 ∪
        ⋃ i : Fin κ.m,
          segment ℝ (pointToReal (κ.core.pt i.1))
            (pointToReal (κ.core.pt (i.1 + 1)))) ∪
        closedVerticalRay (κ.core.pt κ.m) κ.d1 := by
  rw [twoEndedGridCarrier_eq_segments, ← range_gridInterpolation,
    range_gridInterpolation_cutPt]

/-- A continuous injective PL realization for every permitted outward-sign pair. -/
theorem twoEndedPolyline_realization (κ : Planar.TwoEndedCut) :
    ∃ γ : ℝ → Plane, Continuous γ ∧ Function.Injective γ ∧
      Set.range γ =
        (closedVerticalRay (κ.core.pt 0) κ.d0 ∪
          ⋃ i : Fin κ.m,
            segment ℝ (pointToReal (κ.core.pt i.1))
              (pointToReal (κ.core.pt (i.1 + 1)))) ∪
          closedVerticalRay (κ.core.pt κ.m) κ.d1 := by
  exact ⟨gridInterpolation κ.cutPt,
    gridInterpolation_continuous κ.cutPt,
    gridInterpolation_injective κ.cutPt κ.cutPt_unitStep κ.cutPt_injective,
    range_gridInterpolation_cutPt κ⟩


/-- The parameter cannot escape to infinity while its image stays vertically bounded. -/
theorem gridInterpolation_cutPt_time_bound
    (κ : Planar.TwoEndedCut) (t R : ℝ)
    (hR : |(gridInterpolation κ.cutPt t).2| ≤ R) :
    |t| ≤ |R| + |(κ.y0 : ℝ)| + |(κ.y1 : ℝ)| + (κ.m : ℝ) := by
  have hy : |(gridInterpolation κ.cutPt t).2| ≤ |R| :=
    hR.trans (le_abs_self R)
  have hRnonneg := abs_nonneg R
  have hstartnonneg := abs_nonneg (κ.y0 : ℝ)
  have hendnonneg := abs_nonneg (κ.y1 : ℝ)
  have hmnonneg : (0 : ℝ) ≤ κ.m := Nat.cast_nonneg _
  apply abs_le.mpr
  constructor
  · by_cases ht : t ≤ 0
    · rw [gridInterpolation_cutPt_nonpos κ t ht] at hy
      have hb := abs_le.mp hy
      rcases Planar.coeff_cases κ.d0 with hpositive | hnegative
      · have hc : (κ.d0.coefficient : ℝ) = 1 := by exact_mod_cast hpositive
        simp only [hc, one_mul] at hb
        linarith [hb.1, hb.2, neg_abs_le (κ.y0 : ℝ), le_abs_self (κ.y0 : ℝ)]
      · have hc : (κ.d0.coefficient : ℝ) = -1 := by exact_mod_cast hnegative
        simp only [hc, neg_one_mul] at hb
        linarith [hb.1, hb.2, neg_abs_le (κ.y0 : ℝ), le_abs_self (κ.y0 : ℝ)]
    · have hpos : 0 < t := lt_of_not_ge ht
      linarith
  · by_cases ht : (κ.m : ℝ) ≤ t
    · rw [gridInterpolation_cutPt_ge κ t ht] at hy
      have hb := abs_le.mp hy
      rcases Planar.coeff_cases κ.d1 with hpositive | hnegative
      · have hc : (κ.d1.coefficient : ℝ) = 1 := by exact_mod_cast hpositive
        simp only [hc, one_mul] at hb
        linarith [hb.1, hb.2, neg_abs_le (κ.y1 : ℝ), le_abs_self (κ.y1 : ℝ)]
      · have hc : (κ.d1.coefficient : ℝ) = -1 := by exact_mod_cast hnegative
        simp only [hc, neg_one_mul] at hb
        linarith [hb.1, hb.2, neg_abs_le (κ.y1 : ℝ), le_abs_self (κ.y1 : ℝ)]
    · have hlt : t < (κ.m : ℝ) := lt_of_not_ge ht
      linarith

/-- The explicit PL parametrization is proper in Mathlib's topological sense. -/
theorem twoEndedPolyline_isProperMap (κ : Planar.TwoEndedCut) :
    IsProperMap (gridInterpolation κ.cutPt) := by
  have hcontinuous := gridInterpolation_continuous κ.cutPt
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hcontinuous, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ :=
    (hK.image (continuous_abs.comp continuous_snd)).bddAbove
  let B : ℝ := |R| + |(κ.y0 : ℝ)| + |(κ.y1 : ℝ)| + (κ.m : ℝ)
  refine (isCompact_Icc : IsCompact (Set.Icc (-B) B)).of_isClosed_subset
    (hK.isClosed.preimage hcontinuous) ?_
  intro t ht
  have hy : |(gridInterpolation κ.cutPt t).2| ≤ R :=
    hR ⟨gridInterpolation κ.cutPt t, ht, rfl⟩
  exact abs_le.mp (gridInterpolation_cutPt_time_bound κ t R hy)

end

end Tile.Geometry.RealPlane
