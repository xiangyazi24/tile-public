/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.Visibility
import Mathlib.Data.Int.Interval

/-!
# Half-column budget of a connected finite unit-grid set (B18)

MRW20 PLAN v10 §5.11.1 row **B18** (module A6 `Geometry/Planar/SeedBounds`), frozen text
P5-2 §6B (`plans/mrw20/rounds/r05-pro-P5-2.md:227`), signed by D (r06-dot:63, :88) and P
(P10-1:123, proof §6.4): for a nonempty finite set `V ⊆ ℤ²` connected by unit adjacency, the
set of vertical half-integer columns crossed by **any** collection of horizontal unit
segments with endpoints in `V` has at most `|V| − 1` members; swapping coordinates gives the
row version.

The segments need not be binding bonds or edges of a chosen path.  A half-column is named
by the integer `c` of the column between `x = c` and `x = c + 1` (`HorizontalAt s c r` of
`Visibility`).  Paper proof (P10-1 §6.4): every crossed `c` satisfies `xmin ≤ c < xmax`, and
connectivity forces every integer of `[xmin, xmax]` to be the first coordinate of a member
of `V`, so `xmax − xmin + 1 ≤ |V|`.  (P's text uses a shortest walk; the discrete
intermediate-value argument used here proves the same inequality.)

Only positional and adjacency vocabulary is used: no ATAM seed, no visibility theorem, no
cut-side theory.  The later MRW20 adapter (connectivity of `seed ∪ {P₀}` from the actual
seed and anchor) is not part of this row.
-/

namespace Tile
namespace Geometry
namespace Planar

open Finset

/-- `V` is connected by unit grid adjacency inside `V`. -/
def UnitConnected (V : Finset (Position 2)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ Adjacent p q) x y

/-- The half-columns crossed by a collection `O` of horizontal unit segments. -/
def crossedColumns (O : Set Segment) : Set ℤ := {c | ∃ s ∈ O, ∃ r, HorizontalAt s c r}

/-- A vertical unit segment in row `r` (between `y = r` and `y = r + 1`) at column `c`:
the coordinate swap of `HorizontalAt`. -/
def VerticalAt (s : Segment) (r c : ℤ) : Prop :=
  s.1 0 = c ∧ s.2 0 = c ∧ ((s.1 1 = r ∧ s.2 1 = r + 1) ∨ (s.1 1 = r + 1 ∧ s.2 1 = r))

/-- The half-rows crossed by a collection `O` of vertical unit segments. -/
def crossedRows (O : Set Segment) : Set ℤ := {r | ∃ s ∈ O, ∃ c, VerticalAt s r c}

/-- One grid step changes coordinate `i` by at most one. -/
theorem Adjacent.coord_le {p q : Position 2} (h : Adjacent p q) (i : Fin 2) :
    q i ≤ p i + 1 ∧ p i ≤ q i + 1 := by
  rcases h with ⟨e, rfl⟩
  simp only [Position.translate_apply]
  have h1 : -1 ≤ e.step i ∧ e.step i ≤ 1 := by
    unfold Direction.step
    by_cases hax : i = e.axis
    · subst hax
      cases e.sign <;> simp [AxisSign.coefficient]
    · simp [hax]
  omega

/-- Discrete intermediate values: along a walk inside `V` from `a` to `b`, every integer
between the `i`-th coordinates of `a` and `b` is the `i`-th coordinate of a member of `V`. -/
theorem exists_mem_coord_eq_of_reflTransGen (V : Finset (Position 2)) (i : Fin 2)
    {a b : Position 2} (ha : a ∈ V)
    (hab : Relation.ReflTransGen (fun p q => p ∈ V ∧ q ∈ V ∧ Adjacent p q) a b)
    {k : ℤ} (hak : a i ≤ k) (hkb : k ≤ b i) : ∃ v ∈ V, v i = k := by
  revert hkb
  induction hab with
  | refl => intro hkb; exact ⟨a, ha, le_antisymm hak hkb⟩
  | @tail q q' _ hstep ih =>
    intro hkb
    obtain ⟨_, hq', hadj⟩ := hstep
    by_cases hk : k ≤ q i
    · exact ih hk
    · have := (Adjacent.coord_le hadj i).1
      exact ⟨q', hq', by omega⟩

/-- The `i`-th coordinate span of a nonempty connected `V` is at most `|V| − 1`. -/
theorem coord_span_le (V : Finset (Position 2)) (hV : UnitConnected V) (i : Fin 2)
    {a b : Position 2} (ha : a ∈ V) (hb : b ∈ V) : b i - a i ≤ (V.card : ℤ) - 1 := by
  by_cases hle : a i ≤ b i
  · -- every integer of `[a i, b i]` is a coordinate of `V`
    have hsub : Icc (a i) (b i) ⊆ V.image (fun v => v i) := by
      intro k hk
      rw [mem_Icc] at hk
      obtain ⟨v, hv, hvk⟩ :=
        exists_mem_coord_eq_of_reflTransGen V i ha (hV a ha b hb) hk.1 hk.2
      exact mem_image.2 ⟨v, hv, hvk⟩
    have h1 := card_le_card hsub
    have h2 : (V.image (fun v => v i)).card ≤ V.card := card_image_le
    rw [Int.card_Icc] at h1
    omega
  · have : 1 ≤ V.card := card_pos.2 ⟨a, ha⟩
    omega

/-- **B18 (column form).**  For a nonempty finite `V ⊆ ℤ²` connected by unit adjacency and
any collection `O` of horizontal unit segments with both endpoints in `V`, the crossed
half-columns form a finite set of at most `|V| − 1` integers. -/
theorem crossedColumns_card_le (V : Finset (Position 2)) (hne : V.Nonempty)
    (hV : UnitConnected V) (O : Set Segment)
    (hO : ∀ s ∈ O, s.1 ∈ V ∧ s.2 ∈ V) :
    (crossedColumns O).Finite ∧ (crossedColumns O).ncard ≤ V.card - 1 := by
  classical
  obtain ⟨a, haV, hamin⟩ := V.exists_min_image (fun v => v 0) hne
  obtain ⟨b, hbV, hbmax⟩ := V.exists_max_image (fun v => v 0) hne
  have hsub : crossedColumns O ⊆ ↑(Ico (a 0) (b 0)) := by
    rintro c ⟨s, hs, r, -, -, hx⟩
    obtain ⟨h1, h2⟩ := hO s hs
    have m1 := hamin _ h1; have m2 := hamin _ h2
    have M1 := hbmax _ h1; have M2 := hbmax _ h2
    rw [coe_Ico, Set.mem_Ico]
    rcases hx with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have hfin : (crossedColumns O).Finite := (Ico (a 0) (b 0)).finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have h1 : (crossedColumns O).ncard ≤ (Ico (a 0) (b 0)).card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have h2 := coord_span_le V hV 0 haV hbV
  rw [Int.card_Ico] at h1
  omega

/-- **B18 (row form).**  The coordinate-swapped statement for vertical unit segments and
half-rows. -/
theorem crossedRows_card_le (V : Finset (Position 2)) (hne : V.Nonempty)
    (hV : UnitConnected V) (O : Set Segment)
    (hO : ∀ s ∈ O, s.1 ∈ V ∧ s.2 ∈ V) :
    (crossedRows O).Finite ∧ (crossedRows O).ncard ≤ V.card - 1 := by
  classical
  obtain ⟨a, haV, hamin⟩ := V.exists_min_image (fun v => v 1) hne
  obtain ⟨b, hbV, hbmax⟩ := V.exists_max_image (fun v => v 1) hne
  have hsub : crossedRows O ⊆ ↑(Ico (a 1) (b 1)) := by
    rintro r ⟨s, hs, c, -, -, hy⟩
    obtain ⟨h1, h2⟩ := hO s hs
    have m1 := hamin _ h1; have m2 := hamin _ h2
    have M1 := hbmax _ h1; have M2 := hbmax _ h2
    rw [coe_Ico, Set.mem_Ico]
    rcases hy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
  have hfin : (crossedRows O).Finite := (Ico (a 1) (b 1)).finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have h1 : (crossedRows O).ncard ≤ (Ico (a 1) (b 1)).card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have h2 := coord_span_le V hV 1 haV hbV
  rw [Int.card_Ico] at h1
  omega

/-! ## Non-vacuity -/

/-- The point `(x, y)`. -/
def pt2 (x y : ℤ) : Position 2 := ![x, y]

theorem adjacent_east (x y : ℤ) : Adjacent (pt2 x y) (pt2 (x + 1) y) := by
  refine ⟨⟨0, AxisSign.positive⟩, ?_⟩
  funext i; fin_cases i <;>
    simp [pt2, Position.translate, Direction.step, AxisSign.coefficient, Pi.single_apply] <;> omega

/-- Three points in a row, `(0,0), (1,0), (2,0)`, with both horizontal bonds: the bound
`2 ≤ 3 − 1` is attained, and the singleton `{(0,0)}` with no segment gives `0`. -/
example : (crossedColumns {(pt2 0 0, pt2 1 0), (pt2 1 0, pt2 2 0)}).ncard ≤
    ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset (Position 2)).card - 1 := by
  refine (crossedColumns_card_le _ ⟨pt2 0 0, by simp⟩ ?_ _ ?_).2
  · -- connectivity along the row
    have s01 := adjacent_east 0 0
    have s12 := adjacent_east 1 0
    simp only [show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num] at s01 s12
    have R : ∀ {p q : Position 2}, p ∈ ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset _) →
        q ∈ ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset _) → Adjacent p q →
        Relation.ReflTransGen (fun p q => p ∈ ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset _) ∧
          q ∈ ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset _) ∧ Adjacent p q) p q :=
      fun hp hq h => Relation.ReflTransGen.single ⟨hp, hq, h⟩
    have m0 : pt2 0 0 ∈ ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset _) := by simp
    have m1 : pt2 1 0 ∈ ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset _) := by simp
    have m2 : pt2 2 0 ∈ ({pt2 0 0, pt2 1 0, pt2 2 0} : Finset _) := by simp
    have r01 := R m0 m1 s01; have r12 := R m1 m2 s12
    have r10 := R m1 m0 s01.symm; have r21 := R m2 m1 s12.symm
    intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact Relation.ReflTransGen.refl
      | assumption
      | exact r01.trans r12
      | exact r21.trans r10
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> simp

/-- Row form on the singleton `{(0,0)}` with the empty segment collection: zero half-rows. -/
example : (crossedRows (∅ : Set Segment)).ncard ≤ ({pt2 0 0} : Finset (Position 2)).card - 1 :=
  (crossedRows_card_le {pt2 0 0} ⟨pt2 0 0, by simp⟩
    (by
      intro x hx y hy
      rw [mem_singleton] at hx hy
      subst hx hy
      exact Relation.ReflTransGen.refl)
    ∅ (by simp)).2

end Planar
end Geometry
end Tile
