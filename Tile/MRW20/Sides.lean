/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Spans
import Tile.MRW20.Shield

/-!
# MRW20 §4 common layer: the conclusion, the Shield-lemma interface, the unique easternmost
last tile (rows 38, 39, 44 inputs)

MRW20 PLAN v10 §2 rows **38** (Lemma 4.1, mrw. 2462–2485), **39** (Lemma 4.2, mrw.
2488–2510), **44** (Lemma 4.5, mrw. 2580–2600) share three inputs, stated here.

* `PumpableOrFragile S P` — the conclusion of every §4 statement ("P is pumpable or
  fragile"), with the existing B4 `FragilePath` and B10 `Pumpable`.
* `ShieldLemmaStatement Label` — the first sentence of **Lemma 3.1** (mrw. 712–714), for
  every temperature-one system over `Label`: a producible path with a shield `(i, j, k)` is
  pumpable with pumping vector `P_i P_j` (some pair `p < q` pumps, `P_p P_q = P_i P_j`;
  Def. 6) or is fragile.  Row 16 is not proved yet; §4's
  theorems take this proposition as one explicit hypothesis `shieldLemma`, which the final
  assembly discharges (it is implied by the full Lemma 3.1, whose "moreover" clause §4 does
  not use).  Quantifying over systems is the paper's reading: §4 applies Lemma 3.1 to
  reflected systems (Lemma 4.2's mirror flip, Lemma 4.5's WLOG).
* `LastUniqueEast S P` — "the last tile of `P` is the unique easternmost tile of
  `σ ∪ asm(P)`" (mrw. 2462–2464, 2488–2490, 2551–2552, 2580–2582).  From it (mrw. 2556–2557,
  D's corollary r06-dot:168): the last glue points east and is visible from the north and
  from the south (`LastUniqueEast.last_east`, `.last_visible_north`, `.last_visible_south`).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## The conclusion and the Lemma 3.1 interface -/

/-- The conclusion of MRW20 §4: `P` is pumpable or fragile (Def. 4, Def. 6; B4, B10). -/
def PumpableOrFragile (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  Pumpable S P ∨ FragilePath S P

/-- **Row 16 interface — Lemma 3.1, first sentence** (mrw. 712–714, repaired Definition 7 =
`IsShield`; Definition 6, mrw. 488–497).  For every temperature-one system over `Label`, a
producible path with a shield `(i, j, k)` is pumpable with pumping vector `P_i P_j` or is
fragile.  "Pumpable with pumping vector `v`" (Def. 6) is: some pair `p < q` pumps and
`P_p P_q = v`; the pair need not be `(i, j)` (the induction of Lemma 3.1 produces some pair
with that displacement).  The vector is written with `pathPos`; it equals
`TypedPath.pumpVector P p q` (B10).  Not proved here: §4 takes it as one explicit hypothesis,
and its consumers use only the disjunction `Pumpable ∨ FragilePath`. -/
def ShieldLemmaStatement (Label : Type*) [DecidableEq Label] : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (P : TypedPath 2 S.glue.interactionLaw),
    ProduciblePath S P → ∀ i j k, IsShield S P i j k →
      (∃ p q, ∃ (hpq : p < q) (hq : q < P.nodes.length), PumpsAt S P p q hpq hq ∧
          pathPos P q - pathPos P p = pathPos P j - pathPos P i) ∨
        FragilePath S P

/-- A shield gives the §4 conclusion through the Lemma 3.1 interface. -/
theorem pumpableOrFragile_of_shield (shieldLemma : ShieldLemmaStatement Label)
    {S : System 2 Label} (htemp : S.TemperatureOne) {P : TypedPath 2 S.glue.interactionLaw}
    (hP : ProduciblePath S P) {i j k : ℕ} (h : IsShield S P i j k) : PumpableOrFragile S P := by
  rcases shieldLemma S htemp P hP i j k h with ⟨p, q, hpq, hq, hp, -⟩ | hf
  · exact Or.inl ⟨p, q, hpq, hq, hp⟩
  · exact Or.inr hf

/-! ## Obstacle geometry -/

section Geometry

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The bonds of `P` as obstacles, by index. -/
theorem mem_pathObstacles_iff {P : TypedPath 2 law} {s : Segment} :
    s ∈ pathObstacles (positionPath P) ↔
      ∃ a, a + 1 < P.nodes.length ∧ s = (pathPos P a, pathPos P (a + 1)) := by
  constructor
  · intro hs
    obtain ⟨i, hi, rfl⟩ := (positionPath P).mem_bonds_iff.mp hs
    rw [positionPath_length] at hi
    refine ⟨i, hi, ?_⟩
    rw [pathPos_eq_getElem P (by omega), pathPos_eq_getElem P hi]
    simp [positionPath]
  · rintro ⟨a, ha, rfl⟩
    exact bond_mem P ha

/-- A segment meeting the microgrid line `x = 4c + 2` crosses glue column `c`. -/
theorem hits_column {u v : Position 2} {x : Point} {c : ℤ} (h : SegmentHits (u, v) x)
    (hx : x.1 = 4 * c + 2) : (u 0 ≤ c ∧ c + 1 ≤ v 0) ∨ (v 0 ≤ c ∧ c + 1 ≤ u 0) := by
  have h1 := h.1
  simp only [scale4Position] at h1
  omega

/-- A horizontal segment is met only on its own row. -/
theorem hits_row {u v : Position 2} {x : Point} (h : SegmentHits (u, v) x) (huv : u 1 = v 1) :
    x.2 = 4 * u 1 := by
  have h2 := h.2
  simp only [scale4Position] at h2
  rw [huv] at h2 ⊢
  omega

/-- The last node's position is `pathPos P (|P| - 1)`. -/
theorem last_fst_eq (P : TypedPath 2 law) : P.last.1 = pathPos P (P.nodes.length - 1) := by
  rw [pathPos_eq_getElem P (by have := P.nodes_length_pos; omega)]
  simp [TypedPath.last, List.getLast_eq_getElem]

end Geometry

/-! ## The unique easternmost last tile -/

section LastEast

variable (S : System 2 Label)

/-- **Rows 38, 39, 42, 44 hypothesis** (mrw. 2462–2464): the last tile of `P` is the unique
easternmost tile of `σ ∪ asm(P)`: every seed tile and every other tile of `P` is strictly
west of it. -/
def LastUniqueEast (P : TypedPath 2 S.glue.interactionLaw) : Prop :=
  (∀ q ∈ S.seed.support, q 0 < P.last.1 0) ∧
    ∀ a, a + 1 < P.nodes.length → pathPos P a 0 < P.last.1 0

variable {S} {P : TypedPath 2 S.glue.interactionLaw}

/-- The last glue points east (mrw. 2556). -/
theorem LastUniqueEast.last_east (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length) :
    GluePoints P (P.nodes.length - 2) east := by
  have hlt := h.2 (P.nodes.length - 2) (by omega)
  rw [last_fst_eq] at hlt
  have hadj := pathPos_adjacent P (a := P.nodes.length - 2) (by omega)
  rw [show P.nodes.length - 2 + 1 = P.nodes.length - 1 by omega] at hadj
  rw [gluePoints_east_iff, show P.nodes.length - 2 + 1 = P.nodes.length - 1 by omega]
  refine ⟨by omega, ?_⟩
  rcases adjacent_coords hadj with h' | h' | h' | h' <;> omega

/-- The last glue is visible from the north and from the south (mrw. 2556–2557): every
obstacle crossing the last glue column has the last tile as an endpoint, and the only such
obstacle is the last bond itself, met only on its own row. -/
theorem LastUniqueEast.last_visible (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length)
    {e : Direction 2} (he : e = north ∨ e = south) :
    GlueVisible S P (P.nodes.length - 2) e := by
  set m := P.nodes.length - 2 with hm
  have hm1 : m + 1 = P.nodes.length - 1 := by omega
  have heast := (gluePoints_east_iff P m).1 (h.last_east h2)
  have hlast : P.last.1 = pathPos P (m + 1) := by rw [last_fst_eq, hm1]
  refine ⟨by omega, ?_⟩
  intro s hs x hx hhit
  -- the ray lies on the microgrid line of the last glue column, off its row
  obtain ⟨k, hk, hx1, hx2⟩ := hx
  have hcol : x.1 = 4 * pathPos P m 0 + 2 := by
    rcases he with rfl | rfl
    · rw [stepVector_north] at hx1; simp only [scale4Midpoint] at hx1; omega
    · rw [stepVector_south] at hx1; simp only [scale4Midpoint] at hx1; omega
  have hrow : x.2 ≠ 4 * pathPos P m 1 := by
    rcases he with rfl | rfl
    · rw [stepVector_north] at hx2; simp only [scale4Midpoint] at hx2; omega
    · rw [stepVector_south] at hx2; simp only [scale4Midpoint] at hx2; omega
  obtain ⟨u, v⟩ := s
  have hc := hits_column hhit hcol
  rcases hs with ((hs | hs) | hs)
  · obtain ⟨a, ha, he'⟩ := mem_pathObstacles_iff.1 hs
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    by_cases ham : a = m
    · subst ham
      exact hrow (hits_row hhit heast.2.2.symm)
    · have h1 := h.2 a ha
      have h1' := h.2 (a + 1) (by omega)
      rw [hlast] at h1 h1'
      omega
  · obtain ⟨-, hu, hv⟩ := hs
    have h1 := h.1 u hu
    have h1' := h.1 v hv
    rw [hlast] at h1 h1'
    omega
  · obtain ⟨hu, -, hv⟩ := hs
    have hu' : u = P.head.1 := hu
    have h1 := h.1 v hv
    have h0 := h.2 0 (by omega)
    rw [pathPos_zero, ← hu', hlast] at h0
    rw [hlast] at h1
    omega

theorem LastUniqueEast.last_visible_north (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length) :
    GlueVisible S P (P.nodes.length - 2) north := h.last_visible h2 (Or.inl rfl)

theorem LastUniqueEast.last_visible_south (h : LastUniqueEast S P) (h2 : 2 ≤ P.nodes.length) :
    GlueVisible S P (P.nodes.length - 2) south := h.last_visible h2 (Or.inr rfl)

end LastEast

end MRW20
end Tile
