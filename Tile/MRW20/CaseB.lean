/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Confinement

/-!
# MRW20 Lemma 3.1, Case B: H1′–H3′ of the extended curve (row 36i)

MRW20 PLAN v10 §2 row **36i** (I9, mrw. 2247–2297; F2 §1.4; S40 correction `t·w`).  For an
ordinary state `(u, m, v, f)` and its extremal contact `(b, t, m')` (row 36e) with `m < m'`, the
curve `f' = concat(f, E[P_{b..m}]^←) + t·P_iP_j` (`caseBCurve`, cutoff `caseBCutoff`) satisfies
H1′–H3′ with `s' = s + t` (`IsShield.caseB_partialState`).  No H4′ is claimed (S40, row 36j).

Ingredients beyond rows 36d/36f:
* `IsShield.sideCut_onCut_of_cut` (G1.11): a point of `c` in `H_n` is on `h_n`;
* `OrdinaryState.no_exit` (F2 §1.2 (d)/(e)): for `q ≥ 2` the exit half-edge geometry
  `P_b + q·w = P_k`, `P_{b+1} + q·w = P_{k+1}` is impossible (the point `l^k(0) − w` of
  `E[P_{b..b+1}] + (q−1)·w` would be on `c` and give a contact `(b + 1, q − 1)`);
* hence `OrdinaryState.translate_off_cut`: `E[P_{b..m}] + q·w` (`q ≥ 2`) meets `c` at most at
  its start, and `OrdinaryState.start_off_cut`: `P_b + q·w ∉ c` for `q > t` (E2).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## The curve `caseBCurve` -/

section Curve

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j b m t : ℕ)
  (f : ℤ → Point)

theorem caseBCurve_first {z : ℤ} (hz : z ≤ -(4 * ((m : ℤ) - b))) :
    caseBCurve P i j b m t f z = f (z + 4 * ((m : ℤ) - b)) + shiftPt P i j t := by
  unfold caseBCurve; rw [if_pos hz]

theorem caseBCurve_second {n : ℕ} (hn : n < 4 * (m - b)) :
    caseBCurve P i j b m t f (-(n : ℤ)) = embPt P (4 * b + n) + shiftPt P i j t := by
  unfold caseBCurve
  rw [if_neg (by omega)]
  simp

theorem caseBCurve_cases (hbm : b ≤ m) {z : ℤ} (hz : z ≤ 0) :
    (z ≤ -(4 * ((m : ℤ) - b)) ∧
        caseBCurve P i j b m t f z = f (z + 4 * ((m : ℤ) - b)) + shiftPt P i j t) ∨
      (∃ n : ℕ, n < 4 * (m - b) ∧ z = -(n : ℤ) ∧
        caseBCurve P i j b m t f z = embPt P (4 * b + n) + shiftPt P i j t) := by
  by_cases h1 : z ≤ -(4 * ((m : ℤ) - b))
  · exact Or.inl ⟨h1, caseBCurve_first P i j b m t f h1⟩
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨(-z).toNat, by omega⟩
    exact Or.inr ⟨n, by omega, rfl, caseBCurve_second P i j b m t f (by omega)⟩

/-- The reversed piece `E[P_{b..m}]^← + t·w` on the window `[−4(m − b), 0]`. -/
theorem caseBCurve_last (hbm : b ≤ m) (hf0 : f 0 = embPt P (4 * m)) {n : ℕ}
    (hn : n ≤ 4 * (m - b)) :
    caseBCurve P i j b m t f (-(4 * ((m : ℤ) - b)) + n) = embPt P (4 * m - n) +
        shiftPt P i j t := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [caseBCurve_first P i j b m t f (z := -(4 * ((m : ℤ) - b)) + ((0 : ℕ) : ℤ)) (by simp)]
    simp [hf0]
  · rw [show -(4 * ((m : ℤ) - b)) + n = -((4 * (m - b) - n : ℕ) : ℤ) by omega,
      caseBCurve_second P i j b m t f (by omega)]
    congr 2
    omega

end Curve

/-! ## Contact facts for the extremal contact -/

section Extremal

variable {law : Model.InteractionLaw (GluePort Label)} {P : TypedPath 2 law} {i j k u m b t m' : ℕ}

/-- E1: no contact with a first index beyond `b`. -/
theorem ExtremalContact.no_later (hext : ExtremalContact P i j k u m b t m') {b' q c : ℕ}
    (hb : b < b') (hb' : b' ≤ m) (hq : 1 ≤ q) (hc1 : i + 1 ≤ c) (hc2 : c ≤ k)
    (e : pathPos P b' + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P c) : False := by
  have := hext.cand.1
  rcases hext.max b' q c ⟨by omega, hb', hq, hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega

/-- E2: no contact from `b` with an exponent beyond `t`. -/
theorem ExtremalContact.no_higher (hext : ExtremalContact P i j k u m b t m') {q c : ℕ}
    (hq : t < q) (hc1 : i + 1 ≤ c) (hc2 : c ≤ k)
    (e : pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P c) : False := by
  have := hext.cand.2.2.1
  rcases hext.max b q c ⟨hext.cand.1, hext.cand.2.1, by omega, hc1, hc2, e⟩ with h | ⟨-, h⟩ <;>
    omega

end Extremal

theorem embPt_glueMid {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) {k : ℕ}
    (hk : k + 1 < P.nodes.length) : embPt P (4 * k + 2) = glueMid P k := by
  rw [embPt_bond P hk (by norm_num : (2 : ℕ) ≤ 4)]
  simp only [glueMid, scale4Midpoint]
  rcases segPt_cases (pathPos_adjacent P hk) with ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ |
      ⟨e0, e1, eq⟩ <;> rw [eq] <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> push_cast <;> omega

/-! ## `c ∩ H_n` -/

section Side

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36d, item 3** (F2 §1.1; G1.11): a point of `c` in `H_n` is on `h_n`. -/
theorem IsShield.sideCut_onCut_of_cut (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {x : Point} (hon : h.cut.OnCut x)
    (hR : (h.sideCut hst).ClosedRight x) : (h.sideCut hst).OnCut x := by
  set σ := h.sideCut hst
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (∀ t ≤ h.cut.m, B ≤ (h.cut.core.pt t).1) ∧
      ∀ t ≤ σ.m, B ≤ (σ.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| +
      ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1|), fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun t => |(h.cut.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (h.cut.core.pt t).1
      linarith
    · have h1 := Finset.single_le_sum (f := fun t => |(σ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (h.cut.m + 1), |(h.cut.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (σ.core.pt t).1
      linarith
  have hwc : h.cut.LeftCell (B - 1, 0) :=
    (h.cut.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.1 t ht; dsimp only; omega)
  have hws : σ.LeftCell (B - 1, 0) :=
    (σ.g1_7.2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ (fun t ht => by have := hB.2 t ht; dsimp only; omega)
  have hmix : h.cut.d0 ≠ h.cut.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have hmixs : σ.d0 ≠ σ.d1 := by show AxisSign.negative ≠ AxisSign.positive; decide
  have nest := h.cut.g1_11 σ hmix hmixs (h.sideCut_inClosedRight hm hst) _ hwc hws
  by_contra hnot
  exact not_closedRight_of_strictLeft _ (nest.2.2.2.2 x hon hnot) hR

/-- **Row 36d, item 3** (F2 §1.1): `c ∩ H_n = c[P_v, ∞)`. -/
theorem IsShield.cut_closedRight_side (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {x : Point} (hon : h.cut.OnCut x)
    (hR : (h.sideCut hst).ClosedRight x) :
    (∃ t, 4 * v ≤ t ∧ t ≤ 4 * k + 2 ∧ x = embPt P t) ∨
      (∃ r : ℕ, 1 ≤ r ∧ x = h.cut.cutPt (h.cut.m + r)) := by
  have hk := h.lt_len
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  rcases h.sideCut_onCut hst (h.sideCut_onCut_of_cut hm hst hon hR) with ⟨z, hz, e⟩ |
      ⟨t', h1, h2, e⟩ | ht | hr
  · rw [e] at hon
    exact absurd hon (hst.sep1 hz)
  · have hx := hst.contact.cut_once _ ⟨t', h1, h2, e⟩ hon
    exact Or.inl ⟨4 * v, le_rfl, by omega, by rw [hx, embPt_tile P (by omega)]⟩
  · exact Or.inl ht
  · exact Or.inr hr

theorem IsShield.cut_X1 (h : IsShield S P i j k) : h.cut.X1 = (glueMid P k).1 := by
  rw [← embPt_glueMid P h.lt_len, h.cut_end]

end Side

/-! ## The exit half-edge geometry is impossible for `q ≥ 2` -/

section NoExit

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36f, case (e) excluded** (F2 §1.2 (d), (e)).  For the extremal contact `(b, t, m')`
and `q ≥ 2`, `b < m`, the exit geometry `P_b + q·w = P_k`, `P_{b+1} + q·w = P_{k+1}` is
impossible: the point `l^k(0) − w` of `E[P_{b..b+1}] + (q − 1)·w` is in `H_n ⊆ C` (row 36f), hence
on `c` (Claim 3.4) and in `c[P_v, ∞)` (row 36d), so it is the midpoint of a bond of
`E[P_{v..k}]` and `(b + 1, q − 1)` is a contact, against E1. -/
theorem OrdinaryState.no_exit {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) (hbm : b < m)
    (eA : pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k)
    (eB : pathPos P (b + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1)) :
    False := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hw := h.vector_east
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  obtain ⟨eA0, eA1⟩ := (transEq_iff P i j _ _ _).mp eA
  obtain ⟨eB0, eB1⟩ := (transEq_iff P i j _ _ _).mp eB
  have e : embPt P (4 * b + 2) + shiftPt P i j q = embPt P (4 * k + 2) := by
    rw [embPt_bond P (by omega) (by norm_num), embPt_bond P hk (by norm_num)]
    refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
    · rw [← eA0, ← eB0]; push_cast; ring
    · rw [← eA1, ← eB1]; push_cast; ring
  have hy : embPt P (4 * b + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k 0 := by
    have e2 : embPt P (4 * b + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
        glueMid P k - shiftPt P i j 1 := by
      rw [← embPt_glueMid P hk, ← e, hsplit, ← add_assoc, add_sub_cancel_right]
    rw [e2]
    refine Prod.ext ?_ ?_ <;>
      simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add] <;> push_cast <;> ring
  have hR : (h.sideCut hst).ClosedRight (shieldRayPt P i j k 0) := by
    rw [← hy]
    exact h.confinement hm hst hext (q - 1) (by omega) (4 * b + 2) (by omega) (by omega)
  have hon : h.cut.OnCut (shieldRayPt P i j k 0) :=
    (h.claim34 0).1.mp ((h.side_facts hm hst).1 _ hR)
  rcases h.cut_closedRight_side hm hst hon hR with ⟨t', h1, h2, et⟩ | ⟨r, hr, er⟩
  · rw [← hy] at et
    by_cases h42 : t' = 4 * k + 2
    · rw [h42, ← e, hsplit, ← add_assoc] at et
      have := congrArg Prod.fst et
      simp only [shiftPt, Prod.fst_add] at this
      linarith
    by_cases h40 : t' % 4 = 0
    · have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      have e' : embPt P (4 * b + 2) =
          scale4Position (pathPos P (t' / 4)) - shiftPt P i j ((q - 1 : ℕ) : ℤ) := by
        rw [← ec, ← et]; simp
      have := embPt_tile_index P (by omega) (by
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _,
          by rw [← mul_sub]; exact dvd_mul_right _ _⟩) e'
      omega
    · have eτ : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ] at et
      rcases embPt_overlap P i j ((q - 1 : ℕ) : ℤ) (b := b) (c := t' / 4) (l := 2) (l' := t' % 4)
          (by omega) (by omega) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩ et with
        ⟨-, e2, hl⟩ | ⟨-, e2, hl⟩
      · exact hext.no_later (b' := b + 1) (q := q - 1) (c := t' / 4 + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega) e2
      · exact hext.no_later (b' := b + 1) (q := q - 1) (c := t' / 4) (by omega) (by omega)
          (by omega) (by omega) (by omega) e2
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1] at hx
    simp only [shieldRayPt, shieldBase, Prod.fst_add] at hx
    omega

/-- For `q ≥ 2`, the points of `E[P_{b..m}] + q·w` after its start are off `h_n`. -/
theorem OrdinaryState.translate_off_side {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) {τ : ℕ} (h1 : 4 * b < τ) (h2 : τ ≤ 4 * m) :
    ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  intro hon
  obtain ⟨⟨eA, eB⟩, -⟩ := hst.contact_step hm hext hq
    (h.confinement hm hst hext (q - 1) (by omega)) h1 h2 hon
  exact hst.no_exit hm hext hq (by omega) eA eB

/-- For `q ≥ 2`, the points of `E[P_{b..m}] + q·w` after its start are off `c`. -/
theorem OrdinaryState.translate_off_cut {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) {τ : ℕ} (h1 : 4 * b < τ) (h2 : τ ≤ 4 * m) :
    ¬h.cut.OnCut (embPt P τ + shiftPt P i j q) := fun hon =>
  hst.translate_off_side hm hext hq h1 h2 (h.sideCut_onCut_of_cut hm hst hon
    (h.confinement hm hst hext q (by omega) τ (by omega) h2))

/-- E2 on `c`: for `q > t`, `P_b + q·w` is off `c`. -/
theorem OrdinaryState.start_off_cut {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : t < q) : ¬h.cut.OnCut (embPt P (4 * b) + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hbm := hext.cand.2.1
  have ht := hext.cand.2.2.1
  have hR := h.confinement hm hst hext q (by omega) (4 * b) le_rfl (by omega)
  rcases h.cut_closedRight_side hm hst hon hR with ⟨t', h1, h2, et⟩ | ⟨r, hr, er⟩
  · rw [embPt_tile P (by omega)] at et
    have ht' : t' % 4 = 0 := embPt_tile_index P (by omega) (by
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩) et.symm
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at et
    exact hext.no_higher (q := q) (c := t' / 4) hq (by have := hst.contact.lo; omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ et)
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1, embPt_tile P (by omega)] at hx
    have hc := h.mid_k_col
    simp only [scale4Position, shiftPt, Prod.fst_add, glueMid, scale4Midpoint] at hx
    omega

/-- **Row 36i, the equation `P_τ + q·w = P_m`** (F2 §1.4, "impossible when `m' > m`").  A point
of `E[P_{b..m}] + q·w` (`q ≥ 1`) is never `pos(P_m)` when `m < m'`. -/
theorem OrdinaryState.translate_ne_end {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f)
    {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m') (hB : m < m') {q : ℕ} (hq : 1 ≤ q)
    {τ : ℕ} (h1 : 4 * b ≤ τ) (h2 : τ ≤ 4 * m)
    (e : embPt P τ + shiftPt P i j q = scale4Position (pathPos P m)) : False := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hw := h.vector_east
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hτ : τ % 4 = 0 := by
    have e' : embPt P τ = scale4Position (pathPos P m) - shiftPt P i j q := by rw [← e]; simp
    refine embPt_tile_index P (by omega) ?_ e'
    simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
    exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
  have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
    rw [← embPt_tile P (by omega)]; congr 1; omega
  rw [eb] at e
  have e1 := transEq_of_scale4 P i j _ _ _ e
  rcases lt_or_eq_of_le (show b ≤ τ / 4 by omega) with hlt | heq
  · exact hext.no_later hlt (by omega) hq (by omega) (by omega) e1
  · rw [← heq] at e1
    rcases lt_trichotomy t q with htq | rfl | hqt
    · exact hext.no_higher htq (by omega) (by omega) e1
    · have := pathPos_inj P (by omega) (by omega) (e1.symm.trans ebt)
      omega
    · obtain ⟨e10, e11⟩ := (transEq_iff P i j _ _ _).mp e1
      obtain ⟨eb0, eb1⟩ := (transEq_iff P i j _ _ _).mp ebt
      rcases lt_or_eq_of_le hbm with hbm' | rfl
      · refine hext.no_later (b' := m) (q := t - q) (c := m') hbm' le_rfl (by omega) hm1 hm2 ?_
        rw [transEq_iff]
        push_cast [Nat.cast_sub hqt.le]
        constructor <;> nlinarith
      · have : (q : ℤ) * (pathPos P j 0 - pathPos P i 0) = 0 := by linarith
        have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
        have := mul_pos hq0 (show (0 : ℤ) < pathPos P j 0 - pathPos P i 0 by omega)
        omega

end NoExit

/-! ## Row 36i: H1′–H3′ -/

section CaseB

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36i, H1′** (mrw. 2252–2258; F2 §1.4): `f'` is the simple curve
`concat(f, E[P_{b..m}]^←) + t·w`, its tail is `L_{m₀}^← + (s + t)·w`, its pieces are the old
pieces translated by `t·w` and one reversed piece `E[P_{b..m}] + t·w`, and it ends at
`P_b + t·w = P_{m'}`. -/
theorem IsShield.caseB_shape (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m') :
    StateCurveShape P i j k m₀ m' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.shape.cutoff_nonpos
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hf0 := hst.f0
  have hEinj : ∀ {t t' : ℕ}, t ≤ 4 * k + 2 → t' ≤ 4 * k + 2 → embPt P t = embPt P t' →
      t = t' := fun _ _ e => embPt_inj P (by omega) (by omega) e
  -- the end point
  have hend : caseBCurve P i j b m t f 0 = scale4Position (pathPos P m') := by
    rw [← scale4_of_transEq P i j b m' t ebt]
    rcases caseBCurve_cases P i j b m t f hbm le_rfl with ⟨h1, e⟩ | ⟨n, hn, hz, e⟩
    · have hb : b = m := by omega
      rw [e, show (0 : ℤ) + 4 * ((m : ℤ) - b) = 0 by omega, hst.shape.endpoint, hb]
    · have : n = 0 := by omega
      subst this
      rw [e, Nat.add_zero, embPt_tile P (by omega)]
  -- piece bookkeeping of `f`
  obtain ⟨N, bs, p, q, r, rev, h0, hN, hpc⟩ := hst.shape.pieces
  have hmono : ∀ l ≤ N, bs l ≤ 0 := by
    have key : ∀ d l, l + d = N → bs l ≤ bs N := by
      intro d
      induction d with
      | zero => intro l hl; rw [show l = N by omega]
      | succ d ih =>
        intro l hl
        obtain ⟨-, h2, -, h4, -⟩ := hpc l (by omega)
        have := ih (l + 1) (by omega)
        omega
    intro l hl
    have := key (N - l) l (by omega)
    omega
  refine ⟨?_, ?_, ?_, hend, ?_, ?_, hm1, hm2⟩
  · unfold caseBCutoff; omega
  · -- unit steps
    intro z hz
    by_cases h1 : z + 1 ≤ -(4 * ((m : ℤ) - b))
    · rw [caseBCurve_first P i j b m t f h1, caseBCurve_first P i j b m t f (by omega)]
      apply unitStep_add
      have := hst.shape.step (z + 4 * ((m : ℤ) - b)) (by omega)
      rwa [show z + 4 * ((m : ℤ) - b) + 1 = z + 1 + 4 * ((m : ℤ) - b) by ring] at this
    by_cases h2 : z ≤ -(4 * ((m : ℤ) - b))
    · rw [caseBCurve_first P i j b m t f h2, show z + 4 * ((m : ℤ) - b) = 0 by omega, hf0,
        show z + 1 = -((4 * (m - b) - 1 : ℕ) : ℤ) by omega,
        caseBCurve_second P i j b m t f (by omega)]
      apply unitStep_add
      rw [show 4 * b + (4 * (m - b) - 1) = 4 * m - 1 by omega]
      have := embPt_step P (t := 4 * m - 1) (by omega)
      rw [show 4 * m - 1 + 1 = 4 * m by omega] at this
      exact this.symm
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨(-z).toNat, by omega⟩
      rw [caseBCurve_second P i j b m t f (by omega),
        show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by omega, caseBCurve_second P i j b m t f (by omega)]
      apply unitStep_add
      have := embPt_step P (t := 4 * b + (n - 1)) (by omega)
      rw [show 4 * b + (n - 1) + 1 = 4 * b + n by omega] at this
      exact this.symm
  · -- simplicity
    have mixed : ∀ z n, z ≤ -(4 * ((m : ℤ) - b)) → n < 4 * (m - b) →
        caseBCurve P i j b m t f z ≠ caseBCurve P i j b m t f (-(n : ℤ)) := by
      intro z n hz hn e
      rw [caseBCurve_first P i j b m t f hz, caseBCurve_second P i j b m t f hn] at e
      have e' := add_right_cancel e
      have hon : h.cut.OnCut (f (z + 4 * ((m : ℤ) - b))) := by
        rw [e']; exact h.onCut_embPt (by omega) (by omega)
      have hz0 := (hst.inC _ (by omega)).2.mp hon
      rw [hz0, hf0] at e'
      have := hEinj (by omega) (by omega) e'
      omega
    intro z z' hz hz' e
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
      rcases caseBCurve_cases P i j b m t f hbm hz' with ⟨h1', e1'⟩ | ⟨n', hn', rfl, e1'⟩
    · rw [e1, e1'] at e
      have := hst.shape.simple _ _ (by omega) (by omega) (add_right_cancel e)
      omega
    · exact absurd e (mixed z n' h1 hn')
    · exact absurd e.symm (mixed z' n h1' hn)
    · rw [e1, e1'] at e
      have := hEinj (by omega) (by omega) (add_right_cancel e)
      omega
  · -- the tail
    intro n
    unfold caseBCutoff
    rw [caseBCurve_first P i j b m t f (by omega),
      show a - 4 * ((m : ℤ) - b) - n + 4 * ((m : ℤ) - b) = a - n by ring, hst.shape.tail n,
      add_assoc, ← shiftPt_add, Nat.cast_add]
  · -- the pieces
    refine ⟨N + 1, fun l => if l ≤ N then bs l - 4 * ((m : ℤ) - b) else 0,
      fun l => if l < N then p l else b, fun l => if l < N then q l else m,
      fun l => if l < N then r l + t else t, fun l => if l < N then rev l else true, ?_, ?_, ?_⟩
    · simp [h0, caseBCutoff]
    · simp
    · intro l hl
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hl | heq
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hpc l hl
        have hbl := hmono (l + 1) (by omega)
        simp only [if_pos hl, if_pos hl.le, if_pos (show l + 1 ≤ N by omega)]
        refine ⟨h1, h2, h3, by rw [h4]; ring, ?_⟩
        intro n hn
        have := h5 n hn
        rw [caseBCurve_first P i j b m t f (by omega),
          show bs l - 4 * ((m : ℤ) - b) + n + 4 * ((m : ℤ) - b) = bs l + n by ring, this,
          add_assoc, ← shiftPt_add, Nat.cast_add]
      · rw [heq]
        simp only [lt_irrefl, if_false, le_refl, if_true, hN, show ¬(N + 1 ≤ N) by omega]
        refine ⟨by omega, hbm, by omega, by ring, ?_⟩
        intro n hn
        rw [zero_sub, caseBCurve_last P i j b m t f hbm hf0 hn]
        simp

/-- **Row 36i, H2′** (mrw. 2259–2263; F2 §1.4): `f' ⊆ C` and `f' ∩ c = {P_{m'}}`. -/
theorem IsShield.caseB_inC (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
        (hext : ExtremalContact P i j k u m b t m') :
    StateCurveInWorkspace h (caseBCurve P i j b m t f) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hside := h.side_facts hm hst
  have hend : h.cut.OnCut (caseBCurve P i j b m t f 0) := by
    rw [(h.caseB_shape hst hext).endpoint, ← embPt_tile P (by omega)]
    exact h.onCut_embPt (by omega) (by omega)
  have hCR : ∀ z : ℤ, z ≤ 0 → h.cut.ClosedRight (caseBCurve P i j b m t f z) := by
    intro z hz
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e⟩ | ⟨n, hn, rfl, e⟩
    · rw [e]
      rcases eq_or_lt_of_le ht with ht1 | ht2
      · rw [← ht1, Nat.cast_one]
        exact Or.inr (hst.fw_strictRight hm (by omega))
      · exact hside.1 _ (Or.inr (hst.fq_strictRight ht2 (by omega)))
    · rw [e]
      exact hside.1 _ (h.confinement hm hst hext t ht (4 * b + n) (by omega) (by omega))
  have hoff : ∀ z : ℤ, z < 0 → ¬h.cut.OnCut (caseBCurve P i j b m t f z) := by
    intro z hz
    rcases caseBCurve_cases P i j b m t f hbm hz.le with ⟨h1, e⟩ | ⟨n, hn, rfl, e⟩
    · rw [e]
      exact (hst.sep t ht).2 _ (by omega)
    · rw [e]
      rcases eq_or_lt_of_le ht with ht1 | ht2
      · rw [← ht1, Nat.cast_one]
        intro hon
        have hx := hst.contact.cut_once _ ⟨4 * b + n, by omega, by omega, rfl⟩ hon
        rw [← hst.uv, ← embPt_tile P (by omega)] at hx
        have := embPt_inj P (by omega) (by omega) (add_right_cancel hx)
        omega
      · exact hst.translate_off_cut hm hext ht2 (by omega) (by omega)
  intro z hz
  refine ⟨hCR z hz, ?_⟩
  rcases eq_or_lt_of_le hz with rfl | hz'
  · exact iff_of_true hend rfl
  · exact iff_of_false (hoff z hz') (by omega)

/-- **Row 36i, H3′** (mrw. 2264–2297, S40 corrected to `t·w`; F2 §1.4, four pairs and the
equation `P_b + q·w = P_m` excluded for `q > t`, `q = t`, `q < t`). -/
theorem IsShield.caseB_sep (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    (hB : m < m') : StateCurveSeparated h (caseBCurve P i j b m t f) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  obtain ⟨hub, hbm, ht, hm1, hm2, ebt⟩ := hext.cand
  have hside := h.side_facts hm hst
  have hadd : ∀ (x : Point) (q : ℕ), x + shiftPt P i j t + shiftPt P i j q =
      x + shiftPt P i j ((t + q : ℕ) : ℤ) := by
    intro x q
    rw [add_assoc, ← shiftPt_add, Nat.cast_add]
  intro q hq
  refine ⟨?_, ?_⟩
  · intro z z' hz hz' e
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
      rcases caseBCurve_cases P i j b m t f hbm hz' with ⟨h1', e1'⟩ | ⟨n', hn', rfl, e1'⟩ <;>
      rw [e1, e1', add_right_comm] at e <;> have e' := add_right_cancel e
    · exact (hst.sep q hq).1 _ _ (by omega) (by omega) e'
    · exact (hst.sep q hq).2 (z + 4 * ((m : ℤ) - b)) (by omega)
        (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
    · have hR := h.confinement hm hst hext q hq (4 * b + n) (by omega) (by omega)
      rw [e'] at hR
      obtain ⟨hz0, -⟩ := hst.f_closedRight hm (by omega) hR
      rw [hz0, hst.shape.endpoint] at e'
      exact hst.translate_ne_end hext hB hq (by omega) (by omega) e'
    · have hR := h.confinement hm hst hext q hq (4 * b + n) (by omega) (by omega)
      rw [e'] at hR
      have := (hside.2 (4 * b + n') (by omega) (by omega)).mp hR
      omega
  · intro z hz
    rcases caseBCurve_cases P i j b m t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩
    · rw [e1, hadd]
      exact (hst.sep (t + q) (by omega)).2 _ (by omega)
    · rw [e1, hadd]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rw [Nat.add_zero]
        exact hst.start_off_cut hm hext (by omega)
      · exact hst.translate_off_cut hm hext (by omega) (by omega) (by omega)

/-- **Row 36i** (I9, mrw. 2247–2297; S40): in Case B (`m < m'`) the extended curve
`f' = concat(f, E[P_{b..m}]^←) + t·P_iP_j` satisfies H1′–H3′ at level `s + t`.  H4′ is not
claimed here (row 36j). -/
theorem IsShield.caseB_partialState (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    (hB : m < m') :
    PartialState h m₀ m' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f) :=
  ⟨h.caseB_shape hst hext, h.caseB_inC hm hst hext, h.caseB_sep hm hst hext hB⟩

end CaseB

end MRW20
end Tile
