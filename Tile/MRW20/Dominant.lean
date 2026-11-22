/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Workspace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# MRW20 dominant tile `P_{m₀}` and the split of the workspace (rows 21–24, 26, 27)

MRW20 PLAN v10 §2 rows **21** (the ray `ρ` and the dominant tile `P_{m₀}`, mrw. 907–918,
repaired S18: the supporting functional `H₄ = v_x·Y − v_y·(X − 4x_i − 2)` at scale four, with
the eligibility "the ray of vector `P_iP_j` through the tile starts on `l^i`", and the witness
`P_j` when `v_y < 0`), **22** (Claim 3.5, mrw. 944–950: `m₀ > i + 1` when `j < k`), **23**
(Claim 3.6, mrw. 952–980), **24** (Claim 3.7, mrw. 982–988), **26** (the subsidiary cut
`c^{m₀}` and the split `C = C⁻ ∪ C⁺`, mrw. 1041–1057), **27** (Claim 3.9, mrw. 1082–1095).
Module map §5.2 (`MRW20/Dominant`).

* `embPt P t` — the micro point `t` of `E[P]` (scale four, `P_n` at `t = 4n`).
* `H4`, `Eligible`, `IsDominant` — the selection criteria of row 21 only; no conclusion of
  Claims 3.5–3.9 is a field.  `eligible_iff_ray` reads `Eligible` as "on a ray of vector
  `P_iP_j` starting on `l^i`" over `ℚ`; `IsShield.exists_dominant` produces `m₀`.
* `domRay P m` — the closed south ray `L_m` (micro points); `domRayShift P i j m n` — its
  translate by `n·P_iP_j`.
* `IsShield.dominantCut` — `c^{m₀}`; `IsShield.cPlus`, `IsShield.cMinus` — `C⁺`, `C⁻`.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## Row 21: the functional `H₄`, eligibility and the dominant index -/

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The micro point `t` of the embedding `E[P]` (canonical micro walk of the position path). -/
def embPt (P : TypedPath 2 law) (t : ℕ) : Point :=
  MicroPath.pt (microWalk (positionPath P)) t

/-- **Row 21 (NEW-14, S18).** The supporting functional of the ray family of vector
`v = P_iP_j` from the glue column of `l^i`, at scale four:
`H₄(p) = v_x · 4p_y − v_y · (4p_x − 4x_i − 2)`.  For `v_x > 0` the ray of vector `v` through
`p` meets the line `x = x_i + 1/2` at height `s` with `H₄(p) = 4 v_x s` (`eligible_iff_ray`),
so lower rays have smaller `H₄`; the sign of `v_y` is unrestricted. -/
def H4 (P : TypedPath 2 law) (i j : ℕ) (p : Position 2) : ℤ :=
  (pathPos P j 0 - pathPos P i 0) * (4 * p 1) -
    (pathPos P j 1 - pathPos P i 1) * (4 * p 0 - 4 * pathPos P i 0 - 2)

/-- **Row 21 (mrw. 909–911).** `P_a` (`i + 1 ≤ a ≤ k`) lies on a ray of vector `P_iP_j`
that starts on `l^i` (closed, start `l^i(0)` included): the tile is east of the glue column
(`x_a > x_i`) and the ray meets that column at or below `y_i` (`H₄ ≤ 4 v_x y_i`). -/
structure Eligible (P : TypedPath 2 law) (i j k a : ℕ) : Prop where
  lo : i + 1 ≤ a
  hi : a ≤ k
  east : pathPos P i 0 < pathPos P a 0
  below : H4 P i j (pathPos P a) ≤ 4 * (pathPos P j 0 - pathPos P i 0) * pathPos P i 1

/-- **Row 21 (mrw. 909–918), the dominant index `m₀`.**  `P_m` is eligible, its ray is the
lowest one (`H₄` minimal among eligible tiles, i.e. `m` is on `ρ`), and it is the easternmost
eligible tile on that ray.  Selection criteria only (NEW-15). -/
structure IsDominant (P : TypedPath 2 law) (i j k m : ℕ) : Prop where
  eligible : Eligible P i j k m
  lowest : ∀ a, Eligible P i j k a → H4 P i j (pathPos P m) ≤ H4 P i j (pathPos P a)
  eastmost : ∀ a, Eligible P i j k a → H4 P i j (pathPos P a) = H4 P i j (pathPos P m) →
    pathPos P a 0 ≤ pathPos P m 0

/-- **Row 23 data.** The closed south ray `L_m` from `pos(P_m)` (micro points). -/
def domRay (P : TypedPath 2 law) (m : ℕ) : Set Point :=
  {x | x.1 = 4 * pathPos P m 0 ∧ x.2 ≤ 4 * pathPos P m 1}

/-- **Rows 23, 25, 27 data.** The translate `L_m + n·P_iP_j` (`n` may be negative). -/
def domRayShift (P : TypedPath 2 law) (i j m : ℕ) (n : ℤ) : Set Point :=
  {x | x.1 = 4 * (pathPos P m 0 + n * (pathPos P j 0 - pathPos P i 0)) ∧
    x.2 ≤ 4 * (pathPos P m 1 + n * (pathPos P j 1 - pathPos P i 1))}

/-- **Row 21, faithfulness of `Eligible`** (for `x(P_iP_j) > 0`): `P_a` is eligible iff
`i + 1 ≤ a ≤ k` and `pos(P_a) = (x_i + 1/2, s) + t·P_iP_j` for some `s ≤ y_i` and `t ≥ 0`;
then `H₄(P_a) = 4 v_x s`. -/
theorem eligible_iff_ray (P : TypedPath 2 law) {i j k a : ℕ}
    (hv : 0 < pathPos P j 0 - pathPos P i 0) :
    Eligible P i j k a ↔ i + 1 ≤ a ∧ a ≤ k ∧
      ∃ s t : ℚ, s ≤ pathPos P i 1 ∧ 0 ≤ t ∧
        (pathPos P a 0 : ℚ) = pathPos P i 0 + 1 / 2 + t * (pathPos P j 0 - pathPos P i 0) ∧
        (pathPos P a 1 : ℚ) = s + t * (pathPos P j 1 - pathPos P i 1) ∧
        (H4 P i j (pathPos P a) : ℚ) = 4 * (pathPos P j 0 - pathPos P i 0) * s := by
  have hv' : (0 : ℚ) < (pathPos P j 0 : ℚ) - pathPos P i 0 := by exact_mod_cast hv
  constructor
  · rintro ⟨hlo, hhi, heast, hbelow⟩
    refine ⟨hlo, hhi, (pathPos P a 1 : ℚ) - ((pathPos P a 0 - pathPos P i 0 - 1 / 2) /
      (pathPos P j 0 - pathPos P i 0)) * (pathPos P j 1 - pathPos P i 1),
      (pathPos P a 0 - pathPos P i 0 - 1 / 2) / (pathPos P j 0 - pathPos P i 0), ?_, ?_, ?_,
      by ring, ?_⟩
    · have hH : (H4 P i j (pathPos P a) : ℚ) ≤
          4 * ((pathPos P j 0 : ℚ) - pathPos P i 0) * pathPos P i 1 := by exact_mod_cast hbelow
      unfold H4 at hH
      push_cast at hH
      rw [← mul_le_mul_iff_of_pos_left (show (0 : ℚ) < 4 * ((pathPos P j 0 : ℚ) - pathPos P i 0)
        by linarith)]
      have e : 4 * ((pathPos P j 0 : ℚ) - pathPos P i 0) *
          ((pathPos P a 1 : ℚ) - (pathPos P a 0 - pathPos P i 0 - 1 / 2) /
            (pathPos P j 0 - pathPos P i 0) * (pathPos P j 1 - pathPos P i 1)) =
          ((pathPos P j 0 : ℚ) - pathPos P i 0) * (4 * pathPos P a 1) -
            ((pathPos P j 1 : ℚ) - pathPos P i 1) * (4 * pathPos P a 0 - 4 * pathPos P i 0 -
                2) := by
        field_simp
        ring
      rw [e]
      linarith
    · have : (pathPos P i 0 : ℚ) + 1 ≤ pathPos P a 0 := by exact_mod_cast heast
      exact div_nonneg (by linarith) hv'.le
    · field_simp
      ring
    · unfold H4
      push_cast
      field_simp
      ring
  · rintro ⟨hlo, hhi, s, t, hs, ht, hx, hy, -⟩
    refine ⟨hlo, hhi, ?_, ?_⟩
    · have : (pathPos P i 0 : ℚ) < pathPos P a 0 := by
        rw [hx]; nlinarith [mul_nonneg ht hv'.le]
      exact_mod_cast this
    · have e : (H4 P i j (pathPos P a) : ℚ) = 4 * ((pathPos P j 0 : ℚ) - pathPos P i 0) * s := by
        unfold H4; push_cast; rw [hx, hy]; ring
      have : (H4 P i j (pathPos P a) : ℚ) ≤
          4 * ((pathPos P j 0 : ℚ) - pathPos P i 0) * pathPos P i 1 := by
        rw [e]; exact mul_le_mul_of_nonneg_left hs (by linarith)
      exact_mod_cast this

/-- The tile point `4n` of the embedding is `pos(P_n)` at scale four. -/
theorem embPt_tile (P : TypedPath 2 law) {n : ℕ} (hn : n + 1 < P.nodes.length) :
    embPt P (4 * n) = scale4Position (pathPos P n) := by
  have := microWalk_glue (positionPath P) (c := n) (by rw [positionPath_length]; exact hn)
    (k := 0) (by norm_num)
  rw [add_zero, segPt_zero, positionPath_vertexAt P (by omega)] at this
  exact this

/-- The micro point `4c + l` (`l ≤ 4`) of the embedding lies on bond `c`. -/
theorem embPt_bond (P : TypedPath 2 law) {c : ℕ} (hc : c + 1 < P.nodes.length) {l : ℕ}
    (hl : l ≤ 4) : embPt P (4 * c + l) = segPt (pathPos P c) (pathPos P (c + 1)) l := by
  have := microWalk_glue (positionPath P) (c := c) (by rw [positionPath_length]; exact hc)
    (k := l) hl
  rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hc] at this
  exact this

/-- **Column lemma.**  A point of `E[P_{a..b}]` on the tile column `4c` lies in the cell
column of a tile `P_n`, `a ≤ n ≤ b`, with `x_n = c` and `4y_n ≤ y < 4y_n + 4`. -/
theorem embPt_column (P : TypedPath 2 law) {a b t : ℕ} (hb : b + 1 < P.nodes.length)
    (h1 : 4 * a ≤ t) (h2 : t ≤ 4 * b) {c : ℤ} (hc : (embPt P t).1 = 4 * c) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ pathPos P n 0 = c ∧ 4 * pathPos P n 1 ≤ (embPt P t).2 ∧
      (embPt P t).2 < 4 * pathPos P n 1 + 4 := by
  have hq : t / 4 + 1 < P.nodes.length := by omega
  have e := embPt_bond P hq (l := t % 4) (by omega)
  rw [Nat.div_add_mod] at e
  rw [e] at hc ⊢
  rcases segPt_cases (pathPos_adjacent P hq) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] at hc ⊢ <;> dsimp only at hc ⊢
  · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hl : t % 4 = 0
    · exact ⟨t / 4, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨t / 4 + 1, by omega, by omega, by omega, by omega, by omega⟩

end Defs

/-! ## Rows 21–24 -/

section Rows

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m : ℕ}

/-- **Row 21 — existence of the dominant index** (mrw. 909–918, S18).  The eligible set is
nonempty: `P_{i+1}` if `v_y ≥ 0`, `P_j` if `v_y < 0` (`i < j ≤ k`); take a minimum of `H₄`,
then the easternmost tile among the minimizers. -/
theorem IsShield.exists_dominant (h : IsShield S P i j k) : ∃ m, IsDominant P i j k m := by
  classical
  have hv := h.vector_east
  have hij := h.lt_ij
  have hjk := h.le_jk
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hne : ∃ a, Eligible P i j k a := by
    by_cases hvy : 0 ≤ pathPos P j 1 - pathPos P i 1
    · refine ⟨i + 1, le_rfl, by omega, by omega, ?_⟩
      have e : H4 P i j (pathPos P (i + 1)) = 4 * (pathPos P j 0 - pathPos P i 0) *
          pathPos P i 1 - 2 * (pathPos P j 1 - pathPos P i 1) := by
        unfold H4; rw [hx1, hy1]; ring
      rw [e]; linarith
    · refine ⟨j, by omega, hjk, hv, ?_⟩
      have e : H4 P i j (pathPos P j) = 4 * (pathPos P j 0 - pathPos P i 0) *
          pathPos P i 1 + 2 * (pathPos P j 1 - pathPos P i 1) := by
        unfold H4; ring
      rw [e]; linarith
  obtain ⟨a0, ha0⟩ := hne
  set E := (Finset.Icc (i + 1) k).filter (fun a => Eligible P i j k a) with hE
  have memE : ∀ a, a ∈ E ↔ Eligible P i j k a := by
    intro a
    rw [hE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.lo, h.hi⟩, h⟩⟩
  obtain ⟨m0, hm0, hmin⟩ := E.exists_min_image (fun a => H4 P i j (pathPos P a))
    ⟨a0, (memE a0).mpr ha0⟩
  set E' := E.filter (fun a => H4 P i j (pathPos P a) = H4 P i j (pathPos P m0)) with hE'
  obtain ⟨m, hm, hmax⟩ := E'.exists_max_image (fun a => pathPos P a 0)
    ⟨m0, Finset.mem_filter.mpr ⟨hm0, rfl⟩⟩
  rw [hE', Finset.mem_filter] at hm
  refine ⟨m, (memE m).mp hm.1, fun a ha => ?_, fun a ha hH => ?_⟩
  · rw [hm.2]; exact hmin a ((memE a).mpr ha)
  · exact hmax a (Finset.mem_filter.mpr ⟨(memE a).mpr ha, hH.trans hm.2⟩)

/-- **Row 22 — Claim 3.5** (mrw. 944–950, S17/X10).  If `j < k` then `m₀ > i + 1`: otherwise
`P_{j+1} = P_{i+1} + P_iP_j` is eligible with the same `H₄` and lies further east.  (`j < k`
is the branch condition established by Claim 3.11, not a property of every shield.) -/
theorem IsShield.claim35 (h : IsShield S P i j k) (hjk : j < k) (hm : IsDominant P i j k m) :
    i + 1 < m := by
  have hv := h.vector_east
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  by_contra hlt
  have hmi : m = i + 1 := by have := hm.eligible.lo; omega
  subst hmi
  have hH : H4 P i j (pathPos P (j + 1)) = H4 P i j (pathPos P (i + 1)) := by
    unfold H4; rw [hx1, hy1, hxj, hyj]; ring
  have hel : Eligible P i j k (j + 1) :=
    ⟨by have := h.lt_ij; omega, hjk, by omega, by rw [hH]; exact hm.eligible.below⟩
  have := hm.eastmost (j + 1) hel hH
  omega

/-- **Row 23 — Claim 3.6** (mrw. 952–980).  (1) `L_{m₀}` meets `E[P_{i+1..k}]` only at
`pos(P_{m₀})`; (2) for every integer `n > 0`, `L_{m₀} + n·P_iP_j` misses `E[P_{i+1..k}]`.
`E[P_{i+1..k}]` is the micro walk between the tile points `4(i+1)` and `4k`. -/
theorem IsShield.claim36 (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k → embPt P t ∈ domRay P m →
      embPt P t = scale4Position (pathPos P m)) ∧
    ∀ n : ℕ, 0 < n → ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k →
      embPt P t ∉ domRayShift P i j m n := by
  have hv := h.vector_east
  have hk := h.lt_len
  have hme := hm.eligible
  constructor
  · rintro t h1 h2 ⟨hx, hy⟩
    obtain ⟨n, hn1, hn2, hxn, hyn1, hyn2⟩ := embPt_column P (a := i + 1) hk h1 h2 hx
    by_cases hlt : pathPos P n 1 < pathPos P m 1
    · exfalso
      have e : H4 P i j (pathPos P n) = H4 P i j (pathPos P m) +
          4 * ((pathPos P j 0 - pathPos P i 0) * (pathPos P n 1 - pathPos P m 1)) := by
        unfold H4; rw [hxn]; ring
      have hneg : (pathPos P j 0 - pathPos P i 0) * (pathPos P n 1 - pathPos P m 1) < 0 :=
        mul_neg_of_pos_of_neg (by omega) (by omega)
      have hel : Eligible P i j k n :=
        ⟨hn1, hn2, by have := hme.east; omega, by have := hme.below; omega⟩
      have := hm.lowest n hel
      omega
    · exact Prod.ext (by rw [hx]; rfl) (by show _ = 4 * pathPos P m 1; omega)
  · rintro n hn t h1 h2 ⟨hx, hy⟩
    obtain ⟨T, hT1, hT2, hxT, hyT1, -⟩ := embPt_column P (a := i + 1) hk h1 h2 hx
    have hnv : 0 < (n : ℤ) * (pathPos P j 0 - pathPos P i 0) := mul_pos (by omega) (by omega)
    have hD : 0 ≤ (pathPos P j 0 - pathPos P i 0) *
        (pathPos P m 1 + n * (pathPos P j 1 - pathPos P i 1) - pathPos P T 1) :=
      mul_nonneg (by omega) (by linarith)
    have e : H4 P i j (pathPos P T) = H4 P i j (pathPos P m) -
        4 * ((pathPos P j 0 - pathPos P i 0) *
          (pathPos P m 1 + n * (pathPos P j 1 - pathPos P i 1) - pathPos P T 1)) := by
      unfold H4; rw [hxT]; ring
    have hel : Eligible P i j k T :=
      ⟨hT1, hT2, by have := hme.east; linarith, by have := hme.below; linarith⟩
    have h1' := hm.lowest T hel
    have h2' := hm.eastmost T hel (by linarith)
    linarith

/-- A south ray whose column is east of the start column of a south/north cut and which
avoids the cut lies strictly right of it (G1.18-cal with `d = south`). -/
theorem south_strictRight (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {x : Point} (hX : κ.X0 ≤ x.1)
    (hoff : ∀ r : ℕ, ¬κ.OnCut (x.1, x.2 - r)) : κ.StrictRight x := by
  have hc : AxisSign.negative.coefficient = -1 := rfl
  have hoff' : ∀ n : ℕ, 1 ≤ n →
      ¬κ.OnCut (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) := by
    intro n hn
    have e : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ)) : Point) =
        (x.1, x.2 - ((n - 1 : ℕ) : ℤ)) :=
      Prod.ext rfl (by simp only [hc]; push_cast [Nat.cast_sub hn]; ring)
    rw [e]; exact hoff (n - 1)
  have hcal := κ.g1_18_cal (x.1, x.2 + 1) .negative (Or.inl hd0.symm) 1 (Or.inr rfl)
    (fun n => (x.1, x.2 + 1 + AxisSign.negative.coefficient * (n : ℤ))) (fun _ => rfl)
    hoff' 1 le_rfl
  have hx : ((x.1, x.2 + 1 + AxisSign.negative.coefficient * ((1 : ℕ) : ℤ)) : Point) = x :=
    Prod.ext rfl (by simp only [hc]; push_cast; ring)
  simp only at hcal
  rw [hx] at hcal
  refine hcal.2.2.mpr ?_
  have hF : κ.farCount .negative (x.1, x.2 + 1).1 = 1 := by
    unfold TwoEndedCut.farCount
    rw [(TwoEndedCut.ind_eq_one_iff _).mpr ⟨hd0, hX⟩,
      TwoEndedCut.ind_false _ (fun h => by have := h.1; rw [hd1] at this; cases this)]
    rfl
  rw [hF, (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩]
  rfl

/-! ## Row 24: Claim 3.7 -/

/-- Points of bond `i` strictly between its midpoint and `P_{i+1}` are on no tile column. -/
theorem IsShield.embPt_i_col (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t < 4 * (i + 1)) (c : ℤ) : (embPt P t).1 ≠ 4 * c := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  have e := embPt_bond P (c := i) (by omega) (l := t - 4 * i) (by omega)
  rw [show 4 * i + (t - 4 * i) = t by omega] at e
  rw [e]
  rcases segPt_cases (pathPos_adjacent P (a := i) (by omega)) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] <;> dsimp only <;> omega

/-- Points of bond `k` strictly between `P_k` and its midpoint are on no tile column (glue `k`
is horizontal, being visible from the north). -/
theorem IsShield.embPt_k_col (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * k < t)
    (h2 : t ≤ 4 * k + 2) (c : ℤ) : (embPt P t).1 ≠ 4 * c := by
  have hk := h.lt_len
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  have e := embPt_bond P (c := k) hk (l := t - 4 * k) (by omega)
  rw [show 4 * k + (t - 4 * k) = t by omega] at e
  rw [e]
  rcases segPt_cases (pathPos_adjacent P hk) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;> rw [ea] <;> dsimp only <;> omega

theorem IsShield.cut_X0 (h : IsShield S P i j k) : h.cut.X0 = 4 * pathPos P i 0 + 2 := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hx1, -⟩ := (gluePoints_east_iff P i).mp h.east_i
  have e : h.cut.core.pt 0 =
      scale4Midpoint ((positionPath P).vertexAt i) ((positionPath P).vertexAt (i + 1)) :=
    glueCut_start
  rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at e
  unfold TwoEndedCut.X0
  rw [e]; simp only [scale4Midpoint, hx1]; ring

theorem IsShield.mid_k_col (h : IsShield S P i j k) :
    2 * (pathPos P k 0 + pathPos P (k + 1) 0) = 4 * pathPos P k 0 + 2 ∨
      2 * (pathPos P k 0 + pathPos P (k + 1) 0) = 4 * pathPos P k 0 - 2 := by
  have hk := h.lt_len
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  rcases adjacent_coords (pathPos_adjacent P hk) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    omega

/-- A point on a tile column that is not a point of `E[P_{i+1..k}]` is off the cut `c`: the
other cut points lie on bond `i`, bond `k` or the two tails, all off the tile columns. -/
theorem IsShield.offCut_column (h : IsShield S P i j k) {x : Point} {c : ℤ}
    (hx : x.1 = 4 * c) (hcore : ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k → embPt P t ≠ x) :
    ¬h.cut.OnCut x := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hx1, -⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hkc := h.mid_k_col
  intro hon
  rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
  · change embPt P t = x at he
    by_cases ht1 : t < 4 * (i + 1)
    · exact h.embPt_i_col h1 ht1 c (by rw [he, hx])
    · by_cases ht2 : t ≤ 4 * k
      · exact hcore t (by omega) ht2 he
      · exact h.embPt_k_col (by omega) h2 c (by rw [he, hx])
  · rw [onOpenRay_vert_iff, positionPath_vertexAt P (by omega),
      positionPath_vertexAt P (by omega)] at hr
    have := hr.1
    simp only [scale4Midpoint] at this
    omega
  · rw [onOpenRay_vert_iff, positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
    have := hr.1
    simp only [scale4Midpoint] at this
    omega

/-- **Row 24 — Claim 3.7** (mrw. 982–988; G1.18 upward).  `L_{m₀}` lies in the workspace `C`;
every point of `L_{m₀}` other than `pos(P_{m₀})` is strictly right of `c`. -/
theorem IsShield.claim37 (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    domRay P m ⊆ h.workspace ∧
      ∀ x ∈ domRay P m, x ≠ scale4Position (pathPos P m) → h.cut.StrictRight x := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have h36 := (h.claim36 hm).1
  have offR : ∀ x ∈ domRay P m, x ≠ scale4Position (pathPos P m) → ¬h.cut.OnCut x := by
    intro x hx hne
    exact h.offCut_column hx.1
      (fun t h1 h2 he => hne (by rw [← he]; exact h36 t h1 h2 (by rw [he]; exact hx)))
  have right : ∀ x ∈ domRay P m, x ≠ scale4Position (pathPos P m) → h.cut.StrictRight x := by
    intro x hx hne
    have hy : x.2 < 4 * pathPos P m 1 := by
      rcases lt_or_eq_of_le hx.2 with hy | hy
      · exact hy
      · exact absurd (Prod.ext hx.1 hy) hne
    refine south_strictRight h.cut rfl rfl (by rw [h.cut_X0, hx.1]; have := hme.east; omega)
      (fun r => offR _ ⟨hx.1, by dsimp only; omega⟩ (fun e => by
        have := congrArg Prod.snd e; simp only [scale4Position] at this; omega))
  refine ⟨fun x hx => ?_, right⟩
  by_cases hne : x = scale4Position (pathPos P m)
  · left
    rw [hne, ← embPt_tile P (by omega)]
    exact glueCut_onCut_core (by omega) (by omega)
  · exact Or.inr (right x hx hne)

/-! ## Row 26: the cut `c^{m₀}` and the split of `C` -/

/-- The core of `c^{m₀}`: `E[P]` from `pos(P_{m₀})` to the midpoint of glue `k`. -/
def IsShield.domCore (h : IsShield S P i j k) (hm : IsDominant P i j k m) : MicroPath :=
  pathSlice (microWalk (positionPath P)) (4 * m) (4 * (k - m) + 2) (by
    rw [microWalk_length, positionPath_length]
    have := h.lt_len; have := hm.eligible.hi; omega)

theorem IsShield.domCore_len (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (h.domCore hm).len = 4 * (k - m) + 2 := pathSlice_len _ _ _ _

theorem IsShield.domCore_pt (h : IsShield S P i j k) (hm : IsDominant P i j k m) {t : ℕ}
    (ht : t ≤ 4 * (k - m) + 2) : (h.domCore hm).pt t = embPt P (4 * m + t) :=
  pathSlice_pt _ _ _ _ ht

/-- Start clearance of `c^{m₀}` (Claim 3.6 (1)): no core point lies on `L_{m₀}` below
`pos(P_{m₀})`. -/
theorem IsShield.domCore_start_clear (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    ∀ t ≤ (h.domCore hm).len, ((h.domCore hm).pt t).1 = ((h.domCore hm).pt 0).1 →
      AxisSign.negative.coefficient * (((h.domCore hm).pt t).2 - ((h.domCore hm).pt 0).2) ≤ 0 := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  intro t ht hcol
  rw [h.domCore_len] at ht
  rw [h.domCore_pt hm ht, h.domCore_pt hm (Nat.zero_le _), add_zero,
    embPt_tile P (by omega)] at hcol ⊢
  show -1 * _ ≤ 0
  simp only [scale4Position] at hcol ⊢
  by_cases h4 : 4 * m + t ≤ 4 * k
  · by_contra hlt
    have := (h.claim36 hm).1 (4 * m + t) (by omega) h4 ⟨hcol, by omega⟩
    have := congrArg Prod.snd this
    simp only [scale4Position] at this
    omega
  · exact absurd hcol (h.embPt_k_col (by omega) (by omega) _)

/-- End clearance of `c^{m₀}`: the north visibility of glue `k`. -/
theorem IsShield.domCore_end_clear (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    ∀ t ≤ (h.domCore hm).len, ((h.domCore hm).pt t).1 = ((h.domCore hm).pt (h.domCore hm).len).1 →
      AxisSign.positive.coefficient *
        (((h.domCore hm).pt t).2 - ((h.domCore hm).pt (h.domCore hm).len).2) ≤ 0 := by
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  have hlen : 2 ≤ (positionPath P).vertices.length := by rw [positionPath_length]; omega
  refine e3_clearance (h.domCore hm) .positive h.vis_k.lattice _ ?_ ?_
  · rw [h.domCore_len, h.domCore_pt hm le_rfl, show 4 * m + (4 * (k - m) + 2) = 4 * k + 2 by omega]
    exact microWalk_mid _ (by rw [positionPath_length]; exact hk)
  · intro t ht
    rw [h.domCore_len] at ht
    rw [h.domCore_pt hm ht]
    exact microWalk_hits _ hlen (by rw [positionPath_length]; omega)

/-- **Row 26 — the cut `c^{m₀}`** (mrw. 1041–1048):
`c^{m₀} = concat(L_{m₀}^←, E[P_{m₀..k}], [pos(P_k), l^k(0)], l^k)`, the south tail `L_{m₀}`,
the core `E[P]` from `pos(P_{m₀})` to the midpoint of glue `k`, the north tail `l^k`.  The
start clearance is Claim 3.6 (1), the end clearance the north visibility of glue `k`. -/
def IsShield.dominantCut (h : IsShield S P i j k) (hm : IsDominant P i j k m) : TwoEndedCut where
  core := h.domCore hm
  d0 := .negative
  d1 := .positive
  start_clear := h.domCore_start_clear hm
  end_clear := h.domCore_end_clear hm
  nondegenerate := fun _ => by decide

/-- **Row 26 — `C⁺`** (mrw. 1049–1050): the part of `C` in the closed right shore of
`c^{m₀}`. -/
def IsShield.cPlus (h : IsShield S P i j k) (hm : IsDominant P i j k m) : Set Point :=
  h.workspace ∩ {p | (h.dominantCut hm).ClosedRight p}

/-- **Row 26 — `C⁻`** (mrw. 1050): `C⁻ = (C \ C⁺) ∪ L_{m₀}`. -/
def IsShield.cMinus (h : IsShield S P i j k) (hm : IsDominant P i j k m) : Set Point :=
  (h.workspace \ h.cPlus hm) ∪ domRay P m

theorem IsShield.dominantCut_X0 (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    (h.dominantCut hm).X0 = 4 * pathPos P m 0 := by
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  show ((h.domCore hm).pt 0).1 = _
  rw [h.domCore_pt hm (Nat.zero_le _), add_zero, embPt_tile P (by omega)]
  rfl

/-- Cut points of `c^{m₀}`. -/
theorem IsShield.dominantCut_onCut (h : IsShield S P i j k) (hm : IsDominant P i j k m)
    {p : Point} (hp : (h.dominantCut hm).OnCut p) :
    (∃ t ≤ 4 * (k - m) + 2, embPt P (4 * m + t) = p) ∨
      (p.1 = 4 * pathPos P m 0 ∧ p.2 < 4 * pathPos P m 1) ∨
      OnOpenRay (scale4Midpoint (pathPos P k) (pathPos P (k + 1))) north p := by
  have hk := h.lt_len
  have hhi := hm.eligible.hi
  rcases ((h.dominantCut hm).onCut_iff p).mp hp with ⟨t, ht, rfl⟩ | h0 | h1
  · left
    have ht' : t ≤ 4 * (k - m) + 2 := by
      have := h.domCore_len hm; unfold TwoEndedCut.m at ht; simp only [dominantCut] at ht; omega
    exact ⟨t, ht', (h.domCore_pt hm ht').symm⟩
  · right; left
    have := onRay0_onOpenRay _ h0
    rw [onOpenRay_vert_iff] at this
    have e : (h.dominantCut hm).core.pt 0 = scale4Position (pathPos P m) := by
      show (h.domCore hm).pt 0 = _
      rw [h.domCore_pt hm (Nat.zero_le _), add_zero, embPt_tile P (by omega)]
    rw [e] at this
    obtain ⟨h1, h2⟩ := this
    have hc : AxisSign.negative.coefficient = -1 := rfl
    simp only [dominantCut, hc, scale4Position] at h2
    exact ⟨h1, by omega⟩
  · right; right
    have := onRay1_onOpenRay _ h1
    have e : (h.dominantCut hm).core.pt (h.dominantCut hm).m =
        scale4Midpoint (pathPos P k) (pathPos P (k + 1)) := by
      show (h.domCore hm).pt (h.domCore hm).len = _
      rw [h.domCore_len, h.domCore_pt hm le_rfl,
        show 4 * m + (4 * (k - m) + 2) = 4 * k + 2 by omega, embPt_bond P hk (by norm_num),
        segPt_two]
    rw [e] at this
    exact this

/-- **Row 26 — the split of `C`** (mrw. 1049–1053, SL2(c)).  `C⁻ ∪ C⁺ = C`,
`C⁻ ∩ C⁺ = L_{m₀}`, and the tiles `P_{m₀..k}` lie in `C⁺`. -/
theorem IsShield.split (h : IsShield S P i j k) (hm : IsDominant P i j k m) :
    h.cMinus hm ∪ h.cPlus hm = h.workspace ∧ h.cMinus hm ∩ h.cPlus hm = domRay P m ∧
      ∀ a, m ≤ a → a ≤ k → scale4Position (pathPos P a) ∈ h.cPlus hm := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have h37 := (h.claim37 hm).1
  have rayOn : ∀ x ∈ domRay P m, (h.dominantCut hm).OnCut x := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨-((4 * pathPos P m 1 - x.2).toNat : ℤ), ?_⟩
    rw [TwoEndedCut.cutPt_ray0']
    have e : (h.dominantCut hm).core.pt 0 = scale4Position (pathPos P m) := by
      show (h.domCore hm).pt 0 = _
      rw [h.domCore_pt hm (Nat.zero_le _), add_zero, embPt_tile P (by omega)]
    unfold TwoEndedCut.X0 TwoEndedCut.y0
    rw [e]
    have hc : (h.dominantCut hm).d0.coefficient = -1 := rfl
    rw [hc]
    refine Prod.ext (by rw [hx1]; rfl) ?_
    simp only [scale4Position]
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have rayPlus : domRay P m ⊆ h.cPlus hm := fun x hx => ⟨h37 hx, Or.inl (rayOn x hx)⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ((⟨hw, -⟩ | hr) | ⟨hw, -⟩)
      · exact hw
      · exact h37 hr
      · exact hw
    · intro hw
      by_cases hp : x ∈ h.cPlus hm
      · exact Or.inr hp
      · exact Or.inl (Or.inl ⟨hw, hp⟩)
  · ext x
    constructor
    · rintro ⟨(⟨-, hn⟩ | hr), hp⟩
      · exact absurd hp hn
      · exact hr
    · intro hr
      exact ⟨Or.inr hr, rayPlus hr⟩
  · intro a ha1 ha2
    rw [← embPt_tile P (by omega)]
    refine ⟨Or.inl (glueCut_onCut_core (by omega) (by omega)), Or.inl ?_⟩
    refine ⟨((4 * a - 4 * m : ℕ) : ℤ), ?_⟩
    rw [TwoEndedCut.cutPt_nat (by show _ ≤ (h.domCore hm).len; rw [h.domCore_len]; omega)]
    show (h.domCore hm).pt _ = _
    rw [h.domCore_pt hm (by omega)]
    congr 1
    omega

/-! ## Row 27: Claim 3.9 -/

/-- **Row 27 — Claim 3.9** (mrw. 1082–1095; G1.18).  For every integer `n > 0`,
`L_{m₀} + n·P_iP_j` lies in `C⁺`; in fact it is strictly right of both `c` and `c^{m₀}`. -/
theorem IsShield.claim39 (h : IsShield S P i j k) (hm : IsDominant P i j k m) (n : ℕ)
    (hn : 0 < n) : domRayShift P i j m n ⊆ h.cPlus hm := by
  have hk := h.lt_len
  have hv := h.vector_east
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have hmx := hme.east
  have hkc := h.mid_k_col
  have h36 := (h.claim36 hm).2 n hn
  have hnv : 0 < (n : ℤ) * (pathPos P j 0 - pathPos P i 0) := mul_pos (by omega) (by omega)
  have shift : ∀ x ∈ domRayShift P i j m n, ∀ r : ℕ, ((x.1, x.2 - r) : Point) ∈
      domRayShift P i j m n := fun x hx r => ⟨hx.1, by dsimp only; have := hx.2; omega⟩
  have offc : ∀ x ∈ domRayShift P i j m n, ¬h.cut.OnCut x := fun x hx =>
    h.offCut_column hx.1 (fun t h1 h2 he => h36 t h1 h2 (by rw [he]; exact hx))
  have offd : ∀ x ∈ domRayShift P i j m n, ¬(h.dominantCut hm).OnCut x := by
    intro x hx hon
    rcases h.dominantCut_onCut hm hon with ⟨t, ht, he⟩ | ⟨h1, -⟩ | h1
    · by_cases h4 : 4 * m + t ≤ 4 * k
      · exact h36 (4 * m + t) (by omega) h4 (by rw [he]; exact hx)
      · exact h.embPt_k_col (t := 4 * m + t) (by omega) (by omega) _ (by rw [he]; exact hx.1)
    · have := hx.1; rw [h1] at this; linarith
    · have := hx.1
      rw [onOpenRay_north_iff] at h1
      rw [h1.1] at this; simp only [scale4Midpoint] at this; omega
  intro x hx
  refine ⟨Or.inr (south_strictRight h.cut rfl rfl
      (by rw [h.cut_X0, hx.1]; linarith) (fun r => offc _ (shift x hx r))),
    Or.inr (south_strictRight (h.dominantCut hm) rfl rfl
      (by rw [h.dominantCut_X0, hx.1]; linarith) (fun r => offd _ (shift x hx r)))⟩

/-! ## Row 25: the visibility lift and Claim 3.8 -/

theorem not_strictLeft_strictRight (κ : TwoEndedCut) {p : Point} (h1 : κ.StrictLeft p)
    (h2 : κ.StrictRight p) : False := by
  have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  exact hz _ (h1.2.symm.trans h2.2)

/-- A unit segment meeting a glue column `4c + 2` is horizontal, with endpoints in the tile
columns `c` and `c + 1`, and the contact is its midpoint row. -/
theorem hits_glueColumn {A B : Position 2} (hAB : Adjacent A B) {x : Point}
    (hx : SegmentHits (A, B) x) {c : ℤ} (hc : x.1 = 4 * c + 2) :
    B 1 = A 1 ∧ x.2 = 4 * A 1 ∧ ((A 0 = c ∧ B 0 = c + 1) ∨ (A 0 = c + 1 ∧ B 0 = c)) := by
  obtain ⟨l, hl, rfl⟩ := (segmentHits_iff hAB x).mp hx
  rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
    rw [ea] at hc ⊢ <;> dsimp only at hc ⊢ <;> omega

/-- **Row 25 (NEW-21, S19/X11): the visibility lift.**  In the prefix normal form
`|P| = k + 2` (mrw. 750–751), a horizontal glue with an end at `pos(P_{m₀})` is visible from the
south against `O(P,σ)`.  A blocking segment would have an end `Z` on `L_{m₀}` below `P_{m₀}`;
`Z` is strictly right of `c` (Claim 3.7), so it is neither a seed tile nor a tile of `P_{0..i}`
(Claim 3.3), not a tile of `P_{i+1..k}` (Claim 3.6), and if `Z = P_{k+1}` the blocking segment
is glue `k`, whose north ray would then meet the lifted glue (the exceptional final bond). -/
theorem IsShield.dominant_lift (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) {n : ℕ}
    (hn : n + 1 < P.nodes.length)
    (hend : pathPos P n = pathPos P m ∨ pathPos P (n + 1) = pathPos P m)
    (hhor : pathPos P (n + 1) 1 = pathPos P n 1) : GlueVisible S P n south := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have h33 := h.claim33 hP
  have h37 := (h.claim37 hm).2
  have h36 := (h.claim36 hm).1
  have right : ∀ Z : Position 2, Z 0 = pathPos P m 0 → Z 1 < pathPos P m 1 →
      h.cut.StrictRight (scale4Position Z) := by
    intro Z h0 h1
    refine h37 _ ⟨by simp only [scale4Position]; rw [h0], by simp only [scale4Position]; omega⟩ ?_
    intro e; have := congrArg Prod.snd e; simp only [scale4Position] at this; omega
  have notSeed : ∀ Z : Position 2, Z 0 = pathPos P m 0 → Z 1 < pathPos P m 1 →
      Z ∉ S.seed.support :=
    fun Z h0 h1 hZ => not_strictLeft_strictRight h.cut (h33.1 Z hZ) (right Z h0 h1)
  have notPath : ∀ t ≤ k, ∀ Z : Position 2, Z 0 = pathPos P m 0 → Z 1 < pathPos P m 1 →
      pathPos P t ≠ Z := by
    intro t ht Z h0 h1 e
    by_cases hti : t ≤ i
    · exact not_strictLeft_strictRight h.cut (h33.2 t hti) (by rw [e]; exact right Z h0 h1)
    · have hin : embPt P (4 * t) ∈ domRay P m := by
        rw [embPt_tile P (by omega), e]
        exact ⟨by simp only [scale4Position]; rw [h0], by simp only [scale4Position]; omega⟩
      have h2 := h36 (4 * t) (by omega) (by omega) hin
      rw [embPt_tile P (by omega), e] at h2
      have := congrArg Prod.snd h2; simp only [scale4Position] at this; omega
  have hymn : pathPos P n 1 = pathPos P m 1 := by
    rcases hend with e | e
    · rw [e]
    · rw [← hhor, e]
  have hxm : pathPos P n 0 = pathPos P m 0 ∨ pathPos P (n + 1) 0 = pathPos P m 0 := by
    rcases hend with e | e
    · left; rw [e]
    · right; rw [e]
  have hadjn := pathPos_adjacent P hn
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℤ, 2 * (pathPos P n 0 + pathPos P (n + 1) 0) = 4 * c + 2 ∧
      (c = pathPos P m 0 ∨ c + 1 = pathPos P m 0) := by
    rcases adjacent_coords hadjn with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨pathPos P n 0, by omega, by omega⟩
    · exact ⟨pathPos P (n + 1) 0, by omega, by omega⟩
    · omega
    · omega
  refine ⟨hn, ?_⟩
  intro s hs x hray hhit
  rw [onOpenRay_south_iff] at hray
  simp only [scale4Midpoint] at hray
  obtain ⟨hx1, hx2⟩ := hray
  have hadj := obstacles_adjacent S P s hs
  obtain ⟨hAB1, hxy, hAB⟩ := hits_glueColumn hadj hhit (c := c) (by rw [hx1]; exact hc1)
  have hy' : s.1 1 < pathPos P m 1 := by omega
  have hy'' : s.2 1 < pathPos P m 1 := by omega
  have hZ : s.1 0 = pathPos P m 0 ∨ s.2 0 = pathPos P m 0 := by omega
  rcases hs with (hs | hs) | hs
  · obtain ⟨c', hc', hseq⟩ := (positionPath P).mem_bonds_iff.mp hs
    rw [positionPath_length] at hc'
    have e1 : (positionPath P).vertices[c'] = pathPos P c' := by
      rw [← LatticePath.vertexAt_eq _ (by rw [positionPath_length]; omega),
        positionPath_vertexAt P (by omega)]
    have e2 : (positionPath P).vertices[c' + 1] = pathPos P (c' + 1) := by
      rw [← LatticePath.vertexAt_eq _ (by rw [positionPath_length]; omega),
        positionPath_vertexAt P (by omega)]
    rw [e1, e2] at hseq
    subst hseq
    dsimp only at hZ hy' hy'' hAB hAB1 hxy hhit
    rcases hZ with hZ | hZ
    · exact notPath c' (by omega) _ hZ hy' rfl
    · by_cases hck : c' + 1 ≤ k
      · exact notPath (c' + 1) hck _ hZ hy'' rfl
      · have hck' : c' = k := by omega
        subst hck'
        apply h.vis_k.2 _ (pathObstacles_subset S P (bond_mem P hn)) _ _ (hits_mid hadjn)
        rw [onOpenRay_north_iff]
        simp only [scale4Midpoint]
        constructor <;> omega
  · obtain ⟨-, hs1, hs2⟩ := hs
    rcases hZ with hZ | hZ
    · exact notSeed _ hZ hy' hs1
    · exact notSeed _ hZ hy'' hs2
  · obtain ⟨hs0, -, hs2⟩ := hs
    rcases hZ with hZ | hZ
    · exact notPath 0 (Nat.zero_le _) _ hZ hy' (by rw [pathPos_zero, hs0])
    · exact notSeed _ hZ hy'' hs2

theorem IsShield.hlast (h : IsShield S P i j k) (hlen : P.nodes.length = k + 2) :
    GlueVisible S P (P.nodes.length - 2) north := by
  rw [hlen, show k + 2 - 2 = k by omega]; exact h.vis_k

/-- **Row 25, outgoing glue** (Claim 3.8 cases 1, 2): `glue(P_{m₀} P_{m₀+1})` points east or
north. -/
theorem IsShield.dominant_out (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) :
    (pathPos P (m + 1) 0 = pathPos P m 0 + 1 ∧ pathPos P (m + 1) 1 = pathPos P m 1) ∨
      (pathPos P (m + 1) 0 = pathPos P m 0 ∧ pathPos P (m + 1) 1 = pathPos P m 1 + 1) := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have hkh : pathPos P (k + 1) 1 = pathPos P k 1 :=
    horizontal_of_visible (pathPos_adjacent P hk) (bond_mem P hk) h.vis_k.path
  rcases adjacent_coords (pathPos_adjacent P (a := m) (by omega)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ |
      ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, h1⟩
  · exfalso
    have hv := h.dominant_lift hP hlen hm (n := m) (by omega) (Or.inl rfl) h1
    have := (lemma23_east S P (h.hlast hlen) h.vis_i hv h.east_i hme.east).2
    rw [gluePoints_east_iff] at this
    omega
  · exact Or.inr ⟨h0, h1⟩
  · exfalso
    by_cases hmk : m = k
    · subst hmk; omega
    · have hin : embPt P (4 * (m + 1)) ∈ domRay P m := by
        rw [embPt_tile P (by omega)]
        exact ⟨by simp only [scale4Position]; rw [h0], by simp only [scale4Position]; omega⟩
      have h2 := (h.claim36 hm).1 (4 * (m + 1)) (by omega) (by omega) hin
      rw [embPt_tile P (by omega)] at h2
      have := congrArg Prod.snd h2; simp only [scale4Position] at this; omega

/-- **Row 25, incoming glue** (Claim 3.8 case 4): `P_{m₀−1}` is west of `P_{m₀}` (glue
`m₀ − 1` points east) or north of it. -/
theorem IsShield.dominant_in (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) :
    (pathPos P (m - 1) 0 = pathPos P m 0 - 1 ∧ pathPos P (m - 1) 1 = pathPos P m 1) ∨
      (pathPos P (m - 1) 0 = pathPos P m 0 ∧ pathPos P (m - 1) 1 = pathPos P m 1 + 1) := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  by_cases hmi : m = i + 1
  · subst hmi
    left
    simp only [Nat.add_sub_cancel]
    omega
  · have e : m - 1 + 1 = m := by omega
    have hadj := pathPos_adjacent P (a := m - 1) (by omega)
    rw [e] at hadj
    rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exfalso
      have hv := h.dominant_lift hP hlen hm (n := m - 1) (by omega) (Or.inr (by rw [e]))
        (by rw [e]; exact h1)
      have := (lemma23_east S P (h.hlast hlen) h.vis_i hv h.east_i
        (by have := hme.east; omega)).2
      rw [gluePoints_east_iff, e] at this
      omega
    · exfalso
      have hin : embPt P (4 * (m - 1)) ∈ domRay P m := by
        rw [embPt_tile P (by omega)]
        exact ⟨by simp only [scale4Position]; omega, by simp only [scale4Position]; omega⟩
      have h2 := (h.claim36 hm).1 (4 * (m - 1)) (by omega) (by omega) hin
      rw [embPt_tile P (by omega)] at h2
      have := congrArg Prod.snd h2; simp only [scale4Position] at this; omega
    · exact Or.inr ⟨by omega, by omega⟩

/-- **Row 25 — Claim 3.8** (mrw. 990–1037, S19/X11), in the prefix normal form
`|P| = k + 2`.  If `m₀ > j`, then `L_{m₀}` is strictly east of `l^j` (`x_j < x_{m₀}`, i.e.
`4x_j + 2 < 4x_{m₀}`), and `(L_{m₀} + P_jP_i) ∩ E[P_{i+1..k}] ⊆ {L_{m₀}(0) + P_jP_i}`. -/
theorem IsShield.claim38 (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) (hmj : j < m) :
    pathPos P j 0 < pathPos P m 0 ∧
      ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k → embPt P t ∈ domRayShift P i j m (-1) →
        embPt P t = (4 * (pathPos P m 0 - (pathPos P j 0 - pathPos P i 0)),
          4 * (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1))) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hv := h.vector_east
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have hlast := h.hlast hlen
  have east : pathPos P j 0 < pathPos P m 0 := by
    by_contra hle
    rcases h.dominant_out hP hlen hm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hvm := h.dominant_lift hP hlen hm (n := m) (by omega) (Or.inl rfl) h1
      have hem : GluePoints P m east := (gluePoints_east_iff P m).mpr ⟨by omega, h0, h1⟩
      rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
      · have := (lemma23_east S P hlast hvm h.vis_j hem hlt).1
        omega
      · have col := south_visible_column_ne (positionPath P) (a := m) (b := j)
          (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega)
          hvm.lattice h.vis_j.lattice
        rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega),
          positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at col
        obtain ⟨-, hj0, -⟩ := (gluePoints_east_iff P j).mp h.east_j
        have := col (by simp only [scale4Midpoint]; omega)
        omega
    · rcases h.dominant_in hP hlen hm with ⟨g0, g1⟩ | ⟨g0, g1⟩
      · have e : m - 1 + 1 = m := by omega
        have hvm := h.dominant_lift hP hlen hm (n := m - 1) (by omega) (Or.inr (by rw [e]))
          (by rw [e]; exact g1.symm)
        have hem : GluePoints P (m - 1) east :=
          (gluePoints_east_iff P (m - 1)).mpr ⟨by omega, by rw [e]; omega, by rw [e]; omega⟩
        have := (lemma23_east S P hlast hvm h.vis_j hem (by omega)).1
        omega
      · have := pathPos_inj P (a := m - 1) (b := m + 1) (by omega) (by omega)
          (position2_ext (by omega) (by omega))
        omega
  refine ⟨east, ?_⟩
  rintro t h1 h2 ⟨hx, hy⟩
  obtain ⟨T, hT1, hT2, hxT, hyT1, hyT2⟩ := embPt_column P (a := i + 1) hk h1 h2
    (c := pathPos P m 0 - (pathPos P j 0 - pathPos P i 0)) (by rw [hx]; ring)
  have hD : 0 ≤ (pathPos P j 0 - pathPos P i 0) *
      (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1) - pathPos P T 1) :=
    mul_nonneg (by omega) (by linarith)
  have e : H4 P i j (pathPos P T) = H4 P i j (pathPos P m) -
      4 * ((pathPos P j 0 - pathPos P i 0) *
        (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1) - pathPos P T 1)) := by
    unfold H4; rw [hxT]; ring
  have hel : Eligible P i j k T :=
    ⟨hT1, hT2, by rw [hxT]; omega, by have := hme.below; linarith⟩
  have hlow := hm.lowest T hel
  have hz : (pathPos P j 0 - pathPos P i 0) *
      (pathPos P m 1 - (pathPos P j 1 - pathPos P i 1) - pathPos P T 1) = 0 := by linarith
  rcases mul_eq_zero.mp hz with hz | hz
  · omega
  · refine Prod.ext (by rw [hx]; ring) ?_
    simp only at hy ⊢
    linarith

/-! ## Row 26 (rest): `P_{i+1..m₀} ⊆ C⁻` -/

/-- **Row 26, the `C⁻` part** (mrw. 1052–1053), in the prefix normal form `|P| = k + 2`.
Every tile of `P_{i+1..m₀}` lies in `C⁻`; the tiles before `P_{m₀}` are strictly left of
`c^{m₀}`.  The micro point of `E[P]` just before `pos(P_{m₀})` is strictly left of `c^{m₀}`
by the local shape at `P_{m₀}` (incoming from the west or the north, outgoing east or north,
`dominant_in`/`dominant_out`), and the micro walk back to `P_a` avoids `c^{m₀}`. -/
theorem IsShield.split_minus (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hm : IsDominant P i j k m) :
    ∀ a, i + 1 ≤ a → a ≤ m → scale4Position (pathPos P a) ∈ h.cMinus hm ∧
      (a < m → (h.dominantCut hm).StrictLeft (scale4Position (pathPos P a))) := by
  have hk := h.lt_len
  have hme := hm.eligible
  have hlo := hme.lo
  have hhi := hme.hi
  have h36 := (h.claim36 hm).1
  have hWlen : MicroPath.len (microWalk (positionPath P)) = 4 * (k + 1) := by
    unfold MicroPath.len; rw [microWalk_length, positionPath_length]; omega
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) → embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega) e
  have hm4 : embPt P (4 * m) = scale4Position (pathPos P m) := embPt_tile P (by omega)
  have offW : ∀ t, 4 * (i + 1) ≤ t → t < 4 * m → ¬(h.dominantCut hm).OnCut (embPt P t) := by
    intro t h1 h2 hon
    rcases h.dominantCut_onCut hm hon with ⟨t', ht', he⟩ | ⟨hx1, hx2⟩ | hr
    · have := Winj _ _ (by omega) (by omega) he; omega
    · have h3 := h36 t h1 (by omega) ⟨hx1, hx2.le⟩
      rw [← hm4] at h3
      have := Winj _ _ (by omega) (by omega) h3; omega
    · obtain ⟨s, hs, hhit⟩ := microWalk_hits (positionPath P)
        (by rw [positionPath_length]; omega) (t := t) (by rw [positionPath_length]; omega)
      exact h.vis_k.2 s (pathObstacles_subset S P hs) _ hr hhit
  intro a ha1 ha2
  by_cases ham : a = m
  · subst ham
    exact ⟨Or.inr ⟨rfl, le_rfl⟩, fun h => absurd h (lt_irrefl _)⟩
  have ham' : a < m := lt_of_le_of_ne ha2 ham
  -- the germ at `4m − 1`
  have hcore0 : (h.dominantCut hm).core.pt 0 = scale4Position (pathPos P m) := by
    show (h.domCore hm).pt 0 = _
    rw [h.domCore_pt hm (Nat.zero_le _), add_zero, hm4]
  have hc0 : (h.dominantCut hm).cutPt 0 = scale4Position (pathPos P m) := by
    have e2 := (h.dominantCut hm).cutPt_nat (x := 0) (by omega)
    simp only [Nat.cast_zero] at e2
    rw [e2, hcore0]
  have hoff := offW (4 * m - 1) (by omega) (by omega)
  have hin := h.dominant_in hP hlen hm
  have hgerm : (h.dominantCut hm).StrictLeft (embPt P (4 * m - 1)) := by
    refine ⟨hoff, ?_⟩
    have epre : embPt P (4 * m - 1) = segPt (pathPos P (m - 1)) (pathPos P m) 3 := by
      have := embPt_bond P (c := m - 1) (by omega) (l := 3) (by norm_num)
      rw [show 4 * (m - 1) + 3 = 4 * m - 1 by omega, show m - 1 + 1 = m by omega] at this
      exact this
    rcases hin with ⟨g0, g1⟩ | ⟨g0, g1⟩
    · -- from the west: the left cell of the incoming tail step
      have hcm1 : (h.dominantCut hm).cutPt (-1) =
          (4 * pathPos P m 0, 4 * pathPos P m 1 - 1) := by
        have e1 := (h.dominantCut hm).cutPt_ray0' 1
        have hd : (h.dominantCut hm).d0.coefficient = -1 := rfl
        rw [hd] at e1
        simp only [Nat.cast_one, mul_one] at e1
        rw [e1]
        have hy0 : (h.dominantCut hm).y0 = 4 * pathPos P m 1 := by
          unfold TwoEndedCut.y0; rw [hcore0]; rfl
        refine Prod.ext (h.dominantCut_X0 hm) ?_
        show (h.dominantCut hm).y0 + -1 = _
        rw [hy0]; ring
      have hcell : leftCell ((h.dominantCut hm).cutPt (-1)) ((h.dominantCut hm).cutPt 0) =
          (4 * pathPos P m 0 - 1, 4 * pathPos P m 1 - 1) := by
        have hc0' : (h.dominantCut hm).cutPt 0 = (4 * pathPos P m 0, 4 * pathPos P m 1) := hc0
        rw [hcm1, hc0']
        unfold leftCell
        rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
          if_pos (by dsimp only; constructor <;> omega)]
      have hinc : CellIncident (embPt P (4 * m - 1))
          (4 * pathPos P m 0 - 1, 4 * pathPos P m 1 - 1) := by
        rw [epre]
        rcases segPt_cases (pathPos_adjacent P (a := m - 1) (by omega)) with
          ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
          rw [show m - 1 + 1 = m by omega] at a0 a1 ea <;>
          rw [ea] <;> unfold CellIncident <;> dsimp only <;> omega
      rw [(h.dominantCut hm).leftValue_eq, hcell, (h.dominantCut hm).g1_5.2.1 _ hoff _ hinc]
    · -- from the north: the outgoing glue points east, left cell of the first core step
      have hout : pathPos P (m + 1) 0 = pathPos P m 0 + 1 ∧
          pathPos P (m + 1) 1 = pathPos P m 1 := by
        rcases h.dominant_out hP hlen hm with ho | ⟨o0, o1⟩
        · exact ho
        · exfalso
          have := pathPos_inj P (a := m - 1) (b := m + 1) (by omega) (by omega)
            (position2_ext (by omega) (by omega))
          omega
      have hc1 : (h.dominantCut hm).cutPt 1 = (4 * pathPos P m 0 + 1, 4 * pathPos P m 1) := by
        have e2 := (h.dominantCut hm).cutPt_nat (x := 1)
          (by show 1 ≤ (h.domCore hm).len; rw [h.domCore_len]; omega)
        simp only [Nat.cast_one] at e2
        rw [e2]
        show (h.domCore hm).pt 1 = _
        rw [h.domCore_pt hm (by omega), embPt_bond P (c := m) (by omega) (by norm_num)]
        simp only [segPt, hout.1, hout.2, Nat.cast_one, one_mul, Prod.mk.injEq]
        constructor <;> ring
      have hstep := (h.dominantCut hm).g1_8.1 ((h.dominantCut hm).cutPt 0)
        ((h.dominantCut hm).cutPt 1) ⟨0, rfl, by norm_num⟩
      have hcell : leftCell ((h.dominantCut hm).cutPt 0) ((h.dominantCut hm).cutPt 1) =
          (4 * pathPos P m 0, 4 * pathPos P m 1) := by
        have hc0' : (h.dominantCut hm).cutPt 0 = (4 * pathPos P m 0, 4 * pathPos P m 1) := hc0
        rw [hc1, hc0']
        unfold leftCell
        rw [if_pos (by dsimp only; constructor <;> omega)]
      have hinc : CellIncident (embPt P (4 * m - 1)) (4 * pathPos P m 0, 4 * pathPos P m 1) := by
        rw [epre]
        rcases segPt_cases (pathPos_adjacent P (a := m - 1) (by omega)) with
          ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
          rw [show m - 1 + 1 = m by omega] at a0 a1 ea <;>
          rw [ea] <;> unfold CellIncident <;> dsimp only <;> omega
      rw [← hstep.1, hcell, (h.dominantCut hm).g1_5.2.1 _ hoff _ hinc]
  -- walk back to `P_a`
  have hw := (h.dominantCut hm).pointParity_walk (fun r => embPt P (4 * a + r))
    (4 * m - 1 - 4 * a)
    (fun r hr => (microWalk (positionPath P)).pt_unitStep (n := 4 * a + r) (by rw [hWlen]; omega))
    (fun r hr => offW _ (by omega) (by omega)) _ le_rfl
  simp only [add_zero] at hw
  rw [show 4 * a + (4 * m - 1 - 4 * a) = 4 * m - 1 by omega] at hw
  have hleft : (h.dominantCut hm).StrictLeft (scale4Position (pathPos P a)) := by
    rw [← embPt_tile P (by omega)]
    exact ⟨offW _ (by omega) (by omega), by rw [← hw]; exact hgerm.2⟩
  refine ⟨Or.inl ⟨?_, fun hp => not_closedRight_of_strictLeft _ hleft hp.2⟩, fun _ => hleft⟩
  rw [← embPt_tile P (by omega)]
  exact Or.inl (glueCut_onCut_core (by omega) (by omega))

end Rows

end MRW20
end Tile
