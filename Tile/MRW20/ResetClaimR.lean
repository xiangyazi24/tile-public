/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ResetInit

/-!
# MRW20 Lemma 3.1, row 36j: Claim R continued (`ClaimRContinue`)

MRW20 PLAN v10 §2 row **36j** (the source analysis §1.6; the source analysis §3.3–3.6).  At a `t =
1` Case-B step with extremal contact `(u, 1, v)`, `m < v`, condition L and `¬Ẽ1`, choose the
lexicographically largest contact `(a₂, t₂, b₂)` over the sources `[u, v]`.  Then `m < a₂ < v`, `t₂
≥ 2`, and every source after `a₂` up to `v` has no contact at all (`BlockNoContact`).

All the geometry is done in the region `H_n` of the **original** ordinary state (its side cut
`h_n`), as in Claim R's branch R3 (`IsShield.claimR_confined`); no transient H4 is used
(the source analysis §3.2 shows the transient tuple is not ordinary):

* `IsShield.claimR2_confined`: `E[P_{a₂..v}] + q·w ⊆ H_n` for all `q ≥ 1` (strong induction; the
  exit geometry is excluded by L for `q = 1` and by the no-exit argument of row 36f for `q ≥ 2`).
* `IsShield.claimR2_data`: `m < a₂ < v`, `t₂ ≥ 2`, `BlockNoContact`, `v < b₂`.
* `IsShield.claimR2_partialState`: `f₂ = caseBCurve P i j a₂ v t₂ f₁`, `f₁ = caseBCurve P i j u m 1
  f`, satisfies H1–H3 at `b₂` (`PartialState.caseB_shape'` for H1).
* `IsShield.reset_of_curve`: the direct branch of Lemma A for any partial state whose curve meets
  every translated run only at its start; `IsShield.claimR2_curve_trans` supplies that for `f₂`.
* `IsShield.claimRContinue_of_route`, `resetPartsFullStatement` (no `¬FragilePath` premise),
  `resetPartsStatement_of_rows`.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

/-- No source `P_b`, `c < b ≤ v`, has a contact `P_b + q·P_iP_j ∈ P_{i+1..k}` with `q ≥ 1`. -/
def BlockNoContact (P : TypedPath 2 law) (i j k c v : ℕ) : Prop :=
  ∀ b q d : ℕ, c < b → b ≤ v → 1 ≤ q → i + 1 ≤ d → d ≤ k →
    pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) ≠ pathPos P d

end Defs

section Extremal2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36e from one candidate** (the bounded-exponent argument of
`IsShield.exists_extremal_contact`, which needs only one `ContactCandidate`). -/
theorem IsShield.exists_extremal_of_candidate (h : IsShield S P i j k) {u m a₀ t₀ d₀ : ℕ}
    (hmk : m ≤ k) (hc : ContactCandidate P i j k u m a₀ t₀ d₀) :
    ∃ a t m', ExtremalContact P i j k u m a t m' := by
  classical
  have hv := h.vector_east
  set B : ℕ := 2 * ∑ n ∈ Finset.range (k + 1), (pathPos P n 0).natAbs with hB
  have habs : ∀ n ≤ k, ((pathPos P n 0).natAbs : ℤ) ≤ ∑ n ∈ Finset.range (k + 1),
      ((pathPos P n 0).natAbs : ℤ) := fun n hn =>
    Finset.single_le_sum (f := fun n => ((pathPos P n 0).natAbs : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  have hbound : ∀ a t q, ContactCandidate P i j k u m a t q → t ≤ B := by
    rintro a t q ⟨-, ham, ht, -, hq, e⟩
    have e0 := congrFun e 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0
    have h1 : (t : ℤ) ≤ t * (pathPos P j 0 - pathPos P i 0) := by
      have : (1 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 := by omega
      nlinarith
    have ha := habs a (by omega)
    have hq' := habs q hq
    have hsum : (B : ℤ) = 2 * ∑ n ∈ Finset.range (k + 1), ((pathPos P n 0).natAbs : ℤ) := by
      rw [hB]; push_cast; rfl
    have hx1 : pathPos P q 0 ≤ ((pathPos P q 0).natAbs : ℤ) := Int.le_natAbs
    have hx2 : -pathPos P a 0 ≤ ((pathPos P a 0).natAbs : ℤ) := by
      rw [← Int.natAbs_neg]; exact Int.le_natAbs
    have : (t : ℤ) ≤ B := by linarith
    exact_mod_cast this
  let F : Finset (ℕ × ℕ) := ((Finset.range (m + 1)) ×ˢ (Finset.range (B + 1))).filter
    (fun p => ∃ q ∈ Finset.range (k + 1), ContactCandidate P i j k u m p.1 p.2 q)
  have hmemF : ∀ a t q, ContactCandidate P i j k u m a t q → (a, t) ∈ F := by
    intro a t q hcand
    have := hbound a t q hcand
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hcand.2.1; omega, by omega⟩, q, by have := hcand.2.2.2.2.1; omega, hcand⟩
  obtain ⟨⟨a, t⟩, hF, hmax⟩ := F.exists_max_image (fun p => p.1 * (B + 1) + p.2)
    ⟨_, hmemF _ _ _ hc⟩
  simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hF
  obtain ⟨⟨-, htB⟩, q, -, hq⟩ := hF
  refine ⟨a, t, q, hq, ?_⟩
  intro a' t' q' hcand
  have hle := hmax _ (hmemF _ _ _ hcand)
  have ht'B := hbound _ _ _ hcand
  dsimp only at hle
  rcases lt_trichotomy a' a with hlt | heq | hgt
  · exact Or.inl hlt
  · subst heq
    exact Or.inr ⟨rfl, by omega⟩
  · exfalso
    have : (a + 1) * (B + 1) ≤ a' * (B + 1) := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at this
    omega

end Extremal2

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The translate `E[P_{c..v}] + q·w` lies in `H_n`. -/
def ConfinedB (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) (c q : ℕ) : Prop :=
  ∀ τ, 4 * c ≤ τ → τ ≤ 4 * v → (h.sideCut hst).ClosedRight (embPt P τ + shiftPt P i j q)

/-- A point of `E[P_{c..v}] + q·w` after its start is not a point of `E[P_{v..k}]` or of the
exit half-edge, unless it is the exit geometry at `c`. -/
theorem IsShield.claimR2_noE (h : IsShield S P i j k) {c v : ℕ} (hic : i + 1 ≤ c) (hcv : c < v)
    (hvk : v ≤ k) (hJ : BlockNoContact P i j k c v) {q τ t' : ℕ} (hq : 1 ≤ q)
    (hX : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k →
      pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1) → False)
    (h1 : 4 * c < τ) (h2 : τ ≤ 4 * v) (h1' : 4 * v ≤ t') (h2' : t' ≤ 4 * k + 2)
    (e : embPt P τ + shiftPt P i j q = embPt P t') : False := by
  have hk := h.lt_len
  by_cases hτ : τ % 4 = 0
  · have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [eb] at e
    have ht' : t' % 4 = 0 := by
      refine embPt_tile_index P (by omega) ?_ e.symm
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at e
    exact hJ (τ / 4) q (t' / 4) (by omega) (by omega) hq (by omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ e)
  · by_cases ht' : t' % 4 = 0
    · have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
        rw [← embPt_tile P (by omega)]; congr 1; omega
      rw [ec] at e
      have e' : embPt P τ = scale4Position (pathPos P (t' / 4)) - shiftPt P i j q := by
        rw [← e]; simp
      refine hτ (embPt_tile_index P (by omega) ?_ e')
      simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
    · have eτ : τ = 4 * (τ / 4) + τ % 4 := (Nat.div_add_mod τ 4).symm
      have et : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ, et] at e
      rcases embPt_overlap P i j q (b := τ / 4) (c := t' / 4) (by omega) (by omega)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e with ⟨e1, e2, hl⟩ | ⟨e1, e2, hl⟩
      · by_cases hb : τ / 4 = c
        · by_cases hd : t' / 4 = k
          · rw [hb, hd] at e1 e2
            exact hX e1 e2
          · exact hJ (τ / 4 + 1) q (t' / 4 + 1) (by omega) (by omega) hq (by omega) (by omega) e2
        · exact hJ (τ / 4) q (t' / 4) (by omega) (by omega) hq (by omega) (by omega) e1
      · exact hJ (τ / 4 + 1) q (t' / 4) (by omega) (by omega) hq (by omega) (by omega) e2

/-- **No exit geometry at `c` for `q ≥ 2`** (row 36f case (e), `OrdinaryState.no_exit`, with
`BlockNoContact` in place of E1): the point `l^k(0) − w` of `E[P_{c..c+1}] + (q − 1)·w` is in
`H_n`, hence on `c[P_v, ∞)`, and `(c + 1, q − 1)` would be a contact. -/
theorem OrdinaryState.claimR2_noExit {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {c : ℕ} (hic : i + 1 ≤ c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 2 ≤ q) (hprev : ConfinedB h hst c (q - 1))
    (eA : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k)
    (eB : pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1)) :
    False := by
  have hk := h.lt_len
  have hvk := hst.contact.hi
  have hw := h.vector_east
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  obtain ⟨eA0, eA1⟩ := (transEq_iff P i j _ _ _).mp eA
  obtain ⟨eB0, eB1⟩ := (transEq_iff P i j _ _ _).mp eB
  have e : embPt P (4 * c + 2) + shiftPt P i j q = embPt P (4 * k + 2) := by
    rw [embPt_bond P (by omega) (by norm_num), embPt_bond P hk (by norm_num)]
    refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
    · rw [← eA0, ← eB0]; push_cast; ring
    · rw [← eA1, ← eB1]; push_cast; ring
  have hy : embPt P (4 * c + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k 0 := by
    have e2 : embPt P (4 * c + 2) + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
        glueMid P k - shiftPt P i j 1 := by
      rw [← embPt_glueMid P hk, ← e, hsplit, ← add_assoc, add_sub_cancel_right]
    rw [e2]
    refine Prod.ext ?_ ?_ <;>
      simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
        Prod.snd_add] <;> push_cast <;> ring
  have hR : (h.sideCut hst).ClosedRight (shieldRayPt P i j k 0) := by
    rw [← hy]
    exact hprev (4 * c + 2) (by omega) (by omega)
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
      have e' : embPt P (4 * c + 2) =
          scale4Position (pathPos P (t' / 4)) - shiftPt P i j ((q - 1 : ℕ) : ℤ) := by
        rw [← ec, ← et]; simp
      have := embPt_tile_index P (by omega) (by
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _,
          by rw [← mul_sub]; exact dvd_mul_right _ _⟩) e'
      omega
    · have eτ : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
      rw [eτ] at et
      rcases embPt_overlap P i j ((q - 1 : ℕ) : ℤ) (b := c) (c := t' / 4) (l := 2) (l' := t' % 4)
          (by omega) (by omega) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩ et with
        ⟨-, e2, hl⟩ | ⟨-, e2, hl⟩
      · exact hJ (c + 1) (q - 1) (t' / 4 + 1) (by omega) (by omega) (by omega) (by omega)
          (by omega) e2
      · exact hJ (c + 1) (q - 1) (t' / 4) (by omega) (by omega) (by omega) (by omega)
          (by omega) e2
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1] at hx
    simp only [shieldRayPt, shieldBase, Prod.fst_add] at hx
    omega

/-- **Points of `E[P_{c..v}] + q·w` after its start are off `h_n`** (`claimR_off` with the block
`[c, v]`, `m < c`, in place of `[m, v]` and Ẽ1). -/
theorem OrdinaryState.claimR2_off {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 1 ≤ q)
    (hprev : 2 ≤ q → ConfinedB h hst c (q - 1))
    (hX : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k →
      pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1) → False)
    {τ : ℕ} (h1 : 4 * c < τ) (h2 : τ ≤ 4 * v) :
    ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hside := h.side_facts hm hst
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub hq]; ring
  have hprevpt : (2 ≤ q → (h.sideCut hst).ClosedRight
      (embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ))) ∧
      (q = 1 → embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = embPt P τ) := by
    refine ⟨fun hq2 => hprev hq2 τ (by omega) h2, fun hq1 => ?_⟩
    rw [hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero]
  have hEc : h.cut.OnCut (embPt P τ) := h.onCut_embPt (by omega) (by omega)
  rcases h.sideCut_onCut hst hon with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
      ⟨r, hr, e⟩
  · rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have hz0 := (hst.inC z hz).2.mp (by rw [← e']; exact hEc)
      rw [hz0, hst.f0] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      obtain ⟨-, hvm⟩ := hst.f_closedRight hm hz hR
      omega
  · rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at e'
      have := embPt_inj P (by omega) (by omega) e'
      omega
    · have hR := hprevpt.1 hq2
      rw [e'] at hR
      have := (hside.2 t' (by omega) (by omega)).mp hR
      omega
  · exact h.claimR2_noE (by omega) hcv hvk hJ hq hX h1 h2 h1' h2' e
  · have hray : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k r := by
      have e2 : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
          h.cut.cutPt (h.cut.m + r) - shiftPt P i j 1 := by
        rw [← e, hsplit, ← add_assoc, add_sub_cancel_right]
      rw [e2, h.cut.cutPt_ray1' r]
      have hc : h.cut.d1.coefficient = 1 := rfl
      have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by rw [← h.cut_end, embPt_glueMid P hk]
      have hX := congrArg Prod.fst hend
      have hY := congrArg Prod.snd hend
      simp only at hX hY
      rw [hc]
      refine Prod.ext ?_ ?_ <;>
        simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, hX, hY] <;> push_cast <;> ring
    have hL34 := (h.claim34 r).2.2 hr
    rw [← hray] at hL34
    rcases eq_or_lt_of_le hq with hq1 | hq2
    · rw [hprevpt.2 hq1.symm] at hL34
      exact hL34.1 hEc
    · exact not_closedRight_of_strictLeft _ hL34 (hside.1 _ (hprevpt.1 hq2))

/-- **Confinement of the second block** (the source analysis §3.4, on `H_n`): with `(u, 1, v)`
extremal, L, `m < c < v` and no contact from `(c, v]`, every translate `E[P_{c..v}] + q·w`, `q ≥ 1`,
lies in `H_n`. -/
theorem IsShield.claimR2_confined (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) : ∀ q : ℕ, 1 ≤ q → ConfinedB h hst c q := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq τ h1 h2
    have hprev : 2 ≤ q → ConfinedB h hst c (q - 1) := fun hq2 => ih (q - 1) (by omega) (by omega)
    have hX : pathPos P c + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k →
        pathPos P (c + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1) → False := by
      intro eA eB
      rcases eq_or_lt_of_le hq with hq1 | hq2
      · obtain rfl : q = 1 := hq1.symm
        exact hL c hmc hcv k (by omega) le_rfl eA
      · exact hst.claimR2_noExit hm (by omega) hcv hJ hq2 (hprev hq2) eA eB
    have hoff : ∀ τ', 4 * c < τ' → τ' ≤ 4 * v →
        ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) :=
      fun τ' a b => hst.claimR2_off hm hmc hcv hJ hq hprev hX a b
    have hanchor : (h.sideCut hst).StrictRight (embPt P (4 * v) + shiftPt P i j q) := by
      have hCR : (h.sideCut hst).ClosedRight (embPt P (4 * v) + shiftPt P i j q) := by
        have := h.confinement hm hst hext (q + 1) (by omega) (4 * u) le_rfl (by omega)
        rwa [embPt_tile P (by omega), show ((q + 1 : ℕ) : ℤ) = 1 + q by push_cast; ring,
          shiftPt_add, ← add_assoc, hst.uv, ← embPt_tile P (by omega)] at this
      rcases hCR with hon | hR
      · exact absurd hon (hoff (4 * v) (by omega) le_rfl)
      · exact hR
    by_cases hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)
    · exact Or.inl hon
    have hoff' : ∀ τ', τ ≤ τ' → τ' ≤ 4 * v →
        ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) := by
      intro τ' a b
      rcases eq_or_lt_of_le a with rfl | hlt
      · exact hon
      · exact hoff τ' (by omega) b
    have hstep : ∀ r < 4 * v - τ, UnitStep (embPt P (4 * v - r) + shiftPt P i j q)
        (embPt P (4 * v - (r + 1)) + shiftPt P i j q) := by
      intro r hr
      apply unitStep_add
      rw [show 4 * v - r = 4 * v - (r + 1) + 1 by omega]
      exact (embPt_step P (by omega)).symm
    have hpar := (h.sideCut hst).pointParity_walk
      (fun r => embPt P (4 * v - r) + shiftPt P i j q) (4 * v - τ) hstep
      (fun r hr => hoff' _ (by omega) (by omega)) (4 * v - τ) le_rfl
    simp only [Nat.sub_zero] at hpar
    rw [show 4 * v - (4 * v - τ) = τ by omega] at hpar
    exact Or.inr ⟨hon, by rw [hpar]; exact hanchor.2⟩

end Confine

section Second

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **The second block is off `h_n` after its start, for every `q ≥ 1`.** -/
theorem IsShield.claimR2_offAll (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 1 ≤ q) {τ : ℕ} (h1 : 4 * c < τ)
    (h2 : τ ≤ 4 * v) : ¬(h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q) := by
  have hlo := hst.contact.lo
  have hum := hst.u_lt_m
  have hvk := hst.contact.hi
  have hconf := h.claimR2_confined hm hst hext hL hmc hcv hJ
  refine hst.claimR2_off hm hmc hcv hJ hq (fun hq2 => hconf (q - 1) (by omega)) ?_ h1 h2
  intro eA eB
  rcases eq_or_lt_of_le hq with hq1 | hq2
  · obtain rfl : q = 1 := hq1.symm
    exact hL c hmc hcv k (by omega) le_rfl eA
  · exact hst.claimR2_noExit hm (by omega) hcv hJ hq2 (hconf (q - 1) (by omega)) eA eB

/-- The second block is off `c` after its start, for every `q ≥ 1`. -/
theorem IsShield.claimR2_offCut (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c : ℕ} (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : 1 ≤ q) {τ : ℕ} (h1 : 4 * c < τ)
    (h2 : τ ≤ 4 * v) : ¬h.cut.OnCut (embPt P τ + shiftPt P i j q) := fun hon =>
  h.claimR2_offAll hm hst hext hL hmc hcv hJ hq h1 h2 (h.sideCut_onCut_of_cut hm hst hon
    (h.claimR2_confined hm hst hext hL hmc hcv hJ q hq τ (by omega) h2))

/-- E2 for the second contact on `c`: for `q > t₂`, `P_{a₂} + q·w` is off `c`. -/
theorem IsShield.claimR2_startOff (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {c t b₂ : ℕ}
    (hext₂ : ExtremalContact P i j k u v c t b₂) (hmc : m < c) (hcv : c < v)
    (hJ : BlockNoContact P i j k c v) {q : ℕ} (hq : t < q) :
    ¬h.cut.OnCut (embPt P (4 * c) + shiftPt P i j q) := by
  intro hon
  have hk := h.lt_len
  have hvk := hst.contact.hi
  have ht := hext₂.cand.2.2.1
  have hR := h.claimR2_confined hm hst hext hL hmc hcv hJ q (by omega) (4 * c) le_rfl (by omega)
  rcases h.cut_closedRight_side hm hst hon hR with ⟨t', h1, h2, et⟩ | ⟨r, hr, er⟩
  · rw [embPt_tile P (by omega)] at et
    have ht' : t' % 4 = 0 := embPt_tile_index P (by omega) (by
      simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add]
      exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _,
        by rw [← mul_add]; exact dvd_mul_right _ _⟩) et.symm
    have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [ec] at et
    exact hext₂.no_higher (q := q) (c := t' / 4) hq (by have := hst.contact.lo; have :=
                                                            hst.contact.um; omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ et)
  · have hx := congrArg Prod.fst er
    rw [h.cut.cutPt_ray1' r, h.cut_X1, embPt_tile P (by omega)] at hx
    have hc := h.mid_k_col
    simp only [scale4Position, shiftPt, Prod.fst_add, glueMid, scale4Midpoint] at hx
    omega

/-- **The second extremal contact** (the source analysis §3.3–3.4).  If `(a₂, t₂, b₂)` is the
largest contact over the sources `[u, v]` and some `b ∈ (m, v]` has a contact of exponent `≥ 2`
(`¬Ẽ1`), then `m < a₂ < v`, `t₂ ≥ 2`, no source of `(a₂, v]` has a contact, and `v < b₂`. -/
theorem IsShield.claimR2_data (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hL : NoIntermediateContact P i j k m v) {b' q' d : ℕ} (hb1 : m < b') (hb2 : b' ≤ v)
    (hq' : 2 ≤ q') (hd1 : i + 1 ≤ d) (hd2 : d ≤ k)
    (e : pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P d)
    {a₂ t₂ b₂ : ℕ} (hext₂ : ExtremalContact P i j k u v a₂ t₂ b₂) :
    m < a₂ ∧ a₂ < v ∧ 2 ≤ t₂ ∧ BlockNoContact P i j k a₂ v ∧ v < b₂ := by
  have hk := h.lt_len
  have hum := hst.u_lt_m
  have hlo := hst.contact.lo
  have hvk := hst.contact.hi
  have hs := hst.contact.shift
  have hmax := hext₂.max b' q' d ⟨by omega, hb2, by omega, hd1, hd2, e⟩
  have hma : m < a₂ := by omega
  obtain ⟨hua, hav', ht1, hb₂1, hb₂2, eb⟩ := hext₂.cand
  have hav : a₂ < v := by
    by_contra hcon
    have hav2 : a₂ = v := by omega
    rw [hav2] at eb
    refine hext.no_higher (q := t₂ + 1) (c := b₂) (by omega) hb₂1 hb₂2 ?_
    have h0 := congrFun hs 0
    have h1 := congrFun hs 1
    simp only [Pi.sub_apply] at h0 h1
    rw [transEq_iff] at eb ⊢
    push_cast at eb ⊢
    constructor <;> linarith [eb.1, eb.2]
  have ht2 : 2 ≤ t₂ := by
    by_contra hcon
    have ht21 : t₂ = 1 := by omega
    rw [ht21] at eb
    exact hL a₂ hma hav b₂ hb₂1 hb₂2 eb
  have hJ : BlockNoContact P i j k a₂ v := fun b q d h1 h2 h3 h4 h5 e =>
    hext₂.no_later h1 h2 h3 h4 h5 e
  refine ⟨hma, hav, ht2, hJ, ?_⟩
  have hconf := h.claimR2_confined hm hst hext hL hma hav hJ
  have hside := h.side_facts hm hst
  have hR := hconf t₂ (by omega) (4 * a₂) le_rfl (by omega)
  rw [embPt_tile P (by omega), scale4_of_transEq P i j a₂ b₂ t₂ eb,
    ← embPt_tile P (by omega)] at hR
  have hvb := (hside.2 (4 * b₂) (by omega) (by omega)).mp hR
  rcases lt_or_eq_of_le (show v ≤ b₂ by omega) with hlt | heq
  · exact hlt
  · exfalso
    rw [← heq] at eb
    have eu : pathPos P a₂ + ((t₂ - 1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P u := by
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      simp only [Pi.sub_apply] at h0 h1
      rw [transEq_iff] at eb ⊢
      push_cast [Nat.cast_sub (by omega : 1 ≤ t₂)]
      constructor <;> linarith [eb.1, eb.2]
    have hR' := hconf (t₂ - 1) (by omega) (4 * a₂) le_rfl (by omega)
    rw [embPt_tile P (by omega), scale4_of_transEq P i j a₂ u _ eu,
      ← embPt_tile P (by omega)] at hR'
    have := (hside.2 (4 * u) (by omega) (by omega)).mp hR'
    omega

/-- **H1 for a Case-B curve over a partial state** (`IsShield.caseB_shape` uses only H1, H2). -/
theorem PartialState.caseB_shape' {h : IsShield S P i j k} {M : ℕ}
    (hps : PartialState h m₀ M s a f) {b t m' : ℕ} (hb1 : i + 1 ≤ b) (hbm : b ≤ M)
    (hm1 : i + 1 ≤ m') (hm2 : m' ≤ k)
    (ebt : pathPos P b + (t : ℤ) • (pathPos P j - pathPos P i) = pathPos P m') :
    StateCurveShape P i j k m₀ m' (s + t) (caseBCutoff b M a) (caseBCurve P i j b M t f) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have ha := hps.shape.cutoff_nonpos
  have hf0 : f 0 = embPt P (4 * M) := by rw [hps.shape.endpoint, embPt_tile P (by omega)]
  have hEinj : ∀ {t t' : ℕ}, t ≤ 4 * k + 2 → t' ≤ 4 * k + 2 → embPt P t = embPt P t' →
      t = t' := fun _ _ e => embPt_inj P (by omega) (by omega) e
  have hend : caseBCurve P i j b M t f 0 = scale4Position (pathPos P m') := by
    rw [← scale4_of_transEq P i j b m' t ebt]
    rcases caseBCurve_cases P i j b M t f hbm le_rfl with ⟨h1, e⟩ | ⟨n, hn, hz, e⟩
    · have hb : b = M := by omega
      rw [e, show (0 : ℤ) + 4 * ((M : ℤ) - b) = 0 by omega, hps.shape.endpoint, hb]
    · have : n = 0 := by omega
      subst this
      rw [e, Nat.add_zero, embPt_tile P (by omega)]
  obtain ⟨N, bs, p, q, r, rev, h0, hN, hpc⟩ := hps.shape.pieces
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
  · intro z hz
    by_cases h1 : z + 1 ≤ -(4 * ((M : ℤ) - b))
    · rw [caseBCurve_first P i j b M t f h1, caseBCurve_first P i j b M t f (by omega)]
      apply unitStep_add
      have := hps.shape.step (z + 4 * ((M : ℤ) - b)) (by omega)
      rwa [show z + 4 * ((M : ℤ) - b) + 1 = z + 1 + 4 * ((M : ℤ) - b) by ring] at this
    by_cases h2 : z ≤ -(4 * ((M : ℤ) - b))
    · rw [caseBCurve_first P i j b M t f h2, show z + 4 * ((M : ℤ) - b) = 0 by omega, hf0,
        show z + 1 = -((4 * (M - b) - 1 : ℕ) : ℤ) by omega,
        caseBCurve_second P i j b M t f (by omega)]
      apply unitStep_add
      rw [show 4 * b + (4 * (M - b) - 1) = 4 * M - 1 by omega]
      have := embPt_step P (t := 4 * M - 1) (by omega)
      rw [show 4 * M - 1 + 1 = 4 * M by omega] at this
      exact this.symm
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨(-z).toNat, by omega⟩
      rw [caseBCurve_second P i j b M t f (by omega),
        show -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) by omega, caseBCurve_second P i j b M t f (by omega)]
      apply unitStep_add
      have := embPt_step P (t := 4 * b + (n - 1)) (by omega)
      rw [show 4 * b + (n - 1) + 1 = 4 * b + n by omega] at this
      exact this.symm
  · have mixed : ∀ z n, z ≤ -(4 * ((M : ℤ) - b)) → n < 4 * (M - b) →
        caseBCurve P i j b M t f z ≠ caseBCurve P i j b M t f (-(n : ℤ)) := by
      intro z n hz hn e
      rw [caseBCurve_first P i j b M t f hz, caseBCurve_second P i j b M t f hn] at e
      have e' := add_right_cancel e
      have hon : h.cut.OnCut (f (z + 4 * ((M : ℤ) - b))) := by
        rw [e']; exact h.onCut_embPt (by omega) (by omega)
      have hz0 := (hps.inC _ (by omega)).2.mp hon
      rw [hz0, hf0] at e'
      have := hEinj (by omega) (by omega) e'
      omega
    intro z z' hz hz' e
    rcases caseBCurve_cases P i j b M t f hbm hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
      rcases caseBCurve_cases P i j b M t f hbm hz' with ⟨h1', e1'⟩ | ⟨n', hn', rfl, e1'⟩
    · rw [e1, e1'] at e
      have := hps.shape.simple _ _ (by omega) (by omega) (add_right_cancel e)
      omega
    · exact absurd e (mixed z n' h1 hn')
    · exact absurd e.symm (mixed z' n h1' hn)
    · rw [e1, e1'] at e
      have := hEinj (by omega) (by omega) (add_right_cancel e)
      omega
  · intro n
    unfold caseBCutoff
    rw [caseBCurve_first P i j b M t f (by omega),
      show a - 4 * ((M : ℤ) - b) - n + 4 * ((M : ℤ) - b) = a - n by ring, hps.shape.tail n,
      add_assoc, ← shiftPt_add, Nat.cast_add]
  · refine ⟨N + 1, fun l => if l ≤ N then bs l - 4 * ((M : ℤ) - b) else 0,
      fun l => if l < N then p l else b, fun l => if l < N then q l else M,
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
        rw [caseBCurve_first P i j b M t f (by omega),
          show bs l - 4 * ((M : ℤ) - b) + n + 4 * ((M : ℤ) - b) = bs l + n by ring, this,
          add_assoc, ← shiftPt_add, Nat.cast_add]
      · rw [heq]
        simp only [lt_irrefl, if_false, le_refl, if_true, hN, show ¬(N + 1 ≤ N) by omega]
        refine ⟨hb1, hbm, by omega, by ring, ?_⟩
        intro n hn
        rw [zero_sub, caseBCurve_last P i j b M t f hbm hf0 hn]
        simp

/-- **The second partial state** (the source analysis §3.5, on `H_n`): with `f₁ = caseBCurve P i j u
m 1 f` (the first Claim-R curve), `f₂ = caseBCurve P i j a₂ v t₂ f₁` satisfies H1–H3 at `b₂`. -/
theorem IsShield.claimR2_partialState (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m u 1 v)
    (hmv : m < v) (hL : NoIntermediateContact P i j k m v) {a₂ t₂ b₂ : ℕ}
    (hext₂ : ExtremalContact P i j k u v a₂ t₂ b₂) (hma : m < a₂) (hav : a₂ < v) (ht2 : 2 ≤ t₂)
    (hJ : BlockNoContact P i j k a₂ v) :
    PartialState h m₀ b₂ (s + 1 + t₂) (caseBCutoff a₂ v (caseBCutoff u m a))
      (caseBCurve P i j a₂ v t₂ (caseBCurve P i j u m 1 f)) := by
  have hk := h.lt_len
  have hum := hst.u_lt_m
  have hlo := hst.contact.lo
  have hvk := hst.contact.hi
  obtain ⟨-, -, -, hb₂1, hb₂2, eb⟩ := hext₂.cand
  have pf₁ := h.caseB_partialState hm hst hext hmv
  have hconf := h.claimR2_confined hm hst hext hL hma hav hJ
  have hside := h.side_facts hm hst
  have hP2 : embPt P (4 * a₂) + shiftPt P i j t₂ = embPt P (4 * b₂) := by
    rw [embPt_tile P (by omega), scale4_of_transEq P i j a₂ b₂ t₂ eb, ← embPt_tile P (by omega)]
  have hsplit : ∀ q : ℕ, 1 ≤ q →
      shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    intro q hq
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub hq]; ring
  have hadd : ∀ (x : Point) (p q : ℕ), x + shiftPt P i j p + shiftPt P i j q =
      x + shiftPt P i j ((p + q : ℕ) : ℤ) := by
    intro x p q
    rw [add_assoc, ← shiftPt_add, Nat.cast_add]
  -- a point of the block plus `q·w` is never a point of the first curve
  have blockF1 : ∀ q : ℕ, 1 ≤ q → ∀ τ, 4 * a₂ ≤ τ → τ ≤ 4 * v → ∀ z₁ : ℤ, z₁ ≤ 0 →
      embPt P τ + shiftPt P i j q ≠ caseBCurve P i j u m 1 f z₁ := by
    intro q hq τ h1 h2 z₁ hz₁ e
    rcases caseBCurve_cases P i j u m 1 f hst.contact.um hz₁ with ⟨g1, ge⟩ | ⟨n, hn, rfl, ge⟩
    · rw [ge, hsplit q hq, ← add_assoc] at e
      have e' := add_right_cancel e
      rcases eq_or_lt_of_le hq with hq1 | hq2
      · rw [← hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero] at e'
        have hon : h.cut.OnCut (f (z₁ + 4 * ((m : ℤ) - u))) := by
          rw [← e']; exact h.onCut_embPt (by omega) (by omega)
        have hz0 := (hst.inC _ (by omega)).2.mp hon
        rw [hz0, hst.f0] at e'
        have := embPt_inj P (by omega) (by omega) e'
        omega
      · have hR := hconf (q - 1) (by omega) τ h1 h2
        rw [e'] at hR
        obtain ⟨-, hvm⟩ := hst.f_closedRight hm (by omega) hR
        omega
    · rw [ge, hsplit q hq, ← add_assoc] at e
      have e' := add_right_cancel e
      rcases eq_or_lt_of_le hq with hq1 | hq2
      · rw [← hq1, show 1 - 1 = 0 from rfl, shiftPt_natZero, add_zero] at e'
        have := embPt_inj P (by omega) (by omega) e'
        omega
      · have hR := hconf (q - 1) (by omega) τ h1 h2
        rw [e'] at hR
        have := (hside.2 (4 * u + n) (by omega) (by omega)).mp hR
        omega
  refine ⟨pf₁.caseB_shape' (by omega) hav.le hb₂1 hb₂2 eb, ?_, ?_⟩
  · -- H2
    intro z hz
    rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz with
        ⟨h1, e⟩ | ⟨n, hn, rfl, e⟩
    · rw [e]
      refine ⟨?_, iff_of_false ((pf₁.sep t₂ (by omega)).2 _ (by omega)) (by omega)⟩
      rcases caseBCurve_cases P i j u m 1 f hst.contact.um (z := z + 4 * ((v : ℤ) - a₂))
          (by omega) with ⟨g1, ge⟩ | ⟨n, hn, -, ge⟩
      · rw [ge, hadd]
        exact hside.1 _ (Or.inr (hst.fq_strictRight (by omega) (by omega)))
      · rw [ge, hadd]
        exact hside.1 _ (h.confinement hm hst hext (1 + t₂) (by omega) (4 * u + n) (by omega)
          (by omega))
    · rw [e]
      refine ⟨hside.1 _ (hconf t₂ (by omega) (4 * a₂ + n) (by omega) (by omega)), ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · refine iff_of_true ?_ (by simp)
        rw [Nat.add_zero, hP2]
        exact h.onCut_embPt (by omega) (by omega)
      · exact iff_of_false (h.claimR2_offCut hm hst hext hL hma hav hJ (by omega) (by omega)
          (by omega)) (by omega)
  · -- H3
    intro q hq
    refine ⟨?_, ?_⟩
    · intro z z' hz hz' e
      rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz with ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩ <;>
        rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz' with
            ⟨h1', e1'⟩ |
          ⟨n', hn', rfl, e1'⟩ <;>
        rw [e1, e1', add_right_comm] at e <;> have e' := add_right_cancel e
      · exact (pf₁.sep q hq).1 _ _ (by omega) (by omega) e'
      · exact (pf₁.sep q hq).2 (z + 4 * ((v : ℤ) - a₂)) (by omega)
          (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
      · exact blockF1 q hq (4 * a₂ + n) (by omega) (by omega) _ (by omega) e'
      · have hR := hconf q hq (4 * a₂ + n) (by omega) (by omega)
        rw [e'] at hR
        have := (hside.2 (4 * a₂ + n') (by omega) (by omega)).mp hR
        omega
    · intro z hz
      rcases caseBCurve_cases P i j a₂ v t₂ (caseBCurve P i j u m 1 f) hav.le hz with
          ⟨h1, e1⟩ | ⟨n, hn, rfl, e1⟩
      · rw [e1, hadd]
        exact (pf₁.sep (t₂ + q) (by omega)).2 _ (by omega)
      · rw [e1, hadd]
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · rw [Nat.add_zero]
          exact h.claimR2_startOff hm hst hext hL hext₂ hma hav hJ (by omega)
        · exact h.claimR2_offCut hm hst hext hL hma hav hJ (by omega) (by omega) (by omega)

end Second

section Reset2

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

/-- **The completed reset at a partial state** (the direct branch of
`IsShield.caseB_direct_or_claimR`, the source analysis §2 and §3.6).  If, for every forward run
`P_{u'..M}` with no later contact, `E[P_{u'..M}] + P_iP_j` meets `f` only at its start, then the
partial state `(M, f)` completes to an ordinary state or to a special state at `M`. -/
theorem IsShield.reset_of_curve (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (h33 : TranslatedRouteInD h) (hR : CommonRoute h) {M s : ℕ} {a : ℤ} {f : ℤ → Point}
    (hps : PartialState h m₀ M s a f) (hiM : i + 1 < M)
    (hcurve : ∀ u', i + 1 ≤ u' → u' ≤ M →
      (∀ n d, u' < n → n ≤ M → i + 1 ≤ d → d ≤ k →
        Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P d) →
      ∀ τ, 4 * u' ≤ τ → τ ≤ 4 * M → ∀ z : ℤ, z ≤ 0 → f z = embPt P τ + shiftPt P i j 1 →
        τ = 4 * u') :
    (∃ u' v', OrdinaryState h m₀ u' M v' s a f) ∨ ∃ u', SpecialState h m₀ u' M s a f := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hP' : ProduciblePath S P := ⟨parent, hP⟩
  have hMk := hps.shape.m_hi
  obtain ⟨br, ar, u', v', hab, hb, hu1, hu'M, hv1, hvk', hrb, hrun, hbam, hc, huniq, hnc⟩ :=
    h.state_contact_data hjk hps hiM
  have hv := contact_ge_succ_j h hP h33 (by omega) hc
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  have hra : rv (cutRoute h) ar = pathPos P u' := by
    have := hrun 0 (Nat.zero_le _); simpa using this
  set w4 := scale4Position (fwdShift P i j) with hw4
  have hs1 : shiftPt P i j 1 = w4 := shiftPt_one_fwd' P i j
  have hX0 : embPt P (4 * u') + w4 = scale4Position (pathPos P v') := by
    rw [embPt_tile P (by omega), ← hcu, scale4_translatePos]
  have key : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M → ∀ s', 4 * i + 2 ≤ s' → s' ≤ 4 * k + 2 →
      embPt P s' = embPt P t' + w4 →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 s' hs1' hs2 he
    rcases trans_core_contact hk hu1 hu'M.le hMk hnc' hnot ht1 ht2 hs1' hs2 he.symm with
      ⟨rfl, -, -, -, -⟩ | ⟨-, hA, hB', hsk, -⟩
    · exact Or.inl hX0
    · have hvk'' : v' = k := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
      exact Or.inr ⟨hvk'', hB', s', by omega, hs2, he⟩
  have cutc : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M →
      h.cut.OnCut (embPt P t' + w4) →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨s', h1, h2, he⟩ | hr | hr
    · exact key t' ht1 ht2 s' h1 h2 he
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      exact run_misses_south h hP' h33 hb hbam hab.le hMk hrun ht1 ht2 hr
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      exact trans_misses_north h hu1 hMk ht1 ht2 hr
  have bdry : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M →
      StateBoundaryPoint P k M f (embPt P t' + w4) →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 hx
    rcases hx with ⟨z, hz, ez⟩ | ⟨s', h1, h2, he⟩ | hr
    · rw [← hs1] at ez
      have := hcurve u' hu1 hu'M.le hnc' t' ht1 ht2 z hz ez
      subst this
      exact Or.inl hX0
    · exact key t' ht1 ht2 s' (by omega) h2 he
    · exact absurd hr (trans_misses_north h hu1 hMk ht1 ht2)
  have hMv : M ≤ v' := by
    by_contra hlt
    push Not at hlt
    obtain ⟨-, -, hleft, -⟩ := h.stateCut_facts hps
    set κ := h.stateCut hps with hκ
    have hL : κ.StrictLeft (scale4Position (pathPos P v')) := by
      rw [← embPt_tile P (by omega)]; exact hleft _ (by omega) (by omega)
    set N := 4 * (M - u') with hN
    let β : ℕ → Point := fun n => embPt P (4 * u' + n) + w4
    have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
      intro n hn
      simp only [β]
      apply unitStep_add
      rw [show 4 * u' + (n + 1) = 4 * u' + n + 1 by omega]
      exact embPt_step P (by omega)
    have hoff : ∀ n ≤ N, ¬κ.OnCut (β n) := by
      intro n hn hon
      rcases bdry (4 * u' + n) (by omega) (by omega) ((h.stateCut_onCut_iff hps _).mp hon) with
        e | ⟨hvk'', -, -⟩
      · exact hL.1 (by rw [← e]; exact hon)
      · omega
    have hw := κ.pointParity_walk β N hstep hoff N le_rfl
    have hNpt : β N = f 0 + shiftPt P i j 1 := by
      simp only [β]
      rw [hps.shape.endpoint, show 4 * u' + N = 4 * M by omega, embPt_tile P (by omega), hs1]
    have hR := hps.fw_strictRight_g (z := 0) le_rfl
    rw [← hNpt] at hR
    have h0 : β 0 = scale4Position (pathPos P v') := by simp only [β, add_zero]; exact hX0
    have e1 := hR.2
    rw [hw, h0, hL.2] at e1
    have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
    exact hz _ e1
  have hshift : pathPos P v' - pathPos P u' = pathPos P j - pathPos P i := by
    rw [← hcu]
    funext c
    simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
    ring
  have htyped : (pathNode P u').2 = (pathNode P v').2 := by
    obtain ⟨R, hpos, ht1, ht2, -, -⟩ := hR
    have hmem : pathPos P u' ∈ TypedWord.positions R := by
      rw [hpos, ← hra, rv_eq (by omega)]; exact List.getElem_mem _
    obtain ⟨n, hnR, hn1⟩ := List.mem_map.mp hmem
    have e1 := ht1 n hnR u' hu1 (by omega) hn1
    have e2 := ht2 n hnR v' hv hvk' (by
      rw [hn1, ← hcu]
      funext c
      simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      ring)
    exact e1.symm.trans e2
  have hTE : ∀ x, TransEmb P i j u' M 1 x → ∃ t', 4 * u' ≤ t' ∧ t' ≤ 4 * M ∧
      x = embPt P t' + w4 := by
    rintro x ⟨t', h1, h2, rfl⟩
    exact ⟨t', h1, h2, by rw [hs1]⟩
  by_cases hsp : v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) =
      pathPos P (k + 1)
  · right
    obtain ⟨hvk'', hk1⟩ := hsp
    have hex : ExitHalfPoint P k (scale4Position (pathPos P v')) :=
      ⟨4 * k, le_rfl, by omega, by rw [embPt_tile P (by omega), hvk'']⟩
    refine ⟨u', ⟨hps, hu1, hu'M.le, hMk, by rw [← hvk'']; exact hshift,
      by rw [← hvk'']; exact htyped, ?_, ?_, ?_⟩⟩
    · rw [← hk1]
      funext c
      simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      ring
    · intro x hx hon
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases cutc t' h1 h2 hon with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
    · intro x hx hbd
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases bdry t' h1 h2 hbd with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
  · left
    refine ⟨u', v', hps, ⟨hu1, hu'M.le, hMv, hvk', hshift, htyped, ?_, ?_⟩⟩
    · intro x hx hon
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases cutc t' h1 h2 hon with e | ⟨h1', h2', -⟩
      · exact e
      · exact absurd ⟨h1', h2'⟩ hsp
    · intro x hx hbd
      obtain ⟨t', h1, h2, rfl⟩ := hTE x hx
      rcases bdry t' h1 h2 hbd with e | ⟨h1', h2', -⟩
      · exact e
      · exact absurd ⟨h1', h2'⟩ hsp

/-- **Piece 2 for the second curve** (the source analysis §3.6): with `t ≥ 2` and no contact from
`(c, M]`, a micro point of `E[P_{u'..b₂}] + P_iP_j` (a run with no later contact) on
`caseBCurve P i j c M t f₁` is its start. -/
theorem IsShield.claimR2_curve_trans (h : IsShield S P i j k) {M s₁ : ℕ} {a₁ : ℤ}
    {f₁ : ℤ → Point} (hps : PartialState h m₀ M s₁ a₁ f₁) {c t b₂ : ℕ} (hcM : c ≤ M)
    (ht : 2 ≤ t) (hJ : BlockNoContact P i j k c M)
    (eb : pathPos P c + (t : ℤ) • (pathPos P j - pathPos P i) = pathPos P b₂) (hb₂ : b₂ ≤ k)
    {u' : ℕ} (hu1 : i + 1 ≤ u') (hu'b : u' ≤ b₂)
    (hnc : ∀ n d, u' < n → n ≤ b₂ → i + 1 ≤ d → d ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P d)
    {τ : ℕ} (h1 : 4 * u' ≤ τ) (h2 : τ ≤ 4 * b₂) {z : ℤ} (hz : z ≤ 0)
    (e : caseBCurve P i j c M t f₁ z = embPt P τ + shiftPt P i j 1) : τ = 4 * u' := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have hsplit : shiftPt P i j (t : ℤ) = shiftPt P i j ((t - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; omega
  rcases caseBCurve_cases P i j c M t f₁ hcM hz with ⟨hz1, ef⟩ | ⟨n, hn, rfl, ef⟩
  · exfalso
    rw [ef, hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    exact (hps.sep (t - 1) (by omega)).2 (z + 4 * ((M : ℤ) - c)) (by omega)
      (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
  · rw [ef, hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    obtain ⟨-, hτ0, et⟩ := trans_q_contact (i := i) (j := j) (b := c) (m := M) (q := t - 1) hk hMk
      (fun n d hn1 hn2 hd1 hd2 ed => hJ n (t - 1) d hn1 hn2 (by omega) hd1 hd2 ed)
      (σ := 4 * c + n) (τ := τ) (by omega) (by omega) (by omega) (by omega) e'
    obtain ⟨a0, a1⟩ := (transEq_iff P i j _ _ _).mp et
    obtain ⟨b0, b1⟩ := (transEq_iff P i j _ _ _).mp eb
    have htt : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
    rw [htt] at a0 a1
    have hcont : Position.translate (fwdShift P i j) (pathPos P (τ / 4)) = pathPos P b₂ := by
      refine position2_ext ?_ ?_ <;>
        simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
      · linear_combination b0 - a0
      · linear_combination b1 - a1
    by_contra hne
    exact hnc (τ / 4) b₂ (by omega) (by omega) (by omega) hb₂ hcont

/-- **Row 36j, `ClaimRContinue`** (the source analysis §1.6; the source analysis §3.3–3.6) from row
33 and the typed common route.  The second extremal contact `(a₂, t₂, b₂)` over `[u, v]` gives the
partial state `f₂ = caseBCurve P i j a₂ v t₂ f₁` at `b₂ > v` (`claimR2_partialState`), whose
completed reset (`reset_of_curve`, piece 2 by `claimR2_curve_trans`) is ordinary or special. -/
theorem IsShield.claimRContinue_of_route (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h) (hR : CommonRoute h) :
    ClaimRContinue h m₀ := by
  intro u m v s a f hst hext hmv hL hE
  have hk := h.lt_len
  have hum := hst.u_lt_m
  have hlo := hst.contact.lo
  have hvk := hst.contact.hi
  obtain ⟨b', hb1, hb2, q', hq', d, hd1, hd2, e⟩ : ∃ b', m < b' ∧ b' ≤ v ∧ ∃ q' : ℕ, 2 ≤ q' ∧
      ∃ d, i + 1 ≤ d ∧ d ≤ k ∧
        pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P d := by
    unfold NoHigherContact NoContactFrom at hE
    push Not at hE
    exact hE
  obtain ⟨a₂, t₂, b₂, hext₂⟩ :=
    h.exists_extremal_of_candidate (u := u) (m := v) hvk ⟨by omega, hb2, by omega, hd1, hd2, e⟩
  obtain ⟨hma, hav, ht2, hJ, hvb⟩ := h.claimR2_data hm hst hext hL hb1 hb2 hq' hd1 hd2 e hext₂
  have pf₁ := h.caseB_partialState hm hst hext hmv
  have pf₂ := h.claimR2_partialState hm hst hext hmv hL hext₂ hma hav ht2 hJ
  rcases h.reset_of_curve hP hjk h33 hR pf₂ (by omega)
      (fun u' hu1 hu'b hnc τ h1 h2 z hz ez =>
        h.claimR2_curve_trans pf₁ hav.le ht2 hJ hext₂.cand.2.2.2.2.2 hext₂.cand.2.2.2.2.1
          hu1 hu'b hnc h1 h2 hz ez) with ⟨u', v', hst'⟩ | ⟨u', hsp⟩
  · exact Or.inr (Or.inl ⟨u', b₂, v', _, _, _, hvb, hst'⟩)
  · exact Or.inr (Or.inr ⟨u', b₂, _, _, _, hsp⟩)

end Reset2

variable (Label) in
/-- **Row 36j, the two geometric parts in route-explicit form** (the source analysis §1, §3, §7-F3):
for every seed-anchored `P` in prefix normal form with `j < k`, row 33 (`TranslatedRouteInD h`) and
the typed common route give `ResetDichotomy` and `ClaimRContinue` for every dominant index.  No
`¬FragilePath` premise. -/
def ResetPartsFullStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
    (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
    ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k →
      Route.TranslatedRouteInD h → CommonRoute h → ∀ m₀, IsDominant P i j k m₀ →
        ResetDichotomy h m₀ ∧ ClaimRContinue h m₀

/-- **Row 36j, both geometric parts** (`ResetPartsFullStatement`), unconditionally: Lemma A
(`resetDichotomy_of_route`) and Claim R continued (`claimRContinue_of_route`). -/
theorem resetPartsFullStatement : ResetPartsFullStatement Label := by
  intro S _ parent P hP i j k h _ hjk h33 hR m₀ hm
  exact ⟨h.resetDichotomy_of_route hP hjk hm h33 hR, h.claimRContinue_of_route hP hjk hm h33 hR⟩

/-- **Row 36j, both geometric parts from row 33** (`ResetPartsStatement`), given the row-33
premise `hD` (the same shape as the bridge branch's `initStatement_of_rows`). -/
theorem resetPartsStatement_of_rows
    (hD : ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
      (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
      ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k →
        Route.TranslatedRouteInD h) :
    ResetPartsStatement Label := by
  intro S htemp parent P hP i j k h hlen hjk _ hR m₀ hm
  exact resetPartsFullStatement S htemp parent P hP i j k h hlen hjk
    (hD S htemp parent P hP i j k h hlen hjk) hR m₀ hm

end MRW20
end Tile
