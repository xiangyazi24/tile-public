/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.SideRegion

/-!
# MRW20 Lemma 3.1, confinement (rows 36f, 36g)

MRW20 PLAN v10 §2 rows **36f** (mrw. 2114–2225, repaired to all `q ≥ 1`, with the exit
half-edge case (e) of D; F2 §1.2) and **36g** (mrw. 2222–2225).

For an ordinary state and the extremal contact `(a, t, m')` (row 36e), every translate
`E[P_{a..m}] + q·P_iP_j`, `q ≥ 1`, lies in `H_n` (`IsShield.confinement`).  `q = 1`: the translate
is part of `h_n`.  `q ≥ 2` (strong induction): the curve starts at `P_m + q·w ∈ f + q·w`, which
is strictly right of `h_n`; a point of the translate (other than its end) on `h_n` would give
* on `f + w` or on `E[P_{u..m}] + w`: a point of the translate `q − 1` (inside `H_n`) on `f` or on
  `E[P_{u..m}]`, hence `= P_m = P_v` (`f ∩ H_n ⊆ {f 0}`, row 36d), a contact `(b, q − 1)` with
  `b > a`;
* on `E[P_{v..k}]`: a shared tile or a shared bond, a contact `(b, q)` with `b > a`, except the
  exit half-edge case `P_a + q·w = P_k`, `P_{a+1} + q·w = P_{k+1}`, where the translate meets
  `h_n` only on `[P_k, l^k(0)]` (case (e));
* on `l^k`: then the translate `q − 1 ⊆ H_n ⊆ C` meets `l^k + P_jP_i` above its base,
  contradicting Claim 3.4.
Row 36g: `P_{m'} = P_a + t·w ∈ H_n`, so `m' ≥ v ≥ m` (row 36d).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-- A south ray whose column is west of the start column of a south/north cut and which avoids
the cut lies strictly left of it (G1.18-cal with `d = south`). -/
theorem south_strictLeft (κ : TwoEndedCut) (hd0 : κ.d0 = .negative)
    (hd1 : κ.d1 = .positive) {x : Point} (hX : x.1 < κ.X0)
    (hoff : ∀ r : ℕ, ¬κ.OnCut (x.1, x.2 - r)) : κ.StrictLeft x := by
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
  refine hcal.2.1.mpr ?_
  have hF : κ.farCount .negative (x.1, x.2 + 1).1 = 0 := by
    unfold TwoEndedCut.farCount
    rw [TwoEndedCut.ind_false _ (fun h => by have := h.2; dsimp only at this; omega),
      TwoEndedCut.ind_false _ (fun h => by have := h.1; rw [hd1] at this; cases this)]
    rfl
  rw [hF, (κ.g1_7.2.2.2.1) ⟨hd0, hd1⟩]

section Arith

variable {law : Model.InteractionLaw (GluePort Label)}

theorem shiftPt_add (P : TypedPath 2 law) (i j : ℕ) (p q : ℤ) :
    shiftPt P i j (p + q) = shiftPt P i j p + shiftPt P i j q := by
  refine Prod.ext ?_ ?_ <;> simp only [shiftPt, Prod.fst_add, Prod.snd_add] <;> ring

/-- `pos(P_b) + q·P_iP_j = pos(P_c)`, read on coordinates. -/
theorem transEq_iff (P : TypedPath 2 law) (i j b c : ℕ) (q : ℤ) :
    pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c ↔
      pathPos P b 0 + q * (pathPos P j 0 - pathPos P i 0) = pathPos P c 0 ∧
        pathPos P b 1 + q * (pathPos P j 1 - pathPos P i 1) = pathPos P c 1 := by
  constructor
  · intro e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
    exact ⟨e0, e1⟩
  · rintro ⟨e0, e1⟩
    funext d
    fin_cases d
    · simpa using e0
    · simpa using e1

/-- Micro-point form of a translate equation. -/
theorem transEq_of_scale4 (P : TypedPath 2 law) (i j b c : ℕ) (q : ℤ)
    (e : scale4Position (pathPos P b) + shiftPt P i j q = scale4Position (pathPos P c)) :
    pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c := by
  rw [transEq_iff]
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] at e0 e1
  constructor <;> linarith

/-- A micro point of `E[P]` at a tile point has index `≡ 0 (mod 4)`. -/
theorem embPt_tile_index (P : TypedPath 2 law) {τ : ℕ} (hτ : τ < 4 * (P.nodes.length - 1))
    {p : Point} (hp : 4 ∣ p.1 ∧ 4 ∣ p.2) (e : embPt P τ = p) : τ % 4 = 0 := by
  have hq : τ / 4 + 1 < P.nodes.length := by omega
  have eb := embPt_bond P hq (l := τ % 4) (by omega)
  rw [Nat.div_add_mod] at eb
  rw [eb] at e
  subst e
  obtain ⟨⟨c0, h0⟩, ⟨c1, h1⟩⟩ := hp
  rcases segPt_cases (pathPos_adjacent P hq) with ⟨-, -, eq⟩ | ⟨-, -, eq⟩ | ⟨-, -, eq⟩ |
      ⟨-, -, eq⟩ <;> rw [eq] at h0 h1 <;> dsimp only at h0 h1 <;> omega

/-- **Shared bond.** Two non-tile micro points of `E[P]`, one translated by `q·P_iP_j`, coincide
only if the two bonds coincide (in the same or the opposite orientation). -/
theorem embPt_overlap (P : TypedPath 2 law) (i j : ℕ) (q : ℤ) {b c l l' : ℕ}
    (hb : b + 1 < P.nodes.length) (hc : c + 1 < P.nodes.length) (hl : 1 ≤ l ∧ l ≤ 3)
    (hl' : 1 ≤ l' ∧ l' ≤ 3)
    (e : embPt P (4 * b + l) + shiftPt P i j q = embPt P (4 * c + l')) :
    (pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c ∧
        pathPos P (b + 1) + q • (pathPos P j - pathPos P i) = pathPos P (c + 1) ∧ l = l') ∨
      (pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P (c + 1) ∧
        pathPos P (b + 1) + q • (pathPos P j - pathPos P i) = pathPos P c ∧ l + l' = 4) := by
  rw [embPt_bond P hb (by omega), embPt_bond P hc (by omega)] at e
  simp only [transEq_iff]
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [shiftPt, Prod.fst_add, Prod.snd_add] at e0 e1
  generalize q * (pathPos P j 0 - pathPos P i 0) = Q0 at *
  generalize q * (pathPos P j 1 - pathPos P i 1) = Q1 at *
  rcases segPt_cases (pathPos_adjacent P hb) with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ |
      ⟨a0, a1, ea⟩ <;>
    rcases segPt_cases (pathPos_adjacent P hc) with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ |
      ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
    rw [ea, ec] at e0 e1 <;> dsimp only at e0 e1 <;> omega

end Arith

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Points of `f` other than its end are off `h_n` (H2, H3, H4). -/
theorem OrdinaryState.f_off_side {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    {z : ℤ} (hz : z < 0) : ¬(h.sideCut hst).OnCut (f z) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hon2 : ¬h.cut.OnCut (f z) := fun hon => by
    have := (hst.inC z hz.le).2.mp hon; omega
  intro hs
  rcases h.sideCut_onCut hst hs with ⟨z', hz', e⟩ | ⟨t', h1, h2, e⟩ | ⟨t', h1, h2, e⟩ | ⟨r, hr, e⟩
  · have := (hst.sep 1 le_rfl).1 z' z hz' hz.le
    rw [Nat.cast_one] at this
    exact this e.symm
  · have hx := hst.contact.bdry_once _ ⟨t', h1, h2, e⟩ (Or.inl ⟨z, hz.le, rfl⟩)
    have hPv : h.cut.OnCut (scale4Position (pathPos P v)) := by
      rw [← embPt_tile P (by omega)]; exact h.onCut_embPt (by omega) (by omega)
    exact hon2 (by rw [hx]; exact hPv)
  · exact hon2 (e ▸ h.onCut_embPt (by omega) (by omega))
  · exact hon2 (e ▸ ⟨_, rfl⟩)

/-- **Row 36d/36f**: `f` without its end is strictly left of `h_n` (its south tail is west of
the tail of `f + w`). -/
theorem OrdinaryState.f_strictLeft {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z < 0) :
    (h.sideCut hst).StrictLeft (f z) := by
  have hv := h.vector_east
  have hcut := hst.shape.cutoff_nonpos
  set σ := h.sideCut hst
  have hX0 : σ.X0 = (f a).1 + 4 * (pathPos P j 0 - pathPos P i 0) := by
    unfold TwoEndedCut.X0
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]
    simp [shiftPt]
  have htail : ∀ r : ℕ, σ.StrictLeft (f (a - 1 - r)) := by
    intro r
    refine south_strictLeft σ rfl rfl ?_ ?_
    · rw [show a - 1 - (r : ℤ) = a - ((1 + r : ℕ) : ℤ) by push_cast; ring,
        hst.shape.tail_pt, hX0]
      dsimp only
      omega
    · intro r'
      have e : (((f (a - 1 - r)).1, (f (a - 1 - r)).2 - r') : Point) =
          f (a - ((1 + r + r' : ℕ) : ℤ)) := by
        rw [show a - 1 - (r : ℤ) = a - ((1 + r : ℕ) : ℤ) by push_cast; ring,
          hst.shape.tail_pt, hst.shape.tail_pt]
        refine Prod.ext rfl ?_
        dsimp only; push_cast; ring
      rw [e]
      exact hst.f_off_side (by omega)
  rcases le_or_gt z (a - 1) with hza | hza
  · have := htail (a - 1 - z).toNat
    rwa [show a - 1 - ((a - 1 - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - (a - 1)).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a - 1 + r)) (f (a - 1 + (r + 1 : ℕ))) := by
      intro r hr
      have := hst.shape.step (a - 1 + r) (by omega)
      rwa [show a - 1 + ((r + 1 : ℕ) : ℤ) = a - 1 + r + 1 by push_cast; ring]
    have hpar := σ.pointParity_walk (fun r => f (a - 1 + r)) n hstep
      (fun r hr => hst.f_off_side (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a - 1 + (n : ℤ) = z by omega] at hpar
    exact ⟨hst.f_off_side hz, by rw [hpar]; exact h0.2⟩

/-- `f ∩ H_n ⊆ {f 0}`, and `f 0 = P_m ∈ H_n` only if `v ≤ m`. -/
theorem OrdinaryState.f_closedRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z ≤ 0)
    (hR : (h.sideCut hst).ClosedRight (f z)) : z = 0 ∧ v ≤ m := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  rcases eq_or_lt_of_le hz with rfl | hz
  · rw [hst.f0] at hR
    have := ((h.side_facts hm hst).2 (4 * m) (by omega) (by omega)).mp hR
    exact ⟨rfl, by omega⟩
  · exact absurd hR (not_closedRight_of_strictLeft _ (hst.f_strictLeft hz))

/-- For `q ≥ 2`, `f + q·w` is strictly right of `h_n` (it avoids `h_n` by H3, and its south
tail is east of the tail of `f + w`). -/
theorem OrdinaryState.fq_strictRight {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) {q : ℕ} (hq : 2 ≤ q) {z : ℤ} (hz : z ≤ 0) :
    (h.sideCut hst).StrictRight (f z + shiftPt P i j q) := by
  have hv := h.vector_east
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hcut := hst.shape.cutoff_nonpos
  set σ := h.sideCut hst
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hoff : ∀ z, z ≤ 0 → ¬σ.OnCut (f z + shiftPt P i j q) := by
    intro z hz hs
    have sep1 := (hst.sep (q - 1) (by omega)).1
    have sep2 := (hst.sep (q - 1) (by omega)).2 z hz
    have sep3 := (hst.sep q (by omega)).2 z hz
    rcases h.sideCut_onCut hst hs with ⟨z', hz', e⟩ | ⟨t', h1, h2, e⟩ | ⟨t', h1, h2, e⟩ |
        ⟨r, hr, e⟩
    · rw [hsplit, ← add_assoc] at e
      exact sep1 z z' hz hz' (add_right_cancel e)
    · rw [hsplit, ← add_assoc] at e
      exact sep2 (add_right_cancel e ▸ h.onCut_embPt (by omega) (by omega))
    · exact sep3 (e ▸ h.onCut_embPt (by omega) (by omega))
    · exact sep3 (e ▸ ⟨_, rfl⟩)
  have hX0 : σ.X0 = (f a).1 + 4 * (pathPos P j 0 - pathPos P i 0) := by
    unfold TwoEndedCut.X0
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]
    simp [shiftPt]
  have htail : ∀ r : ℕ, σ.StrictRight (f (a - r) + shiftPt P i j q) := by
    intro r
    refine south_strictRight σ rfl rfl ?_ ?_
    · rw [hX0, hst.shape.tail_pt]
      simp only [Prod.fst_add, shiftPt]
      have : (pathPos P j 0 - pathPos P i 0) ≤ (q : ℤ) * (pathPos P j 0 - pathPos P i 0) := by
        have : (1 : ℤ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        nlinarith
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j q).1, (f (a - r) + shiftPt P i j q).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j q := by
        rw [hst.shape.tail_pt r, hst.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hoff _ (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j q)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j q) := by
      intro r hr
      apply unitStep_add
      have := hst.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := σ.pointParity_walk (fun r => f (a + r) + shiftPt P i j q) n hstep
      (fun r hr => hoff _ (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hoff z hz, by rw [hpar]; exact h0.2⟩

/-- The translate `E[P_{a..m}] + q·w` as a set of micro points `τ ∈ [4a, 4m]`. -/
def Confined (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) (b : ℕ) (q : ℕ) :
    Prop :=
  ∀ τ, 4 * b ≤ τ → τ ≤ 4 * m → (h.sideCut hst).ClosedRight (embPt P τ + shiftPt P i j q)

/-- **Row 36f, contact step.**  Under confinement of the translate `q − 1`, a point
`τ ∈ (4a, 4m]` of `E[P_{a..m}] + q·w` (`q ≥ 2`) on `h_n` forces the exit half-edge geometry
`P_a + q·w = P_k`, `P_{a+1} + q·w = P_{k+1}` and `τ ≤ 4a + 2`. -/
theorem OrdinaryState.contact_step {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ} (hext : ExtremalContact P i j k u m b t m')
    {q : ℕ} (hq : 2 ≤ q) (hprev : Confined h hst b (q - 1)) {τ : ℕ} (h1 : 4 * b < τ)
    (h2 : τ ≤ 4 * m) (hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)) :
    (pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P k ∧
      pathPos P (b + 1) + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (k + 1)) ∧
      τ ≤ 4 * b + 2 := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hbm := hext.cand.2.1
  -- maximality: no contact `(b', q')` with `b' > b`
  have hmax : ∀ b' q' c : ℕ, b < b' → b' ≤ m → 1 ≤ q' → i + 1 ≤ c → c ≤ k →
      pathPos P b' + (q' : ℤ) • (pathPos P j - pathPos P i) = pathPos P c → False := by
    intro b' q' c hb' hb'm hq' hc1 hc2 e
    rcases hext.max b' q' c ⟨by omega, hb'm, hq', hc1, hc2, e⟩ with h | ⟨h, -⟩ <;> omega
  have hsplit : shiftPt P i j q = shiftPt P i j ((q - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  have hlen : 4 * m < 4 * (P.nodes.length - 1) := by omega
  -- a point of the translate `q − 1` equal to `P_m = P_v` gives a contact `(τ/4, q − 1)`
  have hPm : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = scale4Position (pathPos P m) →
      False := by
    intro e
    have hτ : τ % 4 = 0 := by
      have e' : embPt P τ = scale4Position (pathPos P m) - shiftPt P i j ((q - 1 : ℕ) : ℤ) := by
        rw [← e]; simp
      refine embPt_tile_index P (by omega) ?_ e'
      simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
      exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _ _⟩
    have eb : embPt P τ = scale4Position (pathPos P (τ / 4)) := by
      rw [← embPt_tile P (by omega)]; congr 1; omega
    rw [eb] at e
    exact hmax (τ / 4) (q - 1) m (by omega) (by omega) (by omega) (by omega) (by omega)
      (transEq_of_scale4 P i j _ _ _ e)
  rcases h.sideCut_onCut hst hon with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
      ⟨r, hr, e⟩
  · -- on `f + w`: the translate `q − 1` meets `f`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    have hR := hprev τ (by omega) h2
    rw [e'] at hR
    obtain ⟨rfl, hvm⟩ := hst.f_closedRight hm hz hR
    rw [hst.shape.endpoint] at e'
    exact (hPm e').elim
  · -- on `E[P_{u..m}] + w`: the translate `q − 1` meets `E[P_{u..m}]`
    rw [hsplit, ← add_assoc] at e
    have e' := add_right_cancel e
    have hR := hprev τ (by omega) h2
    rw [e'] at hR
    have ht' := ((h.side_facts hm hst).2 t' (by omega) (by omega)).mp hR
    have : t' = 4 * m := by omega
    rw [this, embPt_tile P (by omega)] at e'
    exact (hPm e').elim
  · -- on `E[P_{v..k}] ∪ [P_k, l^k(0)]`: shared tile or shared bond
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
      exact (hmax (τ / 4) q (t' / 4) (by omega) (by omega) (by omega) (by omega) (by omega)
        (transEq_of_scale4 P i j _ _ _ e)).elim
    · by_cases ht' : t' % 4 = 0
      · exfalso
        have ec : embPt P t' = scale4Position (pathPos P (t' / 4)) := by
          rw [← embPt_tile P (by omega)]; congr 1; omega
        rw [ec] at e
        have e' : embPt P τ = scale4Position (pathPos P (t' / 4)) - shiftPt P i j q := by
          rw [← e]; simp
        refine hτ (embPt_tile_index P (by omega) ?_ e')
        simp only [scale4Position, shiftPt, Prod.fst_sub, Prod.snd_sub]
        exact ⟨by rw [← mul_sub]; exact dvd_mul_right _ _, by rw [← mul_sub]; exact dvd_mul_right _
                                                                _⟩
      · have eτ : τ = 4 * (τ / 4) + τ % 4 := (Nat.div_add_mod τ 4).symm
        have et : t' = 4 * (t' / 4) + t' % 4 := (Nat.div_add_mod t' 4).symm
        rw [eτ, et] at e
        rcases embPt_overlap P i j q (b := τ / 4) (c := t' / 4) (by omega) (by omega)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e with ⟨e1, e2, hl⟩ | ⟨e1, e2, hl⟩
        · by_cases hbb : τ / 4 = b
          · by_cases hck : t' / 4 = k
            · rw [hbb, hck] at e1 e2
              exact ⟨⟨e1, e2⟩, by omega⟩
            · exact (hmax (b + 1) q (t' / 4 + 1) (by omega) (by omega) (by omega) (by omega)
                (by omega) (hbb ▸ e2)).elim
          · exact (hmax (τ / 4) q (t' / 4) (by omega) (by omega) (by omega) (by omega)
              (by omega) e1).elim
        · exact (hmax (τ / 4 + 1) q (t' / 4) (by omega) (by omega) (by omega) (by omega)
            (by omega) e2).elim
  · -- on `l^k`: the translate `q − 1` meets `l^k + P_jP_i` above its base (Claim 3.4)
    rw [hsplit, ← add_assoc] at e
    have hR := (h.side_facts hm hst).1 _ (hprev τ (by omega) h2)
    have hray : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) = shieldRayPt P i j k r := by
      have e2 : embPt P τ + shiftPt P i j ((q - 1 : ℕ) : ℤ) =
          h.cut.cutPt (h.cut.m + r) - shiftPt P i j 1 := by rw [← e]; simp
      rw [e2, h.cut.cutPt_ray1 (by omega)]
      have hc : h.cut.d1.coefficient = 1 := rfl
      have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by
        rw [← h.cut_end, embPt_bond P hk (by norm_num : (2 : ℕ) ≤ 4)]
        simp only [glueMid, scale4Midpoint]
        rcases segPt_cases (pathPos_adjacent P hk) with ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ |
            ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ <;> rw [eq] <;> refine Prod.ext ?_ ?_ <;> dsimp only <;>
          push_cast <;> omega
      have hX := congrArg Prod.fst hend
      have hY := congrArg Prod.snd hend
      simp only at hX hY
      rw [hc]
      refine Prod.ext ?_ ?_ <;>
        simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, hX, hY] <;> push_cast <;> ring
    rw [hray] at hR
    exact absurd hR (not_closedRight_of_strictLeft _ ((h.claim34 r).2.2 hr))

end Confine

theorem scale4_of_transEq {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (i j b c : ℕ) (q : ℤ) (e : pathPos P b + q • (pathPos P j - pathPos P i) = pathPos P c) :
    scale4Position (pathPos P b) + shiftPt P i j q = scale4Position (pathPos P c) := by
  obtain ⟨e0, e1⟩ := (transEq_iff P i j b c q).mp e
  refine Prod.ext ?_ ?_ <;> simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] <;>
    linarith

section Confine2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Micro points `t ∈ [4v, 4k + 2]` of `E[P]` are on `h_n`. -/
theorem IsShield.sideCut_onCut_E (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {t : ℕ} (h1 : 4 * v ≤ t) (h2 : t ≤ 4 * k + 2) : (h.sideCut hst).OnCut (embPt P t) := by
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  refine ⟨((((-a).toNat + 4 * (m - u) + (t - 4 * v)) : ℕ) : ℤ), ?_⟩
  rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R3 hst (by omega)]
  congr 1
  omega

/-- **Row 36f — confinement for all `q ≥ 1`** (I6, mrw. 2114–2225; repaired scope F2 §1.2:
`q = 1` included, exit half-edge case (e) included).  For the extremal contact `(b, t, m')` of
an ordinary state, every translate `E[P_{b..m}] + q·P_iP_j`, `q ≥ 1`, lies in `H_n`. -/
theorem IsShield.confinement (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (hext : ExtremalContact P i j k u m b t m') : ∀ q : ℕ, 1 ≤ q → Confined h hst b q := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hub := hext.cand.1
  have hbm := hext.cand.2.1
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq τ h1 h2
    rcases eq_or_lt_of_le hq with rfl | hq2
    · -- `q = 1`: the translate is part of `h_n`
      left
      refine ⟨((((-a).toNat + (4 * m - τ)) : ℕ) : ℤ), ?_⟩
      rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R2 hst (by omega) (by omega)]
      simp only [Nat.cast_one]
      congr 2
      omega
    · have hprev : Confined h hst b (q - 1) := ih (q - 1) (by omega) (by omega)
      by_cases hon : (h.sideCut hst).OnCut (embPt P τ + shiftPt P i j q)
      · exact Or.inl hon
      · -- every later point of the translate is off `h_n`
        have hoff : ∀ τ', τ ≤ τ' → τ' ≤ 4 * m →
            ¬(h.sideCut hst).OnCut (embPt P τ' + shiftPt P i j q) := by
          intro τ' h1' h2' hon'
          rcases eq_or_lt_of_le (show 4 * b ≤ τ' by omega) with heq | hlt
          · exact hon (by rw [show τ = τ' by omega]; exact hon')
          · obtain ⟨⟨eA, eB⟩, hτ'⟩ := hst.contact_step hm hext (by omega) hprev hlt h2' hon'
            apply hon
            obtain ⟨eA0, eA1⟩ := (transEq_iff P i j _ _ _).mp eA
            obtain ⟨eB0, eB1⟩ := (transEq_iff P i j _ _ _).mp eB
            have e : embPt P τ + shiftPt P i j q = embPt P (4 * k + (τ - 4 * b)) := by
              rw [show τ = 4 * b + (τ - 4 * b) by omega, embPt_bond P (by omega) (by omega),
                embPt_bond P hk (by omega), show 4 * b + (τ - 4 * b) - 4 * b = τ - 4 * b by omega]
              refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
              · rw [← eA0, ← eB0]; ring
              · rw [← eA1, ← eB1]; ring
            rw [e]
            exact h.sideCut_onCut_E hst (by omega) (by omega)
        -- walk from `P_m + q·w = f 0 + q·w` back to `τ`
        have hstep : ∀ r < 4 * m - τ, UnitStep (embPt P (4 * m - r) + shiftPt P i j q)
            (embPt P (4 * m - (r + 1)) + shiftPt P i j q) := by
          intro r hr
          apply unitStep_add
          rw [show 4 * m - r = 4 * m - (r + 1) + 1 by omega]
          exact (embPt_step P (by omega)).symm
        have hpar := (h.sideCut hst).pointParity_walk
          (fun r => embPt P (4 * m - r) + shiftPt P i j q) (4 * m - τ) hstep
          (fun r hr => hoff _ (by omega) (by omega)) (4 * m - τ) le_rfl
        simp only [Nat.sub_zero] at hpar
        rw [show 4 * m - (4 * m - τ) = τ by omega, ← hst.f0] at hpar
        refine Or.inr ⟨hon, ?_⟩
        rw [hpar]
        exact (hst.fq_strictRight (by omega) le_rfl).2

/-- **Row 36g — monotonicity** (I7, mrw. 2222–2225; F2 §1.3).  `P_{m'} = P_b + t·w ∈ H_n`
(row 36f), and `H_n ∩ E[P_{i+1..k}] = E[P_{v..k}]` (row 36d), so `m ≤ v ≤ m'`. -/
theorem IsShield.next_index_monotone (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {b t m' : ℕ}
    (hext : ExtremalContact P i j k u m b t m') : m ≤ v ∧ v ≤ m' := by
  have hk := h.lt_len
  obtain ⟨hub, hbm, ht, hm1, hm2, e⟩ := hext.cand
  have hR := h.confinement hm hst hext t ht (4 * b) le_rfl (by omega)
  rw [embPt_tile P (by have := hst.contact.mv; have := hst.contact.hi; omega),
    scale4_of_transEq P i j b m' t e, ← embPt_tile P (by omega)] at hR
  have := ((h.side_facts hm hst).2 (4 * m') (by omega) (by omega)).mp hR
  exact ⟨hst.contact.mv, by omega⟩

end Confine2

end MRW20
end Tile
