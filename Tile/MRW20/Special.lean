/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.CaseB
import Tile.MRW20.CaseA

/-!
# MRW20 Lemma 3.1, the special case pumps (row 36c)

MRW20 PLAN v10 §2 row **36c** (I3, mrw. 1942–1974; S24 curve, SC-H4′, typed seam B7;
D1 second party, F r02 §G.3).  A special state (`SpecialState`: H1–H3, `P_u + w = P_k` typed,
`P_{u+1} + w = P_{k+1}`, `E[P_{u..m}] + w` meets `c` and `g` only on `[P_k, l^k(0)]`) gives a pump
between `u` and `k` with vector `w = P_iP_j` (`IsShield.special_pumps`).

The curve `ρ = concat(f, E[P_{u+1..m}]^←, [P_{u+1}, l^k(0) − w], l^k − w)` (mrw. 1948) is the
`TwoEndedCut` `IsShield.rhoCut` (south tail the tail of `f`, core `f` then `E[P]` from `4m` down to
`4u + 2 = l^k(0) − w`, north tail `l^k − w`).  With `R_t` the closed right side of `ρ + t·w`:
* `ρ ∩ (ρ + w) = ∅` and `ρ + w` is strictly right of `ρ`, so `R_1 ⊆ R_0` (G1.11) and by
  translation (G1.15) `R_{t+1} ⊆ R_t`;
* `ρ + w` lies in `C` and meets `c` only on `l^k` (from `l^k(0)` on), so `R_1 ⊆ C` and every tile
  of `P_{i+1..k}`, and every tile of `σ ∪ P_{0..i}`, is outside `R_1` (G1.11, Claim 3.3);
* `P_{u+1..k}` lies in `R_0` (on `ρ`, or reached from `l^k(0)` along `c` without meeting `ρ`).
Hence the copies `P_{u+1..k} + t·w` (`t ≥ 1`) lie in `R_t ⊆ R_1`, are pairwise disjoint, avoid the
seed and `P_{0..u}`, and the typed seam gives the pump certificate B3.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## Basic facts of a special state -/

section Basic

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The bond `P_uP_{u+1}` translated by `w` is the bond `P_kP_{k+1}`. -/
theorem SpecialState.bond {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) {l : ℕ}
    (hl : l ≤ 4) : embPt P (4 * u + l) + shiftPt P i j 1 = embPt P (4 * k + l) := by
  have hk := h.lt_len
  have huk : u + 1 < P.nodes.length := by have := hsp.um; have := hsp.m_le_k; omega
  have eA0 := congrFun hsp.shift_k 0
  have eA1 := congrFun hsp.shift_k 1
  have eB0 := congrFun hsp.shift_k1 0
  have eB1 := congrFun hsp.shift_k1 1
  simp only [Pi.sub_apply] at eA0 eA1 eB0 eB1
  have h1 : pathPos P k 0 = pathPos P u 0 + (pathPos P j 0 - pathPos P i 0) := by linarith
  have h2 : pathPos P k 1 = pathPos P u 1 + (pathPos P j 1 - pathPos P i 1) := by linarith
  have h3 : pathPos P (k + 1) 0 = pathPos P (u + 1) 0 + (pathPos P j 0 - pathPos P i 0) := by
    linarith
  have h4 : pathPos P (k + 1) 1 = pathPos P (u + 1) 1 + (pathPos P j 1 - pathPos P i 1) := by
    linarith
  rw [embPt_bond P huk hl, embPt_bond P hk hl]
  refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
  · rw [h1, h3]; ring
  · rw [h2, h4]; ring

theorem SpecialState.f0 {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    f 0 = embPt P (4 * m) := by
  have := hsp.m_le_k
  have := h.lt_len
  rw [hsp.shape.endpoint, embPt_tile P (by omega)]

theorem SpecialState.sep1 {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) {z : ℤ}
    (hz : z ≤ 0) : ¬h.cut.OnCut (f z + shiftPt P i j 1) := by
  have := (hsp.sep 1 le_rfl).2 z hz
  rwa [Nat.cast_one] at this

/-- B5 vacuous (F2 §3): `u < m`. -/
theorem SpecialState.u_lt_m {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) : u <
    m := by
  rcases eq_or_lt_of_le hsp.um with heq | hlt
  · exfalso
    have hk := h.lt_len
    have hmk := hsp.m_le_k
    have hlo := hsp.lo
    have hb := hsp.bond (l := 0) (by norm_num)
    simp only [Nat.add_zero] at hb
    apply hsp.sep1 le_rfl
    rw [hsp.f0, ← heq, hb]
    exact h.onCut_embPt (by omega) (by omega)
  · exact hlt

/-- `l^k(0) − w = embPt (4u + 2)` is the base of the translated ray `l^k + P_jP_i`. -/
theorem SpecialState.base_eq {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    embPt P (4 * u + 2) = shieldRayPt P i j k 0 := by
  have hk := h.lt_len
  have e := hsp.bond (l := 2) (by norm_num)
  rw [embPt_glueMid P hk] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [shiftPt, Prod.fst_add, Prod.snd_add] at e1 e2
  refine Prod.ext ?_ ?_ <;> simp only [shieldRayPt, shieldBase, Prod.fst_add, Prod.snd_add] <;>
    push_cast <;> linarith

/-- The translate of a point `shieldRayPt r` of `l^k + P_jP_i` is the point `r` of `l^k`. -/
theorem IsShield.shieldRayPt_add (h : IsShield S P i j k) (r : ℕ) :
    shieldRayPt P i j k r + shiftPt P i j 1 = h.cut.cutPt (h.cut.m + r) := by
  have hk := h.lt_len
  rw [h.cut.cutPt_ray1' r]
  have hc : h.cut.d1.coefficient = 1 := rfl
  have hend : (h.cut.X1, h.cut.y1) = glueMid P k := by rw [← h.cut_end, embPt_glueMid P hk]
  have hX := congrArg Prod.fst hend
  have hY := congrArg Prod.snd hend
  simp only at hX hY
  rw [hc]
  refine Prod.ext ?_ ?_ <;>
    simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_add, Prod.snd_add, hX, hY] <;>
    push_cast <;> ring

/-- SC-H4′: a point of `E[P_{u..m}] + w` after `l^k(0)` is off `c`. -/
theorem SpecialState.E_off_cut {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f)
    {τ : ℕ} (h1 : 4 * u + 2 < τ) (h2 : τ ≤ 4 * m) :
    ¬h.cut.OnCut (embPt P τ + shiftPt P i j 1) := by
  intro hon
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  obtain ⟨t', ht1, ht2, et⟩ := hsp.cut_half _ ⟨τ, by omega, h2, rfl⟩ hon
  rw [show t' = 4 * k + (t' - 4 * k) by omega, ← hsp.bond (by omega)] at et
  have := embPt_inj P (by omega) (by omega) (add_right_cancel et)
  omega

/-- SC-H4′ for `g`: `f` meets `E[P_{u..m}] + w` nowhere from `l^k(0)` on. -/
theorem SpecialState.f_ne_E {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) {z : ℤ}
    (hz : z ≤ 0) {τ : ℕ} (h1 : 4 * u + 2 ≤ τ) (h2 : τ ≤ 4 * m)
    (e : f z = embPt P τ + shiftPt P i j 1) : False := by
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  have hlo := hsp.lo
  obtain ⟨t', ht1, ht2, et⟩ := hsp.bdry_half _ ⟨τ, by omega, h2, rfl⟩ (Or.inl ⟨z, hz, e⟩)
  have et' := et
  rw [show t' = 4 * k + (t' - 4 * k) by omega, ← hsp.bond (by omega)] at et'
  have := embPt_inj P (by omega) (by omega) (add_right_cancel et')
  have hon : h.cut.OnCut (f z) := by rw [e, ← et]; exact h.onCut_embPt (by omega) (by omega)
  have hz0 := (hsp.inC z hz).2.mp hon
  rw [hz0, hsp.f0, ← et] at e
  have := embPt_inj P (by omega) (by omega) e
  omega

/-- `f + w` is strictly right of `c` (H2, H3; as `OrdinaryState.fw_strictRight`). -/
theorem SpecialState.fw_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {z : ℤ} (hz : z ≤ 0) :
    h.cut.StrictRight (f z + shiftPt P i j 1) := by
  have hv := h.vector_east
  have heast := hm.eligible.east
  have hcut := hsp.shape.cutoff_nonpos
  have htail : ∀ r : ℕ, h.cut.StrictRight (f (a - r) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight h.cut rfl rfl ?_ ?_
    · rw [h.cut_X0, hsp.shape.tail_pt r]
      simp only [Prod.fst_add]
      rw [hsp.shape.fa_fst]
      have : 0 ≤ (s : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
        mul_nonneg (by positivity) (by omega)
      simp only [shiftPt]
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j 1).1, (f (a - r) + shiftPt P i j 1).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [hsp.shape.tail_pt r, hsp.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hsp.sep1 (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j 1)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      have := hsp.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := h.cut.pointParity_walk (fun r => f (a + r) + shiftPt P i j 1) n hstep
      (fun r hr => hsp.sep1 (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hsp.sep1 hz, by rw [hpar]; exact h0.2⟩

/-- `E[P_{u..m}] + w` after `l^k(0)` is strictly right of `c`. -/
theorem SpecialState.E_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {τ : ℕ} (h1 : 4 * u + 2 < τ) (h2 : τ ≤ 4 * m) :
    h.cut.StrictRight (embPt P τ + shiftPt P i j 1) := by
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  have hstep : ∀ r < 4 * m - τ, UnitStep (embPt P (4 * m - r) + shiftPt P i j 1)
      (embPt P (4 * m - (r + 1)) + shiftPt P i j 1) := by
    intro r hr
    apply unitStep_add
    rw [show 4 * m - r = 4 * m - (r + 1) + 1 by omega]
    exact (embPt_step P (by omega)).symm
  have hpar := h.cut.pointParity_walk (fun r => embPt P (4 * m - r) + shiftPt P i j 1)
    (4 * m - τ) hstep (fun r hr => hsp.E_off_cut (by omega) (by omega)) (4 * m - τ) le_rfl
  simp only [Nat.sub_zero] at hpar
  rw [show 4 * m - (4 * m - τ) = τ by omega, ← hsp.f0] at hpar
  exact ⟨hsp.E_off_cut h1 h2, by rw [hpar]; exact (hsp.fw_strictRight hm le_rfl).2⟩

end Basic

/-! ## The curve `ρ` -/

section Rho

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 36c data.** The core of `ρ`: `f` from the cutoff to `f 0 = P_m`, then `E[P]` backwards
from `4m` to `4u + 2`. -/
def rhoFn (P : TypedPath 2 law) (m : ℕ) (a : ℤ) (f : ℤ → Point) (n : ℕ) : Point :=
  if n ≤ (-a).toNat then f (a + n) else embPt P (4 * m - (n - (-a).toNat))

/-- **Row 36c data.** The core length of `ρ`. -/
def rhoLen (u m : ℕ) (a : ℤ) : ℕ := (-a).toNat + (4 * m - (4 * u + 2))

end Rho

section RhoState

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem SpecialState.toNat_cutoff {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    (((-a).toNat : ℕ) : ℤ) = -a :=
  Int.toNat_of_nonneg (by have := hsp.shape.cutoff_nonpos; omega)

theorem rhoFn_R1 {n : ℕ} (hn : n ≤ (-a).toNat) : rhoFn P m a f n = f (a + n) := by
  unfold rhoFn; rw [if_pos hn]

theorem SpecialState.rhoFn_R2 {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f)
    {n : ℕ} (hn : (-a).toNat ≤ n) : rhoFn P m a f n = embPt P (4 * m - (n - (-a).toNat)) := by
  unfold rhoFn
  by_cases hA : n ≤ (-a).toNat
  · rw [if_pos hA]
    have ha := hsp.toNat_cutoff
    rw [show a + (n : ℤ) = 0 by omega, hsp.f0, show n - (-a).toNat = 0 by omega, Nat.sub_zero]
  · rw [if_neg hA]

theorem SpecialState.rho_step {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ n < rhoLen u m a, UnitStep (rhoFn P m a f n) (rhoFn P m a f (n + 1)) := by
  intro n hn
  unfold rhoLen at hn
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  have ha := hsp.toNat_cutoff
  rcases lt_or_ge n (-a).toNat with h1 | h1
  · rw [rhoFn_R1 h1.le, rhoFn_R1 h1]
    have := hsp.shape.step (a + n) (by omega)
    rwa [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
  · rw [hsp.rhoFn_R2 h1, hsp.rhoFn_R2 (by omega),
      show 4 * m - (n - (-a).toNat) = 4 * m - (n + 1 - (-a).toNat) + 1 by omega]
    exact (embPt_step P (by omega)).symm

theorem SpecialState.rho_inj {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ s' t', s' ≤ rhoLen u m a → t' ≤ rhoLen u m a →
      rhoFn P m a f s' = rhoFn P m a f t' → s' = t' := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  have key : ∀ s' t', s' < t' → t' ≤ rhoLen u m a → rhoFn P m a f s' ≠ rhoFn P m a f t' := by
    intro s' t' hst' ht' e
    unfold rhoLen at ht'
    rcases le_or_gt s' (-a).toNat with hs1 | hs1
    · rw [rhoFn_R1 hs1] at e
      rcases le_or_gt t' (-a).toNat with ht1 | ht1
      · rw [rhoFn_R1 ht1] at e
        have := hsp.shape.simple _ _ (by omega) (by omega) e
        omega
      · rw [hsp.rhoFn_R2 ht1.le] at e
        have hon : h.cut.OnCut (f (a + s')) := by
          rw [e]; exact h.onCut_embPt (by omega) (by omega)
        have hz := (hsp.inC _ (by omega)).2.mp hon
        rw [hz, hsp.f0] at e
        have := embPt_inj P (by omega) (by omega) e
        omega
    · rw [hsp.rhoFn_R2 hs1.le, hsp.rhoFn_R2 (by omega)] at e
      have := embPt_inj P (by omega) (by omega) e
      omega
  intro s' t' hs ht e
  rcases lt_trichotomy s' t' with hlt | heq | hgt
  · exact absurd e (key _ _ hlt ht)
  · exact heq
  · exact absurd e.symm (key _ _ hgt hs)

theorem SpecialState.rho_end {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    rhoFn P m a f (rhoLen u m a) = shieldRayPt P i j k 0 := by
  have hum := hsp.u_lt_m
  rw [hsp.rhoFn_R2 (by unfold rhoLen; omega), ← hsp.base_eq]
  congr 1
  unfold rhoLen
  omega

theorem SpecialState.rho_start_clear {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ n ≤ rhoLen u m a, (rhoFn P m a f n).1 = (rhoFn P m a f 0).1 →
      (rhoFn P m a f 0).2 ≤ (rhoFn P m a f n).2 := by
  intro n hn hx
  unfold rhoLen at hn
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  have hcut := hsp.shape.cutoff_nonpos
  by_contra hy
  push_neg at hy
  have h0 : rhoFn P m a f 0 = f a := by rw [rhoFn_R1 (Nat.zero_le _)]; simp
  set r : ℕ := ((rhoFn P m a f 0).2 - (rhoFn P m a f n).2).toNat with hr
  have hr1 : 1 ≤ r := by omega
  have hpt : rhoFn P m a f n = f (a - r) := by
    rw [hsp.shape.tail_pt r]
    refine Prod.ext ?_ ?_
    · rw [hx, h0]
    · rw [h0] at hr hy
      simp only at hr hy ⊢
      omega
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [rhoFn_R1 h1] at hpt
    have := hsp.shape.simple _ _ (by omega) (by omega) hpt
    omega
  · rw [hsp.rhoFn_R2 h1.le] at hpt
    have hon : h.cut.OnCut (f (a - r)) := by
      rw [← hpt]; exact h.onCut_embPt (by omega) (by omega)
    have := (hsp.inC _ (by omega)).2.mp hon
    omega

theorem SpecialState.rho_end_clear {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ n ≤ rhoLen u m a, (rhoFn P m a f n).1 = (rhoFn P m a f (rhoLen u m a)).1 →
      (rhoFn P m a f n).2 ≤ (rhoFn P m a f (rhoLen u m a)).2 := by
  intro n hn hx
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  rw [hsp.rho_end] at hx ⊢
  by_contra hy
  push_neg at hy
  set r : ℕ := ((rhoFn P m a f n).2 - (shieldRayPt P i j k 0).2).toNat with hr
  have hr1 : 1 ≤ r := by omega
  have hpt : rhoFn P m a f n = shieldRayPt P i j k r := by
    refine Prod.ext ?_ ?_
    · rw [hx]; rfl
    · simp only [shieldRayPt] at hr hy ⊢
      push_cast at hr hy ⊢
      omega
  have hL := (h.claim34 r).2.2 hr1
  rw [← hpt] at hL
  unfold rhoLen at hn
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [rhoFn_R1 h1] at hL
    exact not_closedRight_of_strictLeft _ hL ((hsp.inC _ (by omega)).1)
  · rw [hsp.rhoFn_R2 h1.le] at hL
    exact hL.1 (h.onCut_embPt (by omega) (by omega))

/-- **Row 36c — the curve `ρ`** (mrw. 1948; S24) as a `TwoEndedCut`: south tail the tail of `f`,
north tail `l^k + P_jP_i`. -/
def IsShield.rhoCut (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) : TwoEndedCut where
  core := microPathOfFn (rhoFn P m a f) (rhoLen u m a) hsp.rho_step hsp.rho_inj
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn
    rw [microPathOfFn_pt hn, microPathOfFn_pt (Nat.zero_le _)] at hx ⊢
    have := hsp.rho_start_clear n hn hx
    have hc : AxisSign.negative.coefficient = -1 := rfl
    rw [hc]; linarith
  end_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn hx ⊢
    rw [microPathOfFn_pt hn, microPathOfFn_pt le_rfl] at hx ⊢
    have := hsp.rho_end_clear n hn hx
    have hc : AxisSign.positive.coefficient = 1 := rfl
    rw [hc]; linarith
  nondegenerate := fun _ => by decide

theorem IsShield.rhoCut_m (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) :
    (h.rhoCut hsp).m = rhoLen u m a :=
  microPathOfFn_len (hstep := hsp.rho_step) (hinj := hsp.rho_inj)

theorem IsShield.rhoCut_pt (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) {n : ℕ}
    (hn : n ≤ rhoLen u m a) : (h.rhoCut hsp).core.pt n = rhoFn P m a f n :=
  microPathOfFn_pt (hstep := hsp.rho_step) (hinj := hsp.rho_inj) hn

theorem IsShield.rhoCut_cutPt_core (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    {n : ℕ} (hn : n ≤ rhoLen u m a) : (h.rhoCut hsp).cutPt n = rhoFn P m a f n := by
  rw [(h.rhoCut hsp).cutPt_core (by positivity) (by rw [h.rhoCut_m]; exact_mod_cast hn),
    Int.toNat_natCast, h.rhoCut_pt hsp hn]

theorem IsShield.rhoCut_cutPt_neg (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    (r : ℕ) : (h.rhoCut hsp).cutPt (-(r : ℤ)) = f (a - r) := by
  rw [(h.rhoCut hsp).cutPt_ray0 (by omega), hsp.shape.tail_pt r]
  have h0 : (h.rhoCut hsp).core.pt 0 = f a := by
    rw [h.rhoCut_pt hsp (Nat.zero_le _), rhoFn_R1 (Nat.zero_le _)]; simp
  unfold TwoEndedCut.X0 TwoEndedCut.y0
  rw [h0]
  have hc : (h.rhoCut hsp).d0.coefficient = -1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  simp only [neg_neg]; ring

theorem IsShield.rhoCut_cutPt_end (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    (r : ℕ) : (h.rhoCut hsp).cutPt ((rhoLen u m a : ℤ) + r) = shieldRayPt P i j k r := by
  rw [← h.rhoCut_m hsp, (h.rhoCut hsp).cutPt_ray1' r]
  have hL : (h.rhoCut hsp).core.pt (h.rhoCut hsp).m = shieldRayPt P i j k 0 := by
    rw [h.rhoCut_m, h.rhoCut_pt hsp le_rfl, hsp.rho_end]
  unfold TwoEndedCut.X1 TwoEndedCut.y1
  rw [hL]
  have hc : (h.rhoCut hsp).d1.coefficient = 1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  simp only [shieldRayPt]; push_cast; ring

/-- Points of `ρ`: `f`, `E[P]` on `[4u + 2, 4m]`, or `l^k + P_jP_i` above its base. -/
theorem IsShield.rhoCut_onCut (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f)
    {x : Point} (hx : (h.rhoCut hsp).OnCut x) :
    (∃ z : ℤ, z ≤ 0 ∧ x = f z) ∨ (∃ τ, 4 * u + 2 ≤ τ ∧ τ ≤ 4 * m ∧ x = embPt P τ) ∨
      (∃ r : ℕ, 1 ≤ r ∧ x = shieldRayPt P i j k r) := by
  obtain ⟨t, rfl⟩ := hx
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
    exact Or.inl ⟨a - r, by have := hsp.shape.cutoff_nonpos; omega, h.rhoCut_cutPt_neg hsp r⟩
  rcases le_or_gt t (rhoLen u m a) with hL | hL
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hn : n ≤ rhoLen u m a := by exact_mod_cast hL
    rw [h.rhoCut_cutPt_core hsp hn]
    unfold rhoLen at hn
    rcases le_or_gt n (-a).toNat with h1 | h1
    · exact Or.inl ⟨a + n, by omega, rhoFn_R1 h1⟩
    · exact Or.inr (Or.inl ⟨_, by omega, by omega, hsp.rhoFn_R2 h1.le⟩)
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (rhoLen u m a : ℤ) + r :=
      ⟨(t - rhoLen u m a).toNat, by omega⟩
    exact Or.inr (Or.inr ⟨r, by omega, h.rhoCut_cutPt_end hsp r⟩)

end RhoState

/-! ## Regions -/

section Regions

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The scale-four position of `P_iP_j`. -/
def wPos (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) : Position 2 :=
  fun d => 4 * (pathPos P j d - pathPos P i d)

theorem tau_wPos (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    MicroPath.tau (wPos P i j) = shiftPt P i j 1 :=
  Prod.ext (by simp [MicroPath.tau, wPos, shiftPt]) (by simp [MicroPath.tau, wPos, shiftPt])

/-- `ρ ∩ (ρ + w) = ∅`. -/
theorem SpecialState.rho_off_shift {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {y : Point} (hy : (h.rhoCut hsp).OnCut y)
    (hy' : (h.rhoCut hsp).OnCut (y + shiftPt P i j 1)) : False := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have hv := h.vector_east
  have hkc := h.mid_k_col
  have hX1 : h.cut.X1 = 2 * (pathPos P k 0 + pathPos P (k + 1) 0) := by
    rw [h.cut_X1]; rfl
  -- the points `shieldRayPt r` (`r ≥ 1`) are strictly left of `c`
  rcases h.rhoCut_onCut hsp hy with ⟨z, hz, rfl⟩ | ⟨τ, h1, h2, rfl⟩ | ⟨r, hr, rfl⟩ <;>
    rcases h.rhoCut_onCut hsp hy' with ⟨z', hz', e⟩ | ⟨τ', h1', h2', e⟩ | ⟨r', hr', e⟩
  · have := (hsp.sep 1 le_rfl).1 z z' hz hz'
    rw [Nat.cast_one] at this
    exact this e
  · exact hsp.sep1 hz (by rw [e]; exact h.onCut_embPt (by omega) (by omega))
  · have hL := (h.claim34 r').2.2 hr'
    rw [← e] at hL
    exact not_closedRight_of_strictLeft _ hL (Or.inr (hsp.fw_strictRight hm hz))
  · exact hsp.f_ne_E hz' h1 h2 e.symm
  · rcases eq_or_lt_of_le h1 with h1 | h1
    · rw [← h1, hsp.bond (by norm_num)] at e
      have := embPt_inj P (by omega) (by omega) e
      omega
    · exact hsp.E_off_cut h1 h2 (by rw [e]; exact h.onCut_embPt (by omega) (by omega))
  · have hL := (h.claim34 r').2.2 hr'
    rw [← e] at hL
    rcases eq_or_lt_of_le h1 with h1 | h1
    · rw [← h1, hsp.bond (by norm_num)] at hL
      exact hL.1 (h.onCut_embPt (by omega) (by omega))
    · exact not_closedRight_of_strictLeft _ hL (Or.inr (hsp.E_strictRight hm h1 h2))
  · rw [h.shieldRayPt_add] at e
    have hon : h.cut.OnCut (f z') := ⟨_, e⟩
    have hz0 := (hsp.inC z' hz').2.mp hon
    rw [hz0, hsp.shape.endpoint] at e
    have hx := congrArg Prod.fst e
    rw [h.cut.cutPt_ray1' r, hX1] at hx
    simp only [scale4Position] at hx
    omega
  · rw [h.shieldRayPt_add, ← h.cutPt_embPt (by omega) (by omega)] at e
    have := h.cut.cutPt_injective e
    rw [h.cut_m] at this
    omega
  · have hx := congrArg Prod.fst e
    simp only [shieldRayPt, shieldBase, shiftPt, Prod.fst_add] at hx
    omega

/-- `ρ + w` is strictly right of `ρ`. -/
theorem SpecialState.shift_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) (t : ℤ) :
    (h.rhoCut hsp).StrictRight ((h.rhoCut hsp).cutPt t + shiftPt P i j 1) := by
  have hv := h.vector_east
  set ρ := h.rhoCut hsp
  have hoff : ∀ t : ℤ, ¬ρ.OnCut (ρ.cutPt t + shiftPt P i j 1) :=
    fun t hon => hsp.rho_off_shift hm ⟨t, rfl⟩ hon
  have hX0 : ρ.X0 = (f a).1 := by
    unfold TwoEndedCut.X0
    rw [h.rhoCut_pt hsp (Nat.zero_le _), rhoFn_R1 (Nat.zero_le _)]; simp
  have htail : ∀ r : ℕ, ρ.StrictRight (ρ.cutPt (-(r : ℤ)) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight ρ rfl rfl ?_ ?_
    · rw [hX0, h.rhoCut_cutPt_neg hsp, hsp.shape.tail_pt r]
      simp only [Prod.fst_add, shiftPt]
      omega
    · intro r'
      have e : (((ρ.cutPt (-(r : ℤ)) + shiftPt P i j 1).1,
          (ρ.cutPt (-(r : ℤ)) + shiftPt P i j 1).2 - r') : Point) =
          ρ.cutPt (-((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [h.rhoCut_cutPt_neg hsp, h.rhoCut_cutPt_neg hsp, hsp.shape.tail_pt r,
          hsp.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hoff _
  rcases le_or_gt t 0 with ht | ht
  · have := htail (-t).toNat
    rwa [show -(((-t).toNat : ℕ) : ℤ) = t by omega] at this
  · set n : ℕ := t.toNat with hn
    have hstep : ∀ r < n, UnitStep (ρ.cutPt (r : ℤ) + shiftPt P i j 1)
        (ρ.cutPt ((r + 1 : ℕ) : ℤ) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      rw [show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by push_cast; ring]
      exact ρ.cutPt_unitStep _
    have hpar := ρ.pointParity_walk (fun r => ρ.cutPt (r : ℤ) + shiftPt P i j 1) n hstep
      (fun r hr => hoff _) n le_rfl
    simp only [Nat.cast_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, neg_zero] at h0
    rw [show ((n : ℕ) : ℤ) = t by omega] at hpar
    exact ⟨hoff t, by rw [hpar]; exact h0.2⟩

/-- A cell left of two south/north cuts. -/
theorem common_leftCell (κ σ : TwoEndedCut) (h0 : κ.d0 = .negative) (h1 : κ.d1 = .positive)
    (h0' : σ.d0 = .negative) (h1' : σ.d1 = .positive) :
    ∃ z : Cell, κ.LeftCell z ∧ σ.LeftCell z := by
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (∀ t ≤ κ.m, B ≤ (κ.core.pt t).1) ∧
      ∀ t ≤ σ.m, B ≤ (σ.core.pt t).1 := by
    refine ⟨-(∑ t ∈ Finset.range (κ.m + 1), |(κ.core.pt t).1| +
      ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1|), fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun t => |(κ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (σ.m + 1), |(σ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (κ.core.pt t).1
      linarith
    · have h1 := Finset.single_le_sum (f := fun t => |(σ.core.pt t).1|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
      have h2 : 0 ≤ ∑ t ∈ Finset.range (κ.m + 1), |(κ.core.pt t).1| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have h3 := neg_abs_le (σ.core.pt t).1
      linarith
  exact ⟨(B - 1, 0),
    (κ.g1_7.2.2.2.2.2.2.2 ⟨h0, h1⟩).1 _ (fun t ht => by have := hB.1 t ht; dsimp only; omega),
    (σ.g1_7.2.2.2.2.2.2.2 ⟨h0', h1'⟩).1 _ (fun t ht => by have := hB.2 t ht; dsimp only; omega)⟩

/-- The right-edge criterion: an edge with an endpoint strictly right of `κ`. -/
theorem rightEdge_of_strictRight (κ : TwoEndedCut) {e : UnitEdge} {p q : Point}
    (hpq : e.Traverses p q) (hq : κ.StrictRight q) : κ.RightEdge e := by
  obtain ⟨f1, f2, -⟩ := κ.flank_parity_of_offcut hpq hq.1
  exact Or.inr ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2,
    by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2⟩

/-- **Row 36c, nesting**: `R_1 ⊆ R_0` — a point whose `−w` translate is right of `ρ` is right
of `ρ`. -/
theorem SpecialState.rho_nest {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) {x : Point}
    (hx : (h.rhoCut hsp).ClosedRight (x - shiftPt P i j 1)) : (h.rhoCut hsp).ClosedRight x := by
  set ρ := h.rhoCut hsp
  set ρ₁ := ρ.translate (wPos P i j)
  have htr := ρ.g1_15_translate (wPos P i j)
  rw [tau_wPos] at htr
  have hcut : ∀ t : ℤ, ρ₁.cutPt t = ρ.cutPt t + shiftPt P i j 1 := by
    intro t; rw [ρ.cutPt_translate, tau_wPos]
  have hin : ρ.CurveInClosedRight ρ₁ := by
    rintro e ⟨t, he⟩
    rw [hcut, hcut] at he
    exact rightEdge_of_strictRight ρ he (hsp.shift_strictRight hm (t + 1))
  obtain ⟨z, hz1, hz2⟩ := common_leftCell ρ ρ₁ rfl rfl rfl rfl
  have nest := ρ.g1_11 ρ₁ (by show AxisSign.negative ≠ AxisSign.positive; decide)
    (by show AxisSign.negative ≠ AxisSign.positive; decide) hin z hz1 hz2
  apply nest.2.2.1
  have := (htr.2.2.2.2.2.2.2.2.2 (x - shiftPt P i j 1)).mpr hx
  rwa [sub_add_cancel] at this

/-- `ρ + w` lies in `C`, and its only points on `c` are `l^k` from `l^k(0)` on. -/
theorem SpecialState.shift_in_C {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    h.cut.CurveInClosedRight ((h.rhoCut hsp).translate (wPos P i j)) := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  set ρ := h.rhoCut hsp
  have hcut : ∀ t : ℤ, (ρ.translate (wPos P i j)).cutPt t = ρ.cutPt t + shiftPt P i j 1 := by
    intro t; rw [ρ.cutPt_translate, tau_wPos]
  rintro e ⟨t, he⟩
  rw [hcut, hcut] at he
  have hswap : e.Traverses (ρ.cutPt (t + 1) + shiftPt P i j 1) (ρ.cutPt t + shiftPt P i j 1) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  -- the strictly-right points: `f + w`, and `E + w` on `(4u + 2, 4m]`
  have hR : ∀ t : ℤ, t < (rhoLen u m a : ℤ) →
      h.cut.StrictRight (ρ.cutPt t + shiftPt P i j 1) := by
    intro t ht
    rcases le_or_gt t 0 with h0 | h0
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
      rw [h.rhoCut_cutPt_neg hsp]
      exact hsp.fw_strictRight hm (by have := hsp.shape.cutoff_nonpos; omega)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
      have hn : n < rhoLen u m a := by exact_mod_cast ht
      rw [h.rhoCut_cutPt_core hsp hn.le]
      unfold rhoLen at hn
      rcases le_or_gt n (-a).toNat with h1 | h1
      · rw [rhoFn_R1 h1]; exact hsp.fw_strictRight hm (by omega)
      · rw [hsp.rhoFn_R2 h1.le]; exact hsp.E_strictRight hm (by omega) (by omega)
  rcases lt_or_ge t (rhoLen u m a : ℤ) with h1 | h1
  · exact rightEdge_of_strictRight h.cut hswap (hR t h1)
  · -- the north tail of `ρ + w` is the north tail of `c`
    left
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (rhoLen u m a : ℤ) + r := ⟨(t - rhoLen u m a).toNat, by omega⟩
    refine ⟨h.cut.m + r, ?_⟩
    rw [h.rhoCut_cutPt_end hsp, h.shieldRayPt_add,
      show (rhoLen u m a : ℤ) + r + 1 = (rhoLen u m a : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring,
      h.rhoCut_cutPt_end hsp, h.shieldRayPt_add] at he
    rw [show ((h.cut.m : ℤ) + r + 1) = (h.cut.m : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring]
    exact he

/-- **Row 36c**: `R_1 ⊆ C`, and points of `c` off `ρ + w` (in particular every tile of
`P_{i+1..k}`) and points strictly left of `c` are outside `R_1`. -/
theorem SpecialState.R1_facts {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) :
    (∀ x, (h.rhoCut hsp).ClosedRight (x - shiftPt P i j 1) → h.cut.ClosedRight x) ∧
      (∀ b, i + 1 ≤ b → b ≤ k →
        ¬(h.rhoCut hsp).ClosedRight (scale4Position (pathPos P b) - shiftPt P i j 1)) := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  set ρ := h.rhoCut hsp
  set ρ₁ := ρ.translate (wPos P i j)
  have htr := ρ.g1_15_translate (wPos P i j)
  rw [tau_wPos] at htr
  have hR1 : ∀ x, ρ₁.ClosedRight x ↔ ρ.ClosedRight (x - shiftPt P i j 1) := by
    intro x
    have := htr.2.2.2.2.2.2.2.2.2 (x - shiftPt P i j 1)
    rwa [sub_add_cancel] at this
  have hon1 : ∀ x, ρ₁.OnCut x ↔ ρ.OnCut (x - shiftPt P i j 1) := by
    intro x
    have := htr.1 (x - shiftPt P i j 1)
    rwa [sub_add_cancel] at this
  obtain ⟨z, hz1, hz2⟩ := common_leftCell h.cut ρ₁ rfl rfl rfl rfl
  have nest := h.cut.g1_11 ρ₁ (by show AxisSign.negative ≠ AxisSign.positive; decide)
    (by show AxisSign.negative ≠ AxisSign.positive; decide) (hsp.shift_in_C hm) z hz1 hz2
  refine ⟨fun x hx => nest.2.2.1 x ((hR1 x).mpr hx), fun b hb1 hb2 hx => ?_⟩
  have hon : h.cut.OnCut (scale4Position (pathPos P b)) := by
    rw [← embPt_tile P (by omega)]; exact h.onCut_embPt (by omega) (by omega)
  have hnot : ¬ρ₁.OnCut (scale4Position (pathPos P b)) := by
    rw [hon1]
    intro hy
    rcases h.rhoCut_onCut hsp hy with ⟨z, hz, e⟩ | ⟨τ, h1, h2, e⟩ | ⟨r, hr, e⟩
    · rw [sub_eq_iff_eq_add] at e
      exact hsp.sep1 hz (by rw [← e]; exact hon)
    · rw [sub_eq_iff_eq_add] at e
      rcases eq_or_lt_of_le h1 with h1 | h1
      · rw [← h1, hsp.bond (by norm_num), ← embPt_tile P (by omega)] at e
        have := embPt_inj P (by omega) (by omega) e
        omega
      · exact hsp.E_off_cut h1 h2 (by rw [← e]; exact hon)
    · rw [sub_eq_iff_eq_add, h.shieldRayPt_add, ← embPt_tile P (by omega),
        ← h.cutPt_embPt (by omega) (by omega)] at e
      have := h.cut.cutPt_injective e
      rw [h.cut_m] at this
      omega
  exact not_closedRight_of_strictLeft _ (nest.2.2.2.2 _ hon hnot) ((hR1 _).mpr hx)

/-- **Row 36c**: the tiles `P_{u+1..k}` are in the closed right side of `ρ`. -/
theorem SpecialState.tiles_right {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f)
    {b : ℕ} (hb1 : u + 1 ≤ b) (hb2 : b ≤ k) :
    (h.rhoCut hsp).ClosedRight (scale4Position (pathPos P b)) := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  have hik := h.lt_ik
  set ρ := h.rhoCut hsp
  rw [← embPt_tile P (by omega)]
  rcases le_or_gt b m with hbm | hbm
  · left
    refine ⟨(((-a).toNat + (4 * m - 4 * b) : ℕ) : ℤ), ?_⟩
    rw [h.rhoCut_cutPt_core hsp (by unfold rhoLen; omega), hsp.rhoFn_R2 (by omega)]
    congr 1
    omega
  -- points of `c` after `P_m` are off `ρ`
  have hoff : ∀ p : ℤ, ((4 * m - (4 * i + 2) : ℕ) : ℤ) < p → ¬ρ.OnCut (h.cut.cutPt p) := by
    intro p hp hon
    rcases h.rhoCut_onCut hsp hon with ⟨z, hz, e⟩ | ⟨τ, h1, h2, e⟩ | ⟨r, hr, e⟩
    · have hz0 := (hsp.inC z hz).2.mp ⟨p, e⟩
      rw [hz0, hsp.f0, ← h.cutPt_embPt (by omega) (by omega)] at e
      have := h.cut.cutPt_injective e
      omega
    · rw [← h.cutPt_embPt (by omega) (by omega)] at e
      have := h.cut.cutPt_injective e
      omega
    · exact ((h.claim34 r).2.2 hr).1 ⟨p, e⟩
  -- the anchor `l^k(0)`, strictly right of `ρ` (north ray east of `ρ`'s north tail)
  have hv := h.vector_east
  have hX1 : ρ.X1 = (shieldRayPt P i j k 0).1 := by
    unfold TwoEndedCut.X1
    rw [h.rhoCut_m, h.rhoCut_pt hsp le_rfl, hsp.rho_end]
  have hanchor : ρ.StrictRight (h.cut.cutPt h.cut.m) := by
    have hcal := ρ.g1_18_cal (h.cut.X1, h.cut.y1) .positive (Or.inr rfl) 0 (Or.inl rfl)
      (fun n => h.cut.cutPt (h.cut.m + n)) (fun n => h.cut.cutPt_ray1' n)
      (fun n _ => hoff _ (by rw [h.cut_m]; omega)) 0 le_rfl
    simp only [Nat.cast_zero, add_zero] at hcal
    refine hcal.2.2.mpr ?_
    have hXle : ρ.X1 ≤ h.cut.X1 := by
      rw [hX1, h.cut_X1]
      simp only [shieldRayPt, shieldBase, Prod.fst_add]
      omega
    have e1 := TwoEndedCut.ind_false (ρ.d0 = .positive ∧ ρ.X0 ≤ h.cut.X1)
      (fun h => by have := h.1; cases this)
    have e2 := (TwoEndedCut.ind_eq_one_iff (ρ.d1 = .positive ∧ ρ.X1 ≤ h.cut.X1)).mpr ⟨rfl, hXle⟩
    unfold TwoEndedCut.farCount
    rw [e1, e2, (ρ.g1_7.2.2.2.1) ⟨rfl, rfl⟩]
  -- walk along `c` from `l^k(0)` back to `P_b`
  have hstep : ∀ r < h.cut.m - (4 * b - (4 * i + 2)),
      UnitStep (h.cut.cutPt ((h.cut.m - r : ℕ) : ℤ)) (h.cut.cutPt
          ((h.cut.m - (r + 1) : ℕ) : ℤ)) := by
    intro r hr
    rw [show ((h.cut.m - r : ℕ) : ℤ) = ((h.cut.m - (r + 1) : ℕ) : ℤ) + 1 by omega]
    exact (h.cut.cutPt_unitStep _).symm
  have hpar := ρ.pointParity_walk (fun r => h.cut.cutPt ((h.cut.m - r : ℕ) : ℤ))
    (h.cut.m - (4 * b - (4 * i + 2))) hstep
    (fun r hr => hoff _ (by have := h.cut_m; omega)) _ le_rfl
  simp only [Nat.sub_zero] at hpar
  rw [show h.cut.m - (h.cut.m - (4 * b - (4 * i + 2))) = 4 * b - (4 * i + 2) by
    rw [h.cut_m]; omega, h.cutPt_embPt (by omega) (by omega)] at hpar
  refine Or.inr ⟨fun hon => hoff ((4 * b - (4 * i + 2) : ℕ) : ℤ) (by omega)
    (by rw [h.cutPt_embPt (by omega) (by omega)]; exact hon),
    by rw [hpar]; exact hanchor.2⟩

end Regions

/-! ## Row 36c: the pump -/

section Pump

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36c — the special case pumps** (I3, mrw. 1942–1974; S24, SC-H4′, typed seam B7).
A special state gives a pump between `u` and `k` with pumping vector `P_uP_k = P_iP_j`. -/
theorem IsShield.special_pumps (htemperature : S.TemperatureOne) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hsp : SpecialState h m₀ u m s a f) : PumpsWithVector S P i j := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have huk : u < k := by omega
  have hshift := hsp.shift_k
  set ρ := h.rhoCut hsp
  obtain ⟨hC, hP1⟩ := hsp.R1_facts hm
  -- `R_t ⊆ R_1` for `t ≥ 1`
  have hRt : ∀ t : ℕ, 1 ≤ t → ∀ y, ρ.ClosedRight (y - shiftPt P i j t) →
      ρ.ClosedRight (y - shiftPt P i j 1) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      intro y hy
      rcases Nat.eq_zero_or_pos t with rfl | ht'
      · simpa using hy
      · apply ih ht'
        apply hsp.rho_nest hm
        rwa [sub_sub, ← shiftPt_add, show ((t : ℕ) : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; ring]
  -- block points lie in `R_1`
  have hblock : ∀ c x, x ∈ P.pumpBlock u k huk (by omega) c →
      ∃ b', u < b' ∧ b' ≤ k ∧ x = pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i) := by
    intro c x hx
    obtain ⟨ρ', hρ', rfl⟩ := pumpBlock_pos P huk (by omega) hx
    exact ⟨u + 1 + ρ', by omega, by omega, by rw [hshift]⟩
  have hinR : ∀ c b' : ℕ, 1 ≤ c → u < b' → b' ≤ k →
      ρ.ClosedRight (scale4Position (pathPos P b' + (c : ℤ) • (pathPos P j - pathPos P i)) -
        shiftPt P i j 1) := by
    intro c b' hc hb1 hb2
    apply hRt c hc
    rw [scale4_translate, add_sub_cancel_right]
    exact hsp.tiles_right (by omega) hb2
  have hei' : Adjacent (pathPos P (u + 1)) (pathPos P u) := (pathPos_adjacent P (by omega)).symm
  obtain ⟨e, he, -⟩ := Adjacent.existsUnique_direction hei'
  have hei : Position.translate e.step (P.nodes[u + 1]'(by omega)).1 =
      (P.nodes[u]'(by omega)).1 := by
    rw [← pathPos_eq_getElem P (n := u + 1) (by omega), ← pathPos_eq_getElem P (n := u) (by omega)]
    exact he.symm
  have hlab : (P.nodes[k]'(by omega)).2 e.opposite = (P.nodes[u]'(by omega)).2 e.opposite := by
    have ty := hsp.typed
    rw [pathNode_eq_getElem P (n := u) (by omega), pathNode_eq_getElem P (n := k) (by omega)] at ty
    rw [ty]
  have hprod : ProduciblePath S P := ⟨parent, hP⟩
  have h33 := h.claim33 hprod
  obtain ⟨R, hR, hanch, -⟩ := P.pumpCertificate_ray S htemperature hP u k huk (by omega) e hei hlab
    (fun c c' hcc => by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      obtain ⟨b2, hb2, hb2', e2⟩ := hblock c' _ hx'
      have e3 : pathPos P b2 + ((c' - c : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P b1 := by
        have := congrArg (fun y => y - (c : ℤ) • (pathPos P j - pathPos P i)) e2
        simp only [add_sub_cancel_right] at this
        rw [this]
        funext d
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast [Nat.cast_sub hcc.le]
        ring
      have hR := hinR (c' - c) b2 (by omega) hb2 hb2'
      rw [e3] at hR
      exact hP1 b1 (by omega) hb1' hR)
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx hxs
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      exact not_closedRight_of_strictLeft _ (h33.1 _ hxs) (hC _ (hinR c b1 hc hb1 hb1')))
    (fun c hc => by
      rw [Set.disjoint_left]
      intro x hx ⟨n, hn, hnx⟩
      obtain ⟨b1, hb1, hb1', rfl⟩ := hblock c x hx
      rw [P.pumpWord_of_le u k huk (by omega) hn, ← pathPos_eq_getElem P (by omega)] at hnx
      have hR := hinR c b1 hc hb1 hb1'
      rw [← hnx] at hR
      by_cases hni : n ≤ i
      · exact not_closedRight_of_strictLeft _ (h33.2 n hni) (hC _ hR)
      · exact hP1 n (by omega) (by omega) hR)
  exact ⟨u, k, huk, by omega, ⟨parent, R, hR, hanch⟩, hshift⟩

end Pump

end MRW20
end Tile
