/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.SideRegion

/-!
# MRW20 Lemma 3.1, row 36j: the boundary cut `g` of a partial state

MRW20 PLAN v10 §2 row **36j** (mrw. 1937–1939, 2327–2359; the source analysis §1.6 step 3).  For a partial
state `(m, f)` (H1–H3 only) the curve
`g = concat(f, E[P_{m..k}], [P_k, l^k(0)], l^k)`
is simple and begins and ends with a vertical ray, so on the carrier `TwoEndedCut` it is the cut
`IsShield.stateCut` (south tail `L_{m₀} + s·P_iP_j`, the tail of `f`; north tail `l^k`).  Its
points are exactly the `StateBoundaryPoint`s of `(m, f)` (`IsShield.stateCut_onCut_iff`).

No H4 is used: simplicity needs only H1 (simple `f`) and H2 (`f ∩ c = {P_m}`).  This is the cut
the completed reset crosses with the route.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Core

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 36j data.** The core of `g`: `f` from the cutoff to `f 0 = P_m`, then `E[P_{m..k}]`
and `[P_k, l^k(0)]`. -/
def stateFn (P : TypedPath 2 law) (M : ℕ) (a : ℤ) (f : ℤ → Point) (n : ℕ) : Point :=
  if n ≤ (-a).toNat then f (a + n) else embPt P (4 * M + (n - (-a).toNat))

/-- **Row 36j data.** The core length of `g`. -/
def stateLen (k M : ℕ) (a : ℤ) : ℕ := (-a).toNat + (4 * (k - M) + 2)

end Core

section State

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem PartialState.toNat_cutoff {h : IsShield S P i j k}
    (hps : PartialState h m₀ M s a f) : (((-a).toNat : ℕ) : ℤ) = -a :=
  Int.toNat_of_nonneg (by have := hps.shape.cutoff_nonpos; omega)

theorem PartialState.f0 {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f) :
    f 0 = embPt P (4 * M) := by
  have := hps.shape.m_hi
  have := h.lt_len
  rw [hps.shape.endpoint, embPt_tile P (by omega)]

/-- `l^k(0) = glueMid P k`. -/
theorem IsShield.glueMid_eq (h : IsShield S P i j k) : glueMid P k = (h.cut.X1, h.cut.y1) := by
  have hk := h.lt_len
  rw [← h.cut_end, embPt_bond P (c := k) hk (l := 2) (by norm_num)]
  simp only [glueMid, scale4Midpoint, segPt, Nat.cast_ofNat]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

theorem stateFn_R1 {n : ℕ} (hn : n ≤ (-a).toNat) : stateFn P M a f n = f (a + n) := by
  unfold stateFn; rw [if_pos hn]

theorem stateFn_R2 {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f) {n : ℕ}
    (h1 : (-a).toNat ≤ n) : stateFn P M a f n = embPt P (4 * M + (n - (-a).toNat)) := by
  unfold stateFn
  by_cases hA : n ≤ (-a).toNat
  · rw [if_pos hA]
    have hn : n = (-a).toNat := le_antisymm hA h1
    have ha := hps.toNat_cutoff
    rw [show a + (n : ℤ) = 0 by rw [hn]; omega, hps.f0, show n - (-a).toNat = 0 by omega,
      Nat.add_zero]
  · rw [if_neg hA]

/-- **Row 36j, `g` is a curve.** -/
theorem stateFn_step {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f) :
    ∀ n < stateLen k M a, UnitStep (stateFn P M a f n) (stateFn P M a f (n + 1)) := by
  intro n hn
  unfold stateLen at hn
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  rcases lt_or_ge n (-a).toNat with h1 | h1
  · rw [stateFn_R1 h1.le, stateFn_R1 h1]
    have := hps.shape.step (a + n) (by omega)
    rwa [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
  · rw [stateFn_R2 hps h1, stateFn_R2 hps (by omega),
      show 4 * M + (n + 1 - (-a).toNat) = 4 * M + (n - (-a).toNat) + 1 by omega]
    exact embPt_step P (by omega)

/-- **Row 36j, `g` is simple** (H1 and H2 only). -/
theorem stateFn_inj {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f) :
    ∀ s' t', s' ≤ stateLen k M a → t' ≤ stateLen k M a →
      stateFn P M a f s' = stateFn P M a f t' → s' = t' := by
  have hk := h.lt_len
  have hlo := hps.shape.m_lo
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  have hEinj : ∀ {t t' : ℕ}, t ≤ 4 * k + 2 → t' ≤ 4 * k + 2 → embPt P t = embPt P t' →
      t = t' := fun _ _ e => embPt_inj P (by omega) (by omega) e
  have key : ∀ s' t', s' < t' → t' ≤ stateLen k M a →
      stateFn P M a f s' ≠ stateFn P M a f t' := by
    intro s' t' hst' ht' e
    unfold stateLen at ht'
    rcases le_or_gt s' (-a).toNat with hs1 | hs1
    · rw [stateFn_R1 hs1] at e
      rcases le_or_gt t' (-a).toNat with ht1 | ht1
      · rw [stateFn_R1 ht1] at e
        have := hps.shape.simple _ _ (by omega) (by omega) e
        omega
      · rw [stateFn_R2 hps ht1.le] at e
        have hon : h.cut.OnCut (f (a + s')) := by
          rw [e]; exact h.onCut_embPt (by omega) (by omega)
        have hz := (hps.inC _ (by omega)).2.mp hon
        rw [hz, hps.f0] at e
        have := hEinj (by omega) (by omega) e
        omega
    · rw [stateFn_R2 hps hs1.le, stateFn_R2 hps (by omega)] at e
      have := hEinj (by omega) (by omega) e
      omega
  intro s' t' hs ht e
  rcases lt_trichotomy s' t' with hlt | heq | hgt
  · exact absurd e (key _ _ hlt ht)
  · exact heq
  · exact absurd e.symm (key _ _ hgt hs)

/-- **Row 36j, start clearance**: a core point below the start on its column would be on the
tail of `f`. -/
theorem stateFn_start_clear {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f) :
    ∀ n ≤ stateLen k M a, (stateFn P M a f n).1 = (stateFn P M a f 0).1 →
      (stateFn P M a f 0).2 ≤ (stateFn P M a f n).2 := by
  intro n hn hx
  unfold stateLen at hn
  have hk := h.lt_len
  have hlo := hps.shape.m_lo
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  by_contra hy
  push_neg at hy
  have h0 : stateFn P M a f 0 = f a := by
    rw [stateFn_R1 (Nat.zero_le _)]; simp
  set r : ℕ := ((stateFn P M a f 0).2 - (stateFn P M a f n).2).toNat with hr
  have hr1 : 1 ≤ r := by omega
  have hpt : stateFn P M a f n = f (a - r) := by
    rw [hps.shape.tail_pt r]
    refine Prod.ext ?_ ?_
    · rw [hx, h0]
    · rw [h0] at hr hy
      dsimp only
      omega
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [stateFn_R1 h1] at hpt
    have := hps.shape.simple _ _ (by omega) (by omega) hpt
    omega
  · rw [stateFn_R2 hps h1.le] at hpt
    have hon : h.cut.OnCut (f (a - r)) := by
      rw [← hpt]; exact h.onCut_embPt (by omega) (by omega)
    have := (hps.inC _ (by omega)).2.mp hon
    omega

/-- A core point of `c` is not a north-tail point of `c`. -/
theorem IsShield.embPt_not_north (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t ≤ 4 * k + 2) (hx : (embPt P t).1 = h.cut.X1) : ¬h.cut.y1 < (embPt P t).2 := by
  intro hy
  have e := h.cutPt_walk (t := t) h1 h2
  have hd : h.cut.d1.coefficient = 1 := rfl
  have hq : h.cut.cutPt (h.cut.m + ((embPt P t).2 - h.cut.y1)) = embPt P t := by
    rw [h.cut.cutPt_ray1 (by omega), hd]
    refine Prod.ext hx.symm ?_
    dsimp only; ring
  have := h.cut.cutPt_injective (e.trans hq.symm)
  rw [h.cut_m] at this
  omega

/-- **Row 36j, end clearance**: a core point above `l^k(0)` on its column would be on
`l^k ⊆ c`. -/
theorem stateFn_end_clear {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f) :
    ∀ n ≤ stateLen k M a,
      (stateFn P M a f n).1 = (stateFn P M a f (stateLen k M a)).1 →
      (stateFn P M a f n).2 ≤ (stateFn P M a f (stateLen k M a)).2 := by
  intro n hn hx
  have hk := h.lt_len
  have hlo := hps.shape.m_lo
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  have hL : stateFn P M a f (stateLen k M a) = (h.cut.X1, h.cut.y1) := by
    rw [stateFn_R2 hps (by unfold stateLen; omega), ← h.cut_end]
    congr 1
    unfold stateLen
    omega
  rw [hL] at hx ⊢
  by_contra hy
  push_neg at hy
  unfold stateLen at hn
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [stateFn_R1 h1] at hx hy
    have hon : h.cut.OnCut (f (a + n)) := by
      have : f (a + n) = (h.cut.X1, (f (a + n)).2) := Prod.ext hx rfl
      rw [this]
      exact h.onCut_north hy
    have hz := (hps.inC _ (by omega)).2.mp hon
    rw [hz, hps.f0] at hx hy
    exact h.embPt_not_north (by omega) (by omega) hx hy
  · rw [stateFn_R2 hps h1.le] at hx hy
    exact h.embPt_not_north (by omega) (by omega) hx hy

end State

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- **Row 36j — the cut `g` of a partial state** (mrw. 1937–1939): core `stateFn`, south tail
the tail of `f`, north tail `l^k`. -/
def IsShield.stateCut (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    TwoEndedCut where
  core := microPathOfFn (stateFn P M a f) (stateLen k M a) (stateFn_step hps) (stateFn_inj hps)
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn
    rw [microPathOfFn_pt hn, microPathOfFn_pt (Nat.zero_le _)] at hx ⊢
    have := stateFn_start_clear hps n hn hx
    have hc : AxisSign.negative.coefficient = -1 := rfl
    rw [hc]; linarith
  end_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn hx ⊢
    rw [microPathOfFn_pt hn, microPathOfFn_pt le_rfl] at hx ⊢
    have := stateFn_end_clear hps n hn hx
    have hc : AxisSign.positive.coefficient = 1 := rfl
    rw [hc]; linarith
  nondegenerate := fun _ => by decide

theorem IsShield.stateCut_m (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (h.stateCut hps).m = stateLen k M a :=
  microPathOfFn_len (hstep := stateFn_step hps) (hinj := stateFn_inj hps)

theorem IsShield.stateCut_pt (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    {n : ℕ} (hn : n ≤ stateLen k M a) : (h.stateCut hps).core.pt n = stateFn P M a f n :=
  microPathOfFn_pt (hstep := stateFn_step hps) (hinj := stateFn_inj hps) hn

theorem IsShield.stateCut_cutPt_core (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) {n : ℕ} (hn : n ≤ stateLen k M a) :
    (h.stateCut hps).cutPt n = stateFn P M a f n := by
  rw [(h.stateCut hps).cutPt_core (by positivity) (by rw [h.stateCut_m]; exact_mod_cast hn),
    Int.toNat_natCast, h.stateCut_pt hps hn]

theorem IsShield.stateCut_cutPt_neg (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) (r : ℕ) :
    (h.stateCut hps).cutPt (-(r : ℤ)) = f (a - r) := by
  rw [(h.stateCut hps).cutPt_ray0 (by omega), hps.shape.tail_pt r]
  have h0 : (h.stateCut hps).core.pt 0 = f a := by
    rw [h.stateCut_pt hps (Nat.zero_le _), stateFn_R1 (Nat.zero_le _)]; simp
  unfold TwoEndedCut.X0 TwoEndedCut.y0
  rw [h0]
  have hc : (h.stateCut hps).d0.coefficient = -1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  dsimp only; ring

theorem IsShield.stateCut_end (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (h.stateCut hps).core.pt (h.stateCut hps).m = (h.cut.X1, h.cut.y1) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  rw [h.stateCut_m, h.stateCut_pt hps le_rfl, stateFn_R2 hps (by unfold stateLen; omega),
    ← h.cut_end]
  congr 1
  unfold stateLen
  omega

theorem IsShield.stateCut_cutPt_end (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) (r : ℕ) :
    (h.stateCut hps).cutPt ((stateLen k M a : ℤ) + r) = (h.cut.X1, h.cut.y1 + r) := by
  rw [(h.stateCut hps).cutPt_ray1 (by rw [h.stateCut_m]; omega)]
  unfold TwoEndedCut.X1 TwoEndedCut.y1
  rw [h.stateCut_end hps]
  have hc : (h.stateCut hps).d1.coefficient = 1 := rfl
  rw [hc, h.stateCut_m]
  refine Prod.ext rfl ?_
  dsimp only [TwoEndedCut.y1]; ring

/-- **Row 36j — the points of `g`** are exactly the boundary points `StateBoundaryPoint P k m f`
of the partial state: `f`, `E[P_{m..k}] ∪ [P_k, l^k(0)]`, and the open north ray `l^k`. -/
theorem IsShield.stateCut_onCut_iff (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    (x : Point) : (h.stateCut hps).OnCut x ↔ StateBoundaryPoint P k M f x := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  have hcut := hps.shape.cutoff_nonpos
  rw [StateBoundaryPoint, h.glueMid_eq, onOpenRay_north_iff]
  constructor
  · rintro ⟨t, rfl⟩
    rcases le_or_gt t 0 with h0 | h0
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
      exact Or.inl ⟨a - r, by omega, (h.stateCut_cutPt_neg hps r).symm⟩
    rcases le_or_gt t (stateLen k M a) with hL | hL
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
      have hn : n ≤ stateLen k M a := by exact_mod_cast hL
      rw [h.stateCut_cutPt_core hps hn]
      unfold stateLen at hn
      rcases le_or_gt n (-a).toNat with h1 | h1
      · exact Or.inl ⟨a + n, by omega, (stateFn_R1 h1).symm⟩
      · exact Or.inr (Or.inl ⟨_, by omega, by omega, (stateFn_R2 hps h1.le).symm⟩)
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (stateLen k M a : ℤ) + r :=
        ⟨(t - stateLen k M a).toNat, by omega⟩
      rw [h.stateCut_cutPt_end hps r]
      exact Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩)
  · rintro (⟨z, hz, rfl⟩ | ⟨t, h1, h2, rfl⟩ | ⟨hx1, hx2⟩)
    · rcases le_or_gt a z with haz | haz
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, z = a + n := ⟨(z - a).toNat, by omega⟩
        refine ⟨n, ?_⟩
        rw [h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R1 (by omega), hn]
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, z = a - r := ⟨(a - z).toNat, by omega⟩
        refine ⟨-(r : ℤ), ?_⟩
        rw [h.stateCut_cutPt_neg hps r, hr]
    · refine ⟨((-a).toNat + (t - 4 * M) : ℕ), ?_⟩
      rw [h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R2 hps (by omega)]
      congr 1
      omega
    · refine ⟨(stateLen k M a : ℤ) + (x.2 - h.cut.y1), ?_⟩
      rw [show (stateLen k M a : ℤ) + (x.2 - h.cut.y1) =
          (stateLen k M a : ℤ) + ((x.2 - h.cut.y1).toNat : ℕ) by omega,
        h.stateCut_cutPt_end hps]
      refine Prod.ext hx1.symm ?_
      dsimp only; omega

end Cut

end MRW20
end Tile
