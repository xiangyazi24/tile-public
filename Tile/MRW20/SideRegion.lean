/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ShieldInduction

/-!
# MRW20 Lemma 3.1, the restricted region `H_n` (row 36d)

MRW20 PLAN v10 §2 row **36d** (mrw. 2016–2097; F2 §1.1).  For an ordinary state
`(u, m, v, f)` the curve
`h_n = concat(f + P_iP_j, E[P_{u..m}]^← + P_iP_j, E[P_{v..k}], [P_k, l^k(0)], l^k)`
is simple and begins and ends with a vertical ray, so on the carrier `TwoEndedCut` it is the cut
`IsShield.sideCut` (south tail `L_{m₀} + (s+1)·P_iP_j`, the tail of `f + P_iP_j`; north tail
`l^k`); `H_n` is its closed right shore.

* `microPathOfFn`: a micro path from a unit-step injective map on `[0, L]`.
* `sideFn`, `sideLen`: the core of `h_n` (parameters `0..A` run along `f + w` from the cutoff,
  `A..A+M` along `E[P_{u..m}] + w` backwards, `A+M..L` along `E[P_{v..k}]` to `l^k(0)`;
  `A = −a`, `M = 4(m − u)`).
* simplicity (mrw. 2035–2047): `sideFn_inj`, from H1 (simple `f`), H2 (`f ∩ c = {P_m}`),
  H3 (`(f + w) ∩ c = ∅`) and H4 (`(E[P_{u..m}] + w) ∩ c = {P_v}`); clearances of the two
  tails: `sideFn_start_clear` (the south tail is the tail of `f + w`), `sideFn_end_clear`.
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## A micro path from a map -/

section OfFn

/-- The micro path `g 0, …, g L` (unit steps, injective on `[0, L]`). -/
def microPathOfFn (g : ℕ → Point) (L : ℕ) (hstep : ∀ n < L, UnitStep (g n) (g (n + 1)))
    (hinj : ∀ s t, s ≤ L → t ≤ L → g s = g t → s = t) : MicroPath where
  vertices := (List.range (L + 1)).map (fun n => Point.toPosition (g n))
  ne_nil := by simp
  chain := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro n hn
    exact adjacent_toPosition (hstep n hn)
  nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    exact hinj x y (by have := List.mem_range.mp hx; omega)
      (by have := List.mem_range.mp hy; omega) (toPosition_injective hxy)

variable {g : ℕ → Point} {L : ℕ} {hstep : ∀ n < L, UnitStep (g n) (g (n + 1))}
  {hinj : ∀ s t, s ≤ L → t ≤ L → g s = g t → s = t}

theorem microPathOfFn_len : (microPathOfFn g L hstep hinj).len = L := by
  simp [MicroPath.len, microPathOfFn]

theorem microPathOfFn_pt {n : ℕ} (hn : n ≤ L) : (microPathOfFn g L hstep hinj).pt n = g n := by
  unfold MicroPath.pt
  rw [(microPathOfFn g L hstep hinj).vertexAt_eq (by simp [microPathOfFn]; omega)]
  simp only [microPathOfFn, List.getElem_map, List.getElem_range]
  exact ofPosition_toPosition _

end OfFn

/-! ## Embedding facts -/

section Emb

variable {law : Model.InteractionLaw (GluePort Label)}

theorem unitStep_add {p q : Point} (h : UnitStep p q) (w : Point) : UnitStep (p + w) (q + w) := by
  unfold UnitStep at *
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem embPt_len (P : TypedPath 2 law) :
    (microWalk (positionPath P)).len = 4 * (P.nodes.length - 1) := by
  unfold MicroPath.len
  rw [microWalk_len, positionPath_length]

theorem embPt_step (P : TypedPath 2 law) {t : ℕ} (ht : t < 4 * (P.nodes.length - 1)) :
    UnitStep (embPt P t) (embPt P (t + 1)) :=
  MicroPath.pt_unitStep _ (by rw [embPt_len]; exact ht)

theorem embPt_inj (P : TypedPath 2 law) {t t' : ℕ} (ht : t ≤ 4 * (P.nodes.length - 1))
    (ht' : t' ≤ 4 * (P.nodes.length - 1)) (e : embPt P t = embPt P t') : t = t' :=
  MicroPath.pt_inj _ (by rw [embPt_len]; exact ht) (by rw [embPt_len]; exact ht') e

end Emb

section Shield

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- Micro points `4i + 2 ≤ t ≤ 4k + 2` of `E[P]` are on the cut `c`. -/
theorem IsShield.onCut_embPt (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t ≤ 4 * k + 2) : h.cut.OnCut (embPt P t) :=
  ⟨_, h.cutPt_walk h1 h2⟩

/-- The end of the core of `c` is `l^k(0) = embPt (4k + 2)`. -/
theorem IsShield.cut_end (h : IsShield S P i j k) :
    embPt P (4 * k + 2) = (h.cut.X1, h.cut.y1) := by
  have hik := h.lt_ik
  have e := h.cutPt_walk (t := 4 * k + 2) (by omega) le_rfl
  rw [show 4 * k + 2 - (4 * i + 2) = h.cut.m by rw [h.cut_m]; omega,
    h.cut.cutPt_ray1 le_rfl] at e
  rw [show (embPt P (4 * k + 2)) = (microWalk (positionPath P)).pt (4 * k + 2) from rfl, ← e]
  simp

/-- Points above `l^k(0)` on its column are on the north tail of `c`. -/
theorem IsShield.onCut_north (h : IsShield S P i j k) {y : ℤ} (hy : h.cut.y1 < y) :
    h.cut.OnCut (h.cut.X1, y) := by
  refine ⟨h.cut.m + (y - h.cut.y1), ?_⟩
  rw [h.cut.cutPt_ray1 (by omega)]
  have hc : h.cut.d1.coefficient = 1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  dsimp only
  ring

/-- `pos(P_u) + P_iP_j = pos(P_v)` at scale four. -/
theorem scale4_shift {u v : ℕ} (e : pathPos P v - pathPos P u = pathPos P j - pathPos P i) :
    scale4Position (pathPos P u) + shiftPt P i j 1 = scale4Position (pathPos P v) := by
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Pi.sub_apply] at e0 e1
  refine Prod.ext ?_ ?_ <;> simp only [scale4Position, shiftPt, Prod.fst_add, Prod.snd_add] <;>
    linarith

end Shield

/-! ## The core of `h_n` -/

section Core

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 36d data.** The core of `h_n`: `f + w` from the cutoff to `f 0 + w`, then
`E[P_{u..m}] + w` backwards to `P_u + w = P_v`, then `E[P_{v..k}]` and `[P_k, l^k(0)]`. -/
def sideFn (P : TypedPath 2 law) (i j k u m v : ℕ) (a : ℤ) (f : ℤ → Point) (n : ℕ) : Point :=
  if n ≤ (-a).toNat then f (a + n) + shiftPt P i j 1
  else if n ≤ (-a).toNat + 4 * (m - u) then embPt P (4 * m - (n - (-a).toNat)) + shiftPt P i j 1
  else embPt P (4 * v + (n - (-a).toNat - 4 * (m - u)))

/-- **Row 36d data.** The core length of `h_n`. -/
def sideLen (k u m v : ℕ) (a : ℤ) : ℕ := (-a).toNat + 4 * (m - u) + (4 * (k - v) + 2)

end Core

section State

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem OrdinaryState.toNat_cutoff {h : IsShield S P i j k}
    (hst : OrdinaryState h m₀ u m v s a f) : (((-a).toNat : ℕ) : ℤ) = -a :=
  Int.toNat_of_nonneg (by have := hst.shape.cutoff_nonpos; omega)

theorem OrdinaryState.sep1 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f)
    {z : ℤ} (hz : z ≤ 0) : ¬h.cut.OnCut (f z + shiftPt P i j 1) := by
  have := (hst.sep 1 le_rfl).2 z hz
  rwa [Nat.cast_one] at this

theorem OrdinaryState.uv {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    scale4Position (pathPos P u) + shiftPt P i j 1 = scale4Position (pathPos P v) :=
  scale4_shift hst.contact.shift

theorem OrdinaryState.f0 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    f 0 = embPt P (4 * m) := by
  have := hst.contact.mv
  have := hst.contact.hi
  have := h.lt_len
  rw [hst.shape.endpoint, embPt_tile P (by omega)]

theorem StateCurveShape.tail_pt {law : Model.InteractionLaw (GluePort Label)}
    {P : TypedPath 2 law} {i j k m₀ m s : ℕ} {a : ℤ} {f : ℤ → Point}
    (hs : StateCurveShape P i j k m₀ m s a f) (r : ℕ) : f (a - r) = ((f a).1, (f a).2 - r) := by
  have e1 := hs.tail r
  have e0 := hs.tail 0
  simp only [Nat.cast_zero, sub_zero] at e0
  rw [e1, e0]
  refine Prod.ext ?_ ?_
  · simp [domRayPt]
  · simp only [domRayPt, Prod.snd_add, Nat.cast_zero, sub_zero]; ring

theorem StateCurveShape.fa_fst {law : Model.InteractionLaw (GluePort Label)}
    {P : TypedPath 2 law} {i j k m₀ m s : ℕ} {a : ℤ} {f : ℤ → Point}
    (hs : StateCurveShape P i j k m₀ m s a f) :
    (f a).1 = 4 * pathPos P m₀ 0 + 4 * (s * (pathPos P j 0 - pathPos P i 0)) := by
  have e0 := hs.tail 0
  simp only [Nat.cast_zero, sub_zero] at e0
  rw [e0]
  simp [domRayPt, shiftPt]

theorem sideFn_R1 {n : ℕ} (hn : n ≤ (-a).toNat) :
    sideFn P i j k u m v a f n = f (a + n) + shiftPt P i j 1 := by
  unfold sideFn; rw [if_pos hn]

theorem sideFn_R2 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ}
    (h1 : (-a).toNat ≤ n) (h2 : n ≤ (-a).toNat + 4 * (m - u)) :
    sideFn P i j k u m v a f n = embPt P (4 * m - (n - (-a).toNat)) + shiftPt P i j 1 := by
  unfold sideFn
  by_cases hA : n ≤ (-a).toNat
  · rw [if_pos hA]
    have hn : n = (-a).toNat := le_antisymm hA h1
    have ha := hst.toNat_cutoff
    rw [show a + (n : ℤ) = 0 by rw [hn]; omega, hst.f0, show n - (-a).toNat = 0 by omega,
      Nat.sub_zero]
  · rw [if_neg hA, if_pos h2]

theorem sideFn_R3 {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ}
    (h1 : (-a).toNat + 4 * (m - u) ≤ n) :
    sideFn P i j k u m v a f n = embPt P (4 * v + (n - (-a).toNat - 4 * (m - u))) := by
  have hk := h.lt_len
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hPv : embPt P (4 * v) = scale4Position (pathPos P v) := embPt_tile P (by omega)
  have hPu : embPt P (4 * u) = scale4Position (pathPos P u) := embPt_tile P (by omega)
  unfold sideFn
  by_cases hA : n ≤ (-a).toNat
  · rw [if_pos hA]
    have hn : n = (-a).toNat := by omega
    have hmu : m = u := by omega
    have ha := hst.toNat_cutoff
    rw [show n - (-a).toNat - 4 * (m - u) = 0 by omega, Nat.add_zero, hPv,
      show a + (n : ℤ) = 0 by rw [hn]; omega, hst.shape.endpoint, hmu, hst.uv]
  · rw [if_neg hA]
    by_cases hB : n ≤ (-a).toNat + 4 * (m - u)
    · rw [if_pos hB, show 4 * m - (n - (-a).toNat) = 4 * u by omega, hPu, hst.uv,
        show n - (-a).toNat - 4 * (m - u) = 0 by omega, Nat.add_zero, hPv]
    · rw [if_neg hB]

/-- **Row 36d, `h_n` is a curve** (mrw. 2028–2029): consecutive core points are unit steps. -/
theorem sideFn_step {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ n < sideLen k u m v a, UnitStep (sideFn P i j k u m v a f n)
      (sideFn P i j k u m v a f (n + 1)) := by
  intro n hn
  unfold sideLen at hn
  have hk := h.lt_len
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  rcases lt_or_ge n (-a).toNat with h1 | h1
  · rw [sideFn_R1 h1.le, sideFn_R1 h1]
    apply unitStep_add
    have := hst.shape.step (a + n) (by omega)
    rwa [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
  rcases lt_or_ge n ((-a).toNat + 4 * (m - u)) with h2 | h2
  · rw [sideFn_R2 hst h1 h2.le, sideFn_R2 hst (by omega) h2]
    apply unitStep_add
    rw [show 4 * m - (n - (-a).toNat) = 4 * m - (n + 1 - (-a).toNat) + 1 by omega]
    exact (embPt_step P (by omega)).symm
  · rw [sideFn_R3 hst h2, sideFn_R3 hst (by omega),
      show 4 * v + (n + 1 - (-a).toNat - 4 * (m - u)) =
        4 * v + (n - (-a).toNat - 4 * (m - u)) + 1 by omega]
    exact embPt_step P (by omega)

/-- **Row 36d, `h_n` is simple** (mrw. 2035–2047). -/
theorem sideFn_inj {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ s' t', s' ≤ sideLen k u m v a → t' ≤ sideLen k u m v a →
      sideFn P i j k u m v a f s' = sideFn P i j k u m v a f t' → s' = t' := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hEinj : ∀ {t t' : ℕ}, t ≤ 4 * k + 2 → t' ≤ 4 * k + 2 → embPt P t = embPt P t' →
      t = t' := fun _ _ e => embPt_inj P (by omega) (by omega) e
  -- the strict version
  have key : ∀ s' t', s' < t' → t' ≤ sideLen k u m v a →
      sideFn P i j k u m v a f s' ≠ sideFn P i j k u m v a f t' := by
    intro s' t' hst' ht' e
    unfold sideLen at ht'
    rcases le_or_gt s' (-a).toNat with hs1 | hs1
    · rw [sideFn_R1 hs1] at e
      rcases le_or_gt t' (-a).toNat with ht1 | ht1
      · rw [sideFn_R1 ht1] at e
        have := hst.shape.simple _ _ (by omega) (by omega) (add_right_cancel e)
        omega
      rcases le_or_gt t' ((-a).toNat + 4 * (m - u)) with ht2 | ht2
      · rw [sideFn_R2 hst ht1.le ht2] at e
        have e' := add_right_cancel e
        have hon : h.cut.OnCut (f (a + s')) := by
          rw [e']; exact h.onCut_embPt (by omega) (by omega)
        have hz := ((hst.inC _ (by omega)).2.mp hon)
        rw [hz, hst.f0] at e'
        have := hEinj (by omega) (by omega) e'
        omega
      · rw [sideFn_R3 hst ht2.le] at e
        exact hst.sep1 (by omega) (e ▸ h.onCut_embPt (by omega) (by omega))
    rcases le_or_gt s' ((-a).toNat + 4 * (m - u)) with hs2 | hs2
    · rw [sideFn_R2 hst hs1.le hs2] at e
      rcases le_or_gt t' ((-a).toNat + 4 * (m - u)) with ht2 | ht2
      · rw [sideFn_R2 hst (by omega) ht2] at e
        have := hEinj (by omega) (by omega) (add_right_cancel e)
        omega
      · rw [sideFn_R3 hst ht2.le] at e
        have hx := hst.contact.cut_once _ ⟨_, by omega, by omega, rfl⟩
          (e ▸ h.onCut_embPt (by omega) (by omega))
        rw [e, ← embPt_tile P (by omega)] at hx
        have := hEinj (by omega) (by omega) hx
        omega
    · rw [sideFn_R3 hst hs2.le, sideFn_R3 hst (by omega)] at e
      have := hEinj (by omega) (by omega) e
      omega
  intro s' t' hs ht e
  rcases lt_trichotomy s' t' with hlt | heq | hgt
  · exact absurd e (key _ _ hlt ht)
  · exact heq
  · exact absurd e.symm (key _ _ hgt hs)

/-- **Row 36d, start clearance**: the core of `h_n` has no point below its start on the start
column — such a point would be on the tail of `f + w`. -/
theorem sideFn_start_clear {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ n ≤ sideLen k u m v a, (sideFn P i j k u m v a f n).1 = (sideFn P i j k u m v a f 0).1 →
      (sideFn P i j k u m v a f 0).2 ≤ (sideFn P i j k u m v a f n).2 := by
  intro n hn hx
  unfold sideLen at hn
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hcut := hst.shape.cutoff_nonpos
  by_contra hy
  push_neg at hy
  have h0 : sideFn P i j k u m v a f 0 = f a + shiftPt P i j 1 := by
    rw [sideFn_R1 (Nat.zero_le _)]; simp
  set r : ℕ := ((sideFn P i j k u m v a f 0).2 - (sideFn P i j k u m v a f n).2).toNat with hr
  have hr1 : 1 ≤ r := by omega
  -- the point is `f (a − r) + w`
  have htail : f (a - r) = ((f a).1, (f a).2 - r) := by
    have e1 := hst.shape.tail r
    have e0 := hst.shape.tail 0
    simp only [Nat.cast_zero, sub_zero] at e0
    rw [e1, e0]
    refine Prod.ext ?_ ?_
    · simp [domRayPt]
    · simp only [domRayPt, Prod.snd_add, Nat.cast_zero, sub_zero]; ring
  have hpt : sideFn P i j k u m v a f n = f (a - r) + shiftPt P i j 1 := by
    rw [htail]
    refine Prod.ext ?_ ?_
    · rw [hx, h0]; simp
    · rw [h0] at hr hy
      simp only [Prod.snd_add, Prod.fst_add] at hr hy ⊢
      omega
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [sideFn_R1 h1] at hpt
    have := hst.shape.simple _ _ (by omega) (by omega) (add_right_cancel hpt)
    omega
  rcases le_or_gt n ((-a).toNat + 4 * (m - u)) with h2 | h2
  · rw [sideFn_R2 hst h1.le h2] at hpt
    have e' := add_right_cancel hpt
    have hon : h.cut.OnCut (f (a - r)) := by
      rw [← e']; exact h.onCut_embPt (by omega) (by omega)
    have := (hst.inC _ (by omega)).2.mp hon
    omega
  · rw [sideFn_R3 hst h2.le] at hpt
    exact hst.sep1 (by omega) (hpt ▸ h.onCut_embPt (by omega) (by omega))

/-- **Row 36d, end clearance**: no core point of `h_n` lies above `l^k(0)` on its column —
such a point is on `l^k ⊆ c`. -/
theorem sideFn_end_clear {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    ∀ n ≤ sideLen k u m v a,
      (sideFn P i j k u m v a f n).1 = (sideFn P i j k u m v a f (sideLen k u m v a)).1 →
      (sideFn P i j k u m v a f n).2 ≤ (sideFn P i j k u m v a f (sideLen k u m v a)).2 := by
  intro n hn hx
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hik := h.lt_ik
  have hL : sideFn P i j k u m v a f (sideLen k u m v a) = (h.cut.X1, h.cut.y1) := by
    rw [sideFn_R3 hst (by unfold sideLen; omega), ← h.cut_end]
    congr 1
    unfold sideLen
    omega
  rw [hL] at hx ⊢
  by_contra hy
  push_neg at hy
  have hon : h.cut.OnCut (sideFn P i j k u m v a f n) := by
    have : sideFn P i j k u m v a f n = (h.cut.X1, (sideFn P i j k u m v a f n).2) :=
      Prod.ext hx rfl
    rw [this]
    exact h.onCut_north hy
  unfold sideLen at hn
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [sideFn_R1 h1] at hon
    exact hst.sep1 (by omega) hon
  rcases le_or_gt n ((-a).toNat + 4 * (m - u)) with h2 | h2
  · have e := sideFn_R2 hst h1.le h2
    have hv := hst.contact.cut_once _ ⟨_, by omega, by omega, e⟩ hon
    rw [hv] at hx
    have hX1 : h.cut.X1 = 2 * (pathPos P k 0 + pathPos P (k + 1) 0) := by
      have e1 : (embPt P (4 * k + 2)).1 = h.cut.X1 := by rw [h.cut_end]
      rw [← e1, embPt_bond P (c := k) hk (l := 2) (by norm_num)]
      rcases segPt_cases (pathPos_adjacent P hk) with ⟨e0, -, eq⟩ | ⟨e0, -, eq⟩ |
          ⟨e0, -, eq⟩ | ⟨e0, -, eq⟩ <;> rw [eq] <;> dsimp only <;> push_cast <;> omega
    have hc := h.mid_k_col
    simp only [scale4Position] at hx
    omega
  · rw [sideFn_R3 hst h2.le] at hon hy hx
    -- a core point of `c` cannot be a north-tail point of `c`
    have e := h.cutPt_walk (t := 4 * v + (n - (-a).toNat - 4 * (m - u))) (by omega) (by omega)
    obtain ⟨r, hr⟩ := hon
    have hcore := h.cut.cutPt_ray1 (k := h.cut.m + ((embPt P (4 * v + (n - (-a).toNat -
      4 * (m - u)))).2 - h.cut.y1)) (by omega)
    have hd : h.cut.d1.coefficient = 1 := rfl
    have hq : h.cut.cutPt (h.cut.m + ((embPt P (4 * v + (n - (-a).toNat - 4 * (m - u)))).2 -
        h.cut.y1)) = embPt P (4 * v + (n - (-a).toNat - 4 * (m - u))) := by
      rw [hcore, hd]
      refine Prod.ext ?_ ?_
      · simp only at hx ⊢; exact hx.symm
      · dsimp only; ring
    have := h.cut.cutPt_injective (e.trans hq.symm)
    rw [h.cut_m] at this
    omega

end State


/-! ## The cut `h_n` and the region `H_n` -/

section Cut

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem sideFn_L {h : IsShield S P i j k} (hst : OrdinaryState h m₀ u m v s a f) :
    sideFn P i j k u m v a f (sideLen k u m v a) = (h.cut.X1, h.cut.y1) := by
  rw [sideFn_R3 hst (by unfold sideLen; omega), ← h.cut_end]
  congr 1
  have := hst.contact.hi
  unfold sideLen
  omega

/-- **Row 36d — the cut `h_n`** (mrw. 2016–2047): core `sideFn`, south tail
`L_{m₀} + (s+1)·P_iP_j` (the tail of `f + P_iP_j`), north tail `l^k`. -/
def IsShield.sideCut (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) :
    TwoEndedCut where
  core := microPathOfFn (sideFn P i j k u m v a f) (sideLen k u m v a) (sideFn_step hst)
    (sideFn_inj hst)
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn
    rw [microPathOfFn_pt hn, microPathOfFn_pt (Nat.zero_le _)] at hx ⊢
    have := sideFn_start_clear hst n hn hx
    have hc : AxisSign.negative.coefficient = -1 := rfl
    rw [hc]; linarith
  end_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn hx ⊢
    rw [microPathOfFn_pt hn, microPathOfFn_pt le_rfl] at hx ⊢
    have := sideFn_end_clear hst n hn hx
    have hc : AxisSign.positive.coefficient = 1 := rfl
    rw [hc]; linarith
  nondegenerate := fun _ => by decide

/-- **Row 36d — the region `H_n`** (mrw. 2048–2051): the closed right shore of `h_n`. -/
def IsShield.sideRegion (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) :
    Set Point :=
  {x | (h.sideCut hst).ClosedRight x}

theorem IsShield.sideCut_m (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) :
    (h.sideCut hst).m = sideLen k u m v a :=
  microPathOfFn_len (hstep := sideFn_step hst) (hinj := sideFn_inj hst)

theorem IsShield.sideCut_pt (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {n : ℕ} (hn : n ≤ sideLen k u m v a) :
    (h.sideCut hst).core.pt n = sideFn P i j k u m v a f n :=
  microPathOfFn_pt (hstep := sideFn_step hst) (hinj := sideFn_inj hst) hn

theorem IsShield.sideCut_cutPt_core (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ} (hn : n ≤ sideLen k u m v a) :
    (h.sideCut hst).cutPt n = sideFn P i j k u m v a f n := by
  rw [(h.sideCut hst).cutPt_core (by positivity) (by rw [h.sideCut_m]; exact_mod_cast hn),
    Int.toNat_natCast, h.sideCut_pt hst hn]

theorem IsShield.sideCut_cutPt_neg (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) (r : ℕ) :
    (h.sideCut hst).cutPt (-(r : ℤ)) = f (a - r) + shiftPt P i j 1 := by
  rw [(h.sideCut hst).cutPt_ray0 (by omega), hst.shape.tail_pt r]
  have h0 : (h.sideCut hst).core.pt 0 = f a + shiftPt P i j 1 := by
    rw [h.sideCut_pt hst (Nat.zero_le _), sideFn_R1 (Nat.zero_le _)]; simp
  unfold TwoEndedCut.X0 TwoEndedCut.y0
  rw [h0]
  have hc : (h.sideCut hst).d0.coefficient = -1 := rfl
  rw [hc]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, neg_neg]; ring

theorem IsShield.sideCut_cutPt_end (h : IsShield S P i j k)
    (hst : OrdinaryState h m₀ u m v s a f) (r : ℕ) :
    (h.sideCut hst).cutPt ((sideLen k u m v a : ℤ) + r) = h.cut.cutPt (h.cut.m + r) := by
  rw [(h.sideCut hst).cutPt_ray1 (by rw [h.sideCut_m]; omega), h.cut.cutPt_ray1 (by omega)]
  have hL : (h.sideCut hst).core.pt (h.sideCut hst).m = (h.cut.X1, h.cut.y1) := by
    rw [h.sideCut_m, h.sideCut_pt hst le_rfl, sideFn_L hst]
  unfold TwoEndedCut.X1 TwoEndedCut.y1
  rw [hL]
  have hc : (h.sideCut hst).d1.coefficient = 1 := rfl
  have hc' : h.cut.d1.coefficient = 1 := rfl
  rw [hc, hc', h.sideCut_m]
  refine Prod.ext rfl ?_
  simp only [TwoEndedCut.y1]
  ring

theorem IsShield.cutPt_embPt (h : IsShield S P i j k) {t : ℕ} (h1 : 4 * i + 2 ≤ t)
    (h2 : t ≤ 4 * k + 2) : h.cut.cutPt ((t - (4 * i + 2) : ℕ) : ℤ) = embPt P t :=
  h.cutPt_walk h1 h2

/-- Points of `h_n`: `f + w`, `E[P_{u..m}] + w`, `E[P_{v..k}] ∪ [P_k, l^k(0)]`, or the north
tail `l^k` of `c` above `l^k(0)`. -/
theorem IsShield.sideCut_onCut (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f)
    {x : Point} (hx : (h.sideCut hst).OnCut x) :
    (∃ z : ℤ, z ≤ 0 ∧ x = f z + shiftPt P i j 1) ∨
      (∃ t, 4 * u ≤ t ∧ t ≤ 4 * m ∧ x = embPt P t + shiftPt P i j 1) ∨
      (∃ t, 4 * v ≤ t ∧ t ≤ 4 * k + 2 ∧ x = embPt P t) ∨
      (∃ r : ℕ, 1 ≤ r ∧ x = h.cut.cutPt (h.cut.m + r)) := by
  obtain ⟨t, rfl⟩ := hx
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
    exact Or.inl ⟨a - r, by have := hst.shape.cutoff_nonpos; omega, h.sideCut_cutPt_neg hst r⟩
  rcases le_or_gt t (sideLen k u m v a) with hL | hL
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hn : n ≤ sideLen k u m v a := by exact_mod_cast hL
    rw [h.sideCut_cutPt_core hst hn]
    unfold sideLen at hn
    rcases le_or_gt n (-a).toNat with h1 | h1
    · exact Or.inl ⟨a + n, by omega, sideFn_R1 h1⟩
    rcases le_or_gt n ((-a).toNat + 4 * (m - u)) with h2 | h2
    · exact Or.inr (Or.inl ⟨_, by omega, by omega, sideFn_R2 hst h1.le h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, by omega, by omega, sideFn_R3 hst h2.le⟩))
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (sideLen k u m v a : ℤ) + r :=
      ⟨(t - sideLen k u m v a).toNat, by omega⟩
    exact Or.inr (Or.inr (Or.inr ⟨r, by omega, h.sideCut_cutPt_end hst r⟩))

/-- **H2 + H3 ⇒ `f + P_iP_j` is strictly right of `c`** (mrw. 2052–2055).  Its south tail
`L_{m₀} + (s+1)·P_iP_j` lies east of `l^i` and avoids `c` (H3), so it is strictly right
(G1.18-cal); the finite part avoids `c` (H3) and keeps the parity (G1.6). -/
theorem OrdinaryState.fw_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {z : ℤ} (hz : z ≤ 0) :
    h.cut.StrictRight (f z + shiftPt P i j 1) := by
  have hv := h.vector_east
  have heast := hm.eligible.east
  have hcut := hst.shape.cutoff_nonpos
  have htail : ∀ r : ℕ, h.cut.StrictRight (f (a - r) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight h.cut rfl rfl ?_ ?_
    · rw [h.cut_X0, hst.shape.tail_pt r]
      simp only [Prod.fst_add]
      rw [hst.shape.fa_fst]
      have : 0 ≤ (s : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
        mul_nonneg (by positivity) (by omega)
      simp only [shiftPt]
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j 1).1, (f (a - r) + shiftPt P i j 1).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [hst.shape.tail_pt r, hst.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hst.sep1 (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j 1)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      have := hst.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := h.cut.pointParity_walk (fun r => f (a + r) + shiftPt P i j 1) n hstep
      (fun r hr => hst.sep1 (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hst.sep1 hz, by rw [hpar]; exact h0.2⟩

/-- The reversed translated interval `E[P_{u..m}] + w` (core parameters `[A, A + M)`) is
strictly right of `c` (H4: it meets `c` only at its end `P_v`). -/
theorem OrdinaryState.R2_strictRight {h : IsShield S P i j k} (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) {n : ℕ} (h1 : (-a).toNat ≤ n)
    (h2 : n < (-a).toNat + 4 * (m - u)) :
    h.cut.StrictRight (sideFn P i j k u m v a f n) := by
  have hk := h.lt_len
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have hoff : ∀ r ≤ n - (-a).toNat, ¬h.cut.OnCut (sideFn P i j k u m v a f ((-a).toNat + r)) := by
    intro r hr hon
    rw [sideFn_R2 hst (by omega) (by omega)] at hon
    have hx := hst.contact.cut_once _ ⟨_, by omega, by omega, rfl⟩ hon
    rw [← hst.uv, ← embPt_tile P (by omega)] at hx
    have := embPt_inj P (by omega) (by omega) (add_right_cancel hx)
    omega
  have hpar := h.cut.pointParity_walk (fun r => sideFn P i j k u m v a f ((-a).toNat + r))
    (n - (-a).toNat) (fun r hr => sideFn_step hst _ (by unfold sideLen; omega)) hoff
    (n - (-a).toNat) le_rfl
  simp only [add_zero] at hpar
  rw [show (-a).toNat + (n - (-a).toNat) = n by omega] at hpar
  have h0 : sideFn P i j k u m v a f (-a).toNat = f 0 + shiftPt P i j 1 := by
    rw [sideFn_R1 le_rfl, show a + ((-a).toNat : ℤ) = 0 by have := hst.toNat_cutoff; omega]
  rw [h0] at hpar
  have hoffn := hoff (n - (-a).toNat) le_rfl
  rw [show (-a).toNat + (n - (-a).toNat) = n by omega] at hoffn
  exact ⟨hoffn, by rw [hpar]; exact (hst.fw_strictRight hm le_rfl).2⟩

/-- **Row 36d, edge containment (NEW-7 producer)**: every cut edge of `h_n` is a cut edge of
`c` or has both flanking cells right of `c` (the hypothesis of G1.11). -/
theorem IsShield.sideCut_inClosedRight (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) : h.cut.CurveInClosedRight (h.sideCut hst) := by
  rintro e ⟨t, he⟩
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  have hR : ∀ p q, e.Traverses p q → h.cut.StrictRight q → h.cut.RightEdge e := by
    intro p q hpq hq
    obtain ⟨f1, f2, -⟩ := h.cut.flank_parity_of_offcut hpq hq.1
    exact Or.inr ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2,
      by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2⟩
  have hswap : e.Traverses ((h.sideCut hst).cutPt (t + 1)) ((h.sideCut hst).cutPt t) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  rcases lt_or_ge t ((-a).toNat : ℤ) with h1 | h1
  · apply hR _ _ he
    rcases le_or_gt (t + 1) 0 with h2 | h2
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, t + 1 = -(r : ℤ) := ⟨(-(t + 1)).toNat, by omega⟩
      rw [hr, h.sideCut_cutPt_neg hst]
      exact hst.fw_strictRight hm (by omega)
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, t + 1 = n := ⟨(t + 1).toNat, by omega⟩
      rw [hn, h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R1 (by omega)]
      exact hst.fw_strictRight hm (by omega)
  rcases lt_or_ge t (((-a).toNat + 4 * (m - u) : ℕ) : ℤ) with h2 | h2
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    apply hR _ _ hswap
    rw [hn, h.sideCut_cutPt_core hst (by unfold sideLen; omega)]
    exact hst.R2_strictRight hm (by omega) (by omega)
  rcases lt_or_ge t (sideLen k u m v a : ℤ) with h3 | h3
  · left
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hnL : n < sideLen k u m v a := by omega
    unfold sideLen at hnL
    refine ⟨((4 * v + (n - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ), ?_⟩
    rw [h.cutPt_embPt (by omega) (by omega),
      show (((4 * v + (n - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ) + 1) =
        ((4 * v + (n + 1 - (-a).toNat - 4 * (m - u)) - (4 * i + 2) : ℕ) : ℤ) by omega,
      h.cutPt_embPt (by omega) (by omega)]
    have e1 := h.sideCut_cutPt_core hst (n := n) (by unfold sideLen; omega)
    have e2 := h.sideCut_cutPt_core hst (n := n + 1) (by unfold sideLen; omega)
    rw [sideFn_R3 hst (by omega)] at e1 e2
    rw [hn, e1, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, e2] at he
    exact he
  · left
    obtain ⟨r, hr⟩ : ∃ r : ℕ, t = (sideLen k u m v a : ℤ) + r :=
      ⟨(t - sideLen k u m v a).toNat, by omega⟩
    refine ⟨h.cut.m + r, ?_⟩
    rw [hr, h.sideCut_cutPt_end hst,
      show (sideLen k u m v a : ℤ) + r + 1 = (sideLen k u m v a : ℤ) + ((r + 1 : ℕ) : ℤ) by
        push_cast; ring, h.sideCut_cutPt_end hst] at he
    rw [show ((h.cut.m : ℤ) + r + 1) = (h.cut.m : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring]
    exact he

/-- **Row 36d** (I4, mrw. 2016–2097; F2 §1.1).  `H_n ⊆ C`, and a micro point of
`E[P_{i+1..k}]` lies in `H_n` iff it lies in `E[P_{v..k}]`. -/
theorem IsShield.side_facts (h : IsShield S P i j k) (hm : IsDominant P i j k m₀)
    (hst : OrdinaryState h m₀ u m v s a f) :
    (∀ x, (h.sideCut hst).ClosedRight x → h.cut.ClosedRight x) ∧
      ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k →
        ((h.sideCut hst).ClosedRight (embPt P t) ↔ 4 * v ≤ t) := by
  have hk := h.lt_len
  have hlo := hst.contact.lo
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  have ha := hst.toNat_cutoff
  set σ := h.sideCut hst
  -- a cell left of both cuts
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
  refine ⟨nest.2.2.1, fun t h1 h2 => ⟨fun hR => ?_, fun hv => ?_⟩⟩
  · by_contra hlt
    push_neg at hlt
    have hon : h.cut.OnCut (embPt P t) := h.onCut_embPt (by omega) (by omega)
    have hnot : ¬σ.OnCut (embPt P t) := by
      intro hs
      rcases h.sideCut_onCut hst hs with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | ⟨t', h1', h2', e⟩ |
          ⟨r, hr, e⟩
      · exact hst.sep1 hz (e ▸ hon)
      · have hx := hst.contact.cut_once _ ⟨t', h1', h2', e⟩ hon
        rw [← embPt_tile P (by omega)] at hx
        have := embPt_inj P (by omega) (by omega) hx
        omega
      · have := embPt_inj P (by omega) (by omega) e
        omega
      · rw [← h.cutPt_embPt (by omega) (by omega)] at e
        have := h.cut.cutPt_injective e
        rw [h.cut_m] at this
        omega
    have hL := nest.2.2.2.2 _ hon hnot
    rcases hR with hR | hR
    · exact hnot hR
    · have e := hL.2.symm.trans hR.2
      have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
      exact hz _ e
  · left
    refine ⟨((((-a).toNat + 4 * (m - u) + (t - 4 * v)) : ℕ) : ℤ), ?_⟩
    rw [h.sideCut_cutPt_core hst (by unfold sideLen; omega), sideFn_R3 hst (by omega)]
    congr 1
    omega

end Cut

end MRW20
end Tile
