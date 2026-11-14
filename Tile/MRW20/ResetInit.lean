/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.CaseBReset
import Tile.MRW20.Init

/-!
# MRW20 Lemma 3.1, row 36j: the completed reset at a later curve

MRW20 PLAN v10 §2 row **36j** (mrw. 2327–2359; F2 §1.5 and §2; the source analysis §1.6 steps 3–9).  The
completed reset at a partial state `(M, f)` (H1–H3) is Claim 3.15 (`Init.claim315`) with the
cut `g = IsShield.stateCut` of `(M, f)` in place of the initial cut `c^{m₀}`.

Piece 3 (this section): the cut `g` lies in the workspace `C` and a micro point of
`E[P_{i+1..k}]` is in the closed right shore of `g` iff its index is at least `4M`
(`IsShield.stateCut_facts`; the analogue of `IsShield.side_facts` for `h_n`).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Nest

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- `c` at `l^k(0)` and above: `c.cutPt (c.m + r) = (X1, y1 + r)`. -/
theorem IsShield.cut_cutPt_end (h : IsShield S P i j k) (r : ℕ) :
    h.cut.cutPt (h.cut.m + r) = (h.cut.X1, h.cut.y1 + r) := by
  rw [h.cut.cutPt_ray1 (by omega)]
  have hc : h.cut.d1.coefficient = 1 := rfl
  rw [hc]
  refine Prod.ext rfl ?_
  dsimp only; ring

/-- **Row 36j.**  From the core position of `P_M` on, the cut `g` of a partial state is the
cut `c` shifted by `(-a) − (4M − 4i − 2)` parameters. -/
theorem IsShield.stateCut_cutPt_shift (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    {t : ℤ} (ht : ((-a).toNat : ℤ) ≤ t) :
    (h.stateCut hps).cutPt t =
      h.cut.cutPt (t - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ)) := by
  have hk := h.lt_len
  have hlo := hps.shape.m_lo
  have hMk := hps.shape.m_hi
  rcases le_or_gt t (stateLen k M a) with hL | hL
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    have hn : n ≤ stateLen k M a := by exact_mod_cast hL
    unfold stateLen at hn
    rw [h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R2 hps (by omega),
      show ((n : ℤ) - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ)) =
        (((4 * M + (n - (-a).toNat)) - (4 * i + 2) : ℕ) : ℤ) by omega,
      h.cutPt_embPt (by omega) (by omega)]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (stateLen k M a : ℤ) + r :=
      ⟨(t - stateLen k M a).toNat, by omega⟩
    rw [h.stateCut_cutPt_end hps r,
      show (stateLen k M a : ℤ) + r - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ) =
        (h.cut.m : ℤ) + r by rw [h.cut_m]; unfold stateLen; omega,
      h.cut_cutPt_end]

/-- `f z` with `z < 0` is strictly right of `c` (H2). -/
theorem PartialState.f_strictRight {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f)
    {z : ℤ} (hz : z < 0) : h.cut.StrictRight (f z) := by
  obtain ⟨hcr, hiff⟩ := hps.inC z hz.le
  have hoff : ¬h.cut.OnCut (f z) := fun hon => by have := hiff.mp hon; omega
  rcases hcr with hon | hr
  · exact absurd hon hoff
  · exact hr

/-- The parameters `t < (-a)` of `g` are the points `f (a + t)` of the curve. -/
theorem IsShield.stateCut_cutPt_f (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    {t : ℤ} (ht : t ≤ ((-a).toNat : ℤ)) : (h.stateCut hps).cutPt t = f (a + t) := by
  have ha := hps.toNat_cutoff
  rcases le_or_gt t 0 with h0 | h0
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, t = -(r : ℤ) := ⟨(-t).toNat, by omega⟩
    rw [hr, h.stateCut_cutPt_neg hps r]
    congr 1
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
    rw [hn, h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R1 (by omega)]

/-- **Row 36j, edge containment** (the hypothesis of G1.11 for `g`): every cut edge of `g` is a
cut edge of `c` or has both flanking cells right of `c`. -/
theorem IsShield.stateCut_inClosedRight (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) : h.cut.CurveInClosedRight (h.stateCut hps) := by
  rintro e ⟨t, he⟩
  have ha := hps.toNat_cutoff
  have hR : ∀ p q, e.Traverses p q → h.cut.StrictRight q → h.cut.RightEdge e := by
    intro p q hpq hq
    obtain ⟨f1, f2, -⟩ := h.cut.flank_parity_of_offcut hpq hq.1
    exact Or.inr ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hq.2,
      by unfold TwoEndedCut.RightCell; rw [f2]; exact hq.2⟩
  have hswap : e.Traverses ((h.stateCut hps).cutPt (t + 1)) ((h.stateCut hps).cutPt t) := by
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  rcases lt_or_ge t ((-a).toNat : ℤ) with h1 | h1
  · apply hR _ _ hswap
    rw [h.stateCut_cutPt_f hps h1.le]
    exact hps.f_strictRight (by omega)
  · left
    refine ⟨t - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ), ?_⟩
    rw [h.stateCut_cutPt_shift hps h1, h.stateCut_cutPt_shift hps (by omega),
      show t + 1 - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ) =
        t - ((-a).toNat : ℤ) + ((4 * M - (4 * i + 2) : ℕ) : ℤ) + 1 by ring] at he
    exact he

/-- A micro point `4(i+1) ≤ t < 4M` of `E[P]` is not on `g`. -/
theorem IsShield.stateCut_not_onCut_embPt (h : IsShield S P i j k)
    (hps : PartialState h m₀ M s a f) {t : ℕ} (h1 : 4 * (i + 1) ≤ t) (h2 : t < 4 * M) :
    ¬(h.stateCut hps).OnCut (embPt P t) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  intro hs
  rw [h.stateCut_onCut_iff] at hs
  rcases hs with ⟨z, hz, e⟩ | ⟨t', h1', h2', e⟩ | hr
  · have hon : h.cut.OnCut (f z) := by rw [e]; exact h.onCut_embPt (by omega) (by omega)
    have hz0 := (hps.inC z hz).2.mp hon
    rw [hz0, hps.f0] at e
    have := embPt_inj P (by omega) (by omega) e
    omega
  · have := embPt_inj P (by omega) (by omega) e
    omega
  · rw [onOpenRay_north_iff, h.glueMid_eq] at hr
    exact h.embPt_not_north (by omega) (by omega) hr.1 hr.2

/-- **Row 36j, piece 3** (the analogue of `IsShield.side_facts` for the cut `g` of a partial
state; mrw. 2340–2359).  `G ⊆ C` (with `G` the closed right shore of `g`), the strict left side
of `c` is strictly left of `g`, and a micro point of `E[P_{i+1..k}]` is in `G` iff its index is
at least `4M`; below `4M` it is strictly left of `g`. -/
theorem IsShield.stateCut_facts (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (∀ x, (h.stateCut hps).ClosedRight x → h.cut.ClosedRight x) ∧
      (∀ x, h.cut.StrictLeft x → (h.stateCut hps).StrictLeft x) ∧
      (∀ t, 4 * (i + 1) ≤ t → t < 4 * M → (h.stateCut hps).StrictLeft (embPt P t)) ∧
      ∀ t, 4 * (i + 1) ≤ t → t ≤ 4 * k →
        ((h.stateCut hps).ClosedRight (embPt P t) ↔ 4 * M ≤ t) := by
  have hk := h.lt_len
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  set σ := h.stateCut hps with hσ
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
  have nest := h.cut.g1_11 σ hmix hmixs (h.stateCut_inClosedRight hps) _ hwc hws
  have hleft : ∀ t, 4 * (i + 1) ≤ t → t < 4 * M → σ.StrictLeft (embPt P t) := fun t h1 h2 =>
    nest.2.2.2.2 _ (h.onCut_embPt (by omega) (by omega)) (h.stateCut_not_onCut_embPt hps h1 h2)
  refine ⟨nest.2.2.1, nest.2.1, hleft, fun t h1 h2 => ⟨fun hR => ?_, fun hv => ?_⟩⟩
  · refine (Nat.lt_or_ge t (4 * M)).resolve_left fun hlt => ?_
    have hL := hleft t h1 hlt
    rcases hR with hR | hR
    · exact hL.1 hR
    · have e := hL.2.symm.trans hR.2
      have hz : ∀ x : ZMod 2, x ≠ x + 1 := by decide
      exact hz _ e
  · exact Or.inl ((h.stateCut_onCut_iff hps _).mpr (Or.inr (Or.inl ⟨t, hv, by omega, rfl⟩)))

end Nest

/-! ## Piece 1: the route visits `P_M` (Claim 3.15's first paragraph at a later curve) -/

section Visit

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- Micro points of `E[P]` lie on tile rows or tile columns. -/
theorem embPt_lattice (P : TypedPath 2 S.glue.interactionLaw) {t : ℕ}
    (ht : t / 4 + 1 < P.nodes.length) : (embPt P t).1 % 4 = 0 ∨ (embPt P t).2 % 4 = 0 := by
  rw [embPt_div P ht]
  rcases segPt_cases (pathPos_adjacent P ht) with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
    rw [e] <;> dsimp only <;> omega

theorem shiftPt_lattice (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) (q : ℤ) {x : Point}
    (hx : x.1 % 4 = 0 ∨ x.2 % 4 = 0) :
    (x + shiftPt P i j q).1 % 4 = 0 ∨ (x + shiftPt P i j q).2 % 4 = 0 := by
  obtain ⟨c1, c2, hc⟩ : ∃ c1 c2 : ℤ, shiftPt P i j q = (4 * c1, 4 * c2) := ⟨_, _, rfl⟩
  rw [hc]; simp only [Prod.fst_add, Prod.snd_add]; omega

/-- **H1 consequence.**  Every point of `f` lies on a tile row or a tile column (the tail is on
a tile column; every piece is a translate of `E[P]` by a multiple of `4·P_iP_j`). -/
theorem PartialState.f_lattice {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f)
    {z : ℤ} (hz : z ≤ 0) : (f z).1 % 4 = 0 ∨ (f z).2 % 4 = 0 := by
  have hk := h.lt_len
  rcases le_or_gt z a with hza | hza
  · rw [show z = a - ((a - z).toNat : ℕ) by omega, hps.shape.tail]
    exact shiftPt_lattice P i j _ (Or.inl (by simp only [domRayPt]; omega))
  obtain ⟨N, b, p, q, r, rev, hb0, hbN, hl⟩ := hps.shape.pieces
  have key : ∀ l ≤ N, ∀ z, a < z → z ≤ b l → (f z).1 % 4 = 0 ∨ (f z).2 % 4 = 0 := by
    intro l
    induction l with
    | zero => intro _ z h1 h2; rw [hb0] at h2; omega
    | succ l ih =>
      intro hlN z h1 h2
      rcases le_or_gt z (b l) with h3 | h3
      · exact ih (by omega) z h1 h3
      obtain ⟨hp1, hpq, hqk, hbs, hpc⟩ := hl l (by omega)
      have hn : (z - b l).toNat ≤ 4 * (q l - p l) := by omega
      rw [show z = b l + (((z - b l).toNat : ℕ) : ℤ) by omega, hpc _ hn]
      exact shiftPt_lattice P i j _ (embPt_lattice P (by split_ifs <;> omega))
  exact key N le_rfl z hza (by rw [hbN]; exact hz)

theorem scale4_back_fwd (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    scale4Position (backShift P i j) + scale4Position (fwdShift P i j) = (0, 0) := by
  simp only [scale4Position, backShift, fwdShift, Pi.sub_apply, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem shiftPt_one_fwd (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j ((1 : ℕ) : ℤ) = scale4Position (fwdShift P i j) := by
  simp only [shiftPt, scale4Position, fwdShift, Pi.sub_apply, Nat.cast_one, one_mul]

theorem scale4_back_translate (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ)
    (X : Position 2) : scale4Position (Position.translate (backShift P i j) X) +
      scale4Position (fwdShift P i j) = scale4Position X := by
  simp only [scale4Position, Position.translate, backShift, fwdShift, Pi.add_apply,
    Pi.sub_apply, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- **Route micro points.**  A micro point of the walk along `r` is a micro point of
`E[P_{i+1..k}]` or of `E[P_{j+1..k}] − P_iP_j`. -/
theorem route_walk_cls (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * ((route h).length - 1)) :
    ∃ τ, 4 * (i + 1) ≤ τ ∧ τ ≤ 4 * k ∧
      (walkPt (rv (route h)) 0 t = embPt P τ ∨
        walkPt (rv (route h)) 0 t + scale4Position (fwdShift P i j) = embPt P τ) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr (route_ne_nil h)
  have hBF := scale4_back_fwd P i j
  by_cases hl : t % 4 = 0
  · have hc : t / 4 < (route h).length := by omega
    rw [walkPt_of_mod hl, zero_add]
    have hmem : rv (route h) (t / 4) ∈ route h := by rw [rv_eq hc]; exact List.getElem_mem hc
    obtain ⟨hv, hne⟩ := hvert _ hmem
    rcases hv with e | ⟨n, h1, h2, e⟩ | ⟨n, h1, h2, e⟩
    · exact absurd e hne
    · exact ⟨4 * n, by omega, by omega, Or.inl (by rw [e, embPt_tile P (by omega)])⟩
    · refine ⟨4 * n, by omega, by omega, Or.inr ?_⟩
      rw [e, scale4_back_translate, embPt_tile P (by omega)]
  · have hc : t / 4 + 1 < (route h).length := by omega
    have he := List.isChain_iff_getElem.mp hch (t / 4) hc
    rw [← rv_eq (by omega), ← rv_eq hc] at he
    have hm1 : rv (route h) (t / 4) ∈ route h := by rw [rv_eq (by omega)]; exact List.getElem_mem _
    have hm2 : rv (route h) (t / 4 + 1) ∈ route h := by rw [rv_eq hc]; exact List.getElem_mem _
    unfold walkPt
    rw [zero_add]
    rcases bond_cases h he (hvert _ hm1).2 (hvert _ hm2).2 with
      ⟨n, h1, h2, ⟨hy, hx⟩ | ⟨hy, hx⟩⟩ | ⟨n, h1, h2, ⟨hy, hx⟩ | ⟨hy, hx⟩⟩
    · refine ⟨4 * n + t % 4, by omega, by omega, Or.inl ?_⟩
      rw [hy, hx, embPt_bond P (by omega) (by omega)]
    · refine ⟨4 * n + (4 - t % 4), by omega, by omega, Or.inl ?_⟩
      rw [hy, hx, segPt_rev _ _ (by omega), embPt_bond P (by omega) (by omega)]
    · refine ⟨4 * n + t % 4, by omega, by omega, Or.inr ?_⟩
      rw [hy, hx, segPt_translate, add_assoc, hBF, embPt_bond P (by omega) (by omega)]
      simp
    · refine ⟨4 * n + (4 - t % 4), by omega, by omega, Or.inr ?_⟩
      rw [hy, hx, segPt_translate, add_assoc, hBF, segPt_rev _ _ (by omega),
        embPt_bond P (by omega) (by omega)]
      simp

/-- A tile point on the route walk is a route vertex. -/
theorem route_walk_tile (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * ((route h).length - 1))
    {X : Position 2} (e : walkPt (rv (route h)) 0 t = scale4Position X) : X ∈ route h := by
  have hk := h.lt_len
  have hik := h.lt_ik
  obtain ⟨-, hch, -, -⟩ := route_facts h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr (route_ne_nil h)
  by_cases hl : t % 4 = 0
  · have hc : t / 4 < (route h).length := by omega
    rw [walkPt_of_mod hl, zero_add, rv_eq hc] at e
    rw [← scale4Position_injective e]; exact List.getElem_mem hc
  · exfalso
    have hc : t / 4 + 1 < (route h).length := by omega
    have he := List.isChain_iff_getElem.mp hch (t / 4) hc
    rw [← rv_eq (by omega), ← rv_eq hc] at he
    unfold walkPt at e
    rw [zero_add] at e
    exact segPt_interior_ne (GraphEdge.adjacent hk he hik) (by omega) (by omega) X e

/-- Points `(X, y)` of the column of `l^k` with `y ≥ l^k(0).y` are on `c`. -/
theorem IsShield.onCut_kcol (h : IsShield S P i j k) {y : ℤ} (hy : (glueMid P k).2 ≤ y) :
    h.cut.OnCut ((glueMid P k).1, y) := by
  rw [h.glueMid_eq] at hy ⊢
  rcases eq_or_lt_of_le hy with e | hlt
  · dsimp only at e
    rw [← e, ← h.cut_end]
    exact h.onCut_embPt (by have := h.lt_ik; omega) le_rfl
  · exact h.onCut_north hlt

/-- **Row 36j, piece 1** (mrw. 2340–2346; the source analysis §2.1–2.2).  For a partial state `(M, f)` with
`i + 1 < M`, the route `r` passes through `pos(P_M)`.  The walk along `r` and its terminal half
segment starts strictly left of `g` (`stateCut_facts`) and ends on the north tail; at the first
contact it is on `f`, where H2/H3 leave only `f 0 = pos(P_M)` (a translated route point plus
`P_iP_j` would be a point of `f + P_iP_j` on `c`; the terminal half segment is off the tile
rows and columns that carry `f`), or on the common arc of `c` and `g` beyond `P_M`, excluded by
G1.12 exactly as in `Init.m0_mem_route`. -/
theorem IsShield.stateM_mem_route (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    (hiM : i + 1 < M) : pathPos P M ∈ route h := by
  classical
  have hk := h.lt_len
  have hik := h.lt_ik
  have hMk := hps.shape.m_hi
  have ha := hps.toNat_cutoff
  obtain ⟨-, -, hleft, -⟩ := h.stateCut_facts hps
  have hqne := route_ne_nil h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr hqne
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  have hadm := qStar_admissible h
  have hlastq : (route h).getLast? = some (rv (route h) ((route h).length - 1)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), rv_eq (by omega)]
  have hlast : lastPos (qStar h) = rv (route h) ((route h).length - 1) := by
    unfold lastPos
    rw [qStar_eq_cons h]
    obtain ⟨y, q', hq'⟩ := List.exists_cons_of_ne_nil hqne
    rw [hq'] at hlastq ⊢
    rw [List.getLast?_cons_cons, hlastq]; rfl
  set q := route h with hq
  set N := q.length - 1 with hN
  set L := rv q N with hL
  have hadj : ∀ c, c < N → Adjacent (rv q c) (rv q (c + 1)) := fun c hc => by
    rw [rv_eq (by omega), rv_eq (by omega)]
    exact GraphEdge.adjacent hk (List.isChain_iff_getElem.mp hch c (by omega)) hik
  obtain ⟨hT1, hT2⟩ := hadm.terminal
  rw [hlast] at hT1 hT2
  set X := (glueMid P k).1 with hX
  set Y := (glueMid P k).2 with hY
  set σ : ℤ := if X = 4 * L 0 + 2 then 1 else -1 with hσ
  have hσX : X = 4 * L 0 + 2 * σ ∧ (σ = 1 ∨ σ = -1) := by
    by_cases hx : X = 4 * L 0 + 2
    · rw [hσ, if_pos hx]; exact ⟨by omega, Or.inl rfl⟩
    · rw [hσ, if_neg hx]; exact ⟨by omega, Or.inr rfl⟩
  let β : ℕ → Point := fun t =>
    if t ≤ 4 * N then walkPt (rv q) 0 t else (4 * L 0 + σ * ((t - 4 * N : ℕ) : ℤ), 4 * L 1)
  have hβw : ∀ t, t ≤ 4 * N → β t = walkPt (rv q) 0 t := fun t ht => if_pos ht
  have hβt : ∀ t, 4 * N < t → β t = (4 * L 0 + σ * ((t - 4 * N : ℕ) : ℤ), 4 * L 1) :=
    fun t ht => if_neg (by omega)
  have hβN : β (4 * N) = (4 * L 0, 4 * L 1) := by
    rw [hβw _ le_rfl, walkPt_of_mod (by omega), zero_add, Nat.mul_div_cancel_left _ (by norm_num)]
    rfl
  have hstep : ∀ t < 4 * N + 2, UnitStep (β t) (β (t + 1)) := by
    intro t ht
    by_cases h1 : t + 1 ≤ 4 * N
    · rw [hβw _ (by omega), hβw _ h1]
      exact walkPt_unitStep (by simpa only [zero_add] using hadj (t / 4) (by omega))
    · by_cases h2 : t = 4 * N
      · subst h2
        rw [hβN, hβt _ (by omega), show 4 * N + 1 - 4 * N = 1 by omega]
        unfold UnitStep
        rcases hσX.2 with e | e <;> rw [e] <;> push_cast <;> omega
      · rw [hβt _ (by omega), hβt _ (by omega), show t = 4 * N + 1 by omega,
          show 4 * N + 1 - 4 * N = 1 by omega, show 4 * N + 1 + 1 - 4 * N = 2 by omega]
        unfold UnitStep
        rcases hσX.2 with e | e <;> rw [e] <;> push_cast <;> omega
  set κ := h.stateCut hps with hκ
  -- the start is strictly left of `g`
  have hβ0 : β 0 = scale4Position (pathPos P (i + 1)) := by
    rw [hβw _ (Nat.zero_le _), walkPt_of_mod (by norm_num), zero_add, Nat.zero_div]
    obtain ⟨rest, hr⟩ := route_head h
    rw [hq, hr]; rfl
  have hS : κ.StrictLeft (β 0) := by
    rw [hβ0, ← embPt_tile P (by omega)]; exact hleft _ le_rfl (by omega)
  -- the end is on the north tail of `g`
  have hg := h.glueMid_eq
  have hXc : X = h.cut.X1 := by rw [hX, hg]
  have hYc : Y = h.cut.y1 := by rw [hY, hg]
  have hend : κ.OnCut (β (4 * N + 2)) := by
    rw [hβt _ (by omega), show 4 * N + 2 - 4 * N = 2 by omega]
    refine ⟨(stateLen k M a : ℤ) + ((4 * L 1 - Y).toNat : ℕ), ?_⟩
    rw [h.stateCut_cutPt_end hps]
    refine Prod.ext ?_ ?_
    · show h.cut.X1 = _
      push_cast; omega
    · show h.cut.y1 + (((4 * L 1 - Y).toNat : ℕ) : ℤ) = 4 * L 1
      omega
  -- the first contact
  have hex : ∃ t, t ≤ 4 * N + 2 ∧ κ.OnCut (β t) := ⟨_, le_rfl, hend⟩
  set ts := Nat.find hex with hts
  obtain ⟨hts1, hts2⟩ : ts ≤ 4 * N + 2 ∧ κ.OnCut (β ts) := Nat.find_spec hex
  have hmin : ∀ t, t < ts → ¬κ.OnCut (β t) := fun t ht hc =>
    Nat.find_min hex ht ⟨by omega, hc⟩
  have hts0 : 0 < ts := by
    rcases Nat.eq_zero_or_pos ts with e | e
    · exact absurd (e ▸ hts2) hS.1
    · exact e
  have hp : κ.StrictLeft (β (ts - 1)) := by
    have hw := κ.pointParity_walk β (ts - 1)
      (fun t ht => hstep t (by omega)) (fun t ht => hmin t (by omega)) (ts - 1) le_rfl
    exact ⟨hmin _ (by omega), by rw [hw]; exact hS.2⟩
  -- terminal points are off the tile columns
  have hterm : 4 * N < ts → ∀ X' : Position 2, β ts ≠ scale4Position X' := by
    intro hlt X' e
    rw [hβt _ hlt] at e
    have e1 := congrArg Prod.fst e
    simp only [scale4Position] at e1
    have : ts - 4 * N = 1 ∨ ts - 4 * N = 2 := by omega
    rcases this with e5 | e5 <;> rw [e5] at e1 <;> rcases hσX.2 with e' | e' <;> rw [e'] at e1 <;>
      push_cast at e1 <;> omega
  -- a tile contact `P_M` is a route vertex
  have htile : β ts = scale4Position (pathPos P M) → pathPos P M ∈ q := by
    intro e
    by_cases hw : ts ≤ 4 * N
    · rw [hβw _ hw] at e; exact route_walk_tile h hw e
    · exact absurd e (hterm (by omega) _)
  -- contact on `f`
  have onF : ∀ z, z ≤ 0 → f z = β ts → pathPos P M ∈ q := by
    intro z hz e
    have hon0 : h.cut.OnCut (f z) → pathPos P M ∈ q := by
      intro hon
      have hz0 := (hps.inC z hz).2.mp hon
      rw [hz0, hps.shape.endpoint] at e
      exact htile e.symm
    by_cases hw : ts ≤ 4 * N
    · obtain ⟨τ, h1, h2, hτ | hτ⟩ := route_walk_cls h hw
      · apply hon0
        rw [e, hβw _ hw, hτ]; exact h.onCut_embPt (by omega) (by omega)
      · exfalso
        have := (hps.sep 1 le_rfl).2 z hz
        rw [shiftPt_one_fwd, e, hβw _ hw, hτ] at this
        exact this (h.onCut_embPt (by omega) (by omega))
    · exfalso
      rcases (by omega : ts = 4 * N + 1 ∨ ts = 4 * N + 2) with e5 | e5
      · rcases eq_or_lt_of_le hz with hz0 | hz0
        · rw [hz0, hps.shape.endpoint] at e
          exact hterm (by omega) _ e.symm
        have hb : β ts = (4 * L 0 + σ, 4 * L 1) := by
          rw [hβt _ (by omega), e5, show 4 * N + 1 - 4 * N = 1 by omega]; push_cast; ring_nf
        rw [hb] at e
        -- both neighbours of `f z` on `f` are `(4L₀ + 2σ, 4L₁)`
        have nb : ∀ z', z' ≤ 0 → UnitStep (f z) (f z') → f z' = (4 * L 0 + 2 * σ, 4 * L 1) := by
          intro z' hz' hst
          have hlat := hps.f_lattice hz'
          rw [e] at hst
          unfold UnitStep at hst
          have hc : (f z').2 = 4 * L 1 ∧ ((f z').1 = 4 * L 0 ∨ (f z').1 = 4 * L 0 + 2 * σ) := by
            rcases hσX.2 with e' | e' <;> rw [e'] at hst ⊢ <;> dsimp only at hst <;> omega
          rcases hc.2 with h0 | h0
          · exfalso
            refine hmin (4 * N) (by omega) ?_
            rw [hβN, show ((4 * L 0, 4 * L 1) : Point) = f z' from Prod.ext h0.symm hc.1.symm]
            exact (h.stateCut_onCut_iff hps _).mpr (Or.inl ⟨z', hz', rfl⟩)
          · exact Prod.ext h0 hc.1
        have e1 := nb (z + 1) (by omega) (hps.shape.step z hz0)
        have e2 := nb (z - 1) (by omega) (by
          have := hps.shape.step (z - 1) (by omega)
          rw [show z - 1 + 1 = z by ring] at this
          unfold UnitStep at this ⊢; omega)
        have := hps.shape.simple _ _ (by omega) (by omega) (e1.trans e2.symm)
        omega
      · apply hterm (by omega) (pathPos P M)
        have hon : h.cut.OnCut (f z) := by
          rw [e, hβt _ (by omega), e5, show 4 * N + 2 - 4 * N = 2 by omega]
          have : (4 * L 0 + σ * ((2 : ℕ) : ℤ)) = X := by push_cast; omega
          rw [this]; exact h.onCut_kcol (by omega)
        have hz0 := (hps.inC z hz).2.mp hon
        rw [← e, hz0, hps.shape.endpoint]
  -- contact on the common arc of `c` and `g` beyond `P_M`: impossible
  set A : ℤ := ((-a).toNat : ℤ) with hA
  set E : ℤ := ((4 * M - (4 * i + 2) : ℕ) : ℤ) - A with hE
  have sh : ∀ s' : ℤ, A ≤ s' → κ.cutPt s' = h.cut.cutPt (s' + E) := fun s' hs' => by
    rw [hκ, h.stateCut_cutPt_shift hps hs']; congr 1; rw [hE, hA]; ring
  have arc : ∀ s' : ℤ, A + 1 ≤ s' → κ.cutPt s' = β ts → False := by
    intro s hs1 hzs
    obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep (ts - 1) (by omega))
    rw [show ts - 1 + 1 = ts by omega] at he
    have hrs : RouteStep P i k (qStar h) (β (ts - 1)) (β ts) := by
      by_cases hw : ts ≤ 4 * N
      · right; left
        set c' := (ts - 1) / 4 with hc'
        set l' := (ts - 1) % 4 with hl'
        have hc'N : c' < N := by omega
        refine ⟨(rv q c', rv q (c' + 1)), ?_, l', by omega, ?_, ?_⟩
        · show (rv q c', rv q (c' + 1)) ∈ q.zip q.tail
          refine Geometry.mem_zip_tail_iff.mpr ⟨c', by omega, ?_⟩
          rw [rv_eq (by omega), rv_eq (by omega)]
        · rw [hβw _ (by omega)]; unfold walkPt; rw [zero_add]
        · rw [hβw _ hw]
          by_cases h3 : l' < 3
          · unfold walkPt
            rw [zero_add, show ts / 4 = c' by omega, show ts % 4 = l' + 1 by omega]
          · rw [walkPt_of_mod (by omega), zero_add, show ts / 4 = c' + 1 by omega,
              show l' + 1 = 4 by omega, segPt_four]
      · right; right
        have hst := hstep (ts - 1) (by omega)
        rw [show ts - 1 + 1 = ts by omega] at hst
        refine ⟨hst, ?_, ?_⟩
        · by_cases h4 : ts - 1 = 4 * N
          · rw [h4, hβN]
            refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
              simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;> omega
          · rw [hβt _ (by omega), show ts - 1 - 4 * N = 1 by omega]
            refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
              simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;>
              rw [e'] <;> push_cast <;> omega
        · rw [hβt _ (by omega)]
          have : ts - 4 * N = 1 ∨ ts - 4 * N = 2 := by omega
          refine ⟨by rw [hlast], ?_, ?_⟩ <;> rw [hlast] <;>
            rcases this with e5 | e5 <;> rw [e5] <;>
            simp only [min_def, max_def] <;> split_ifs <;> rcases hσX.2 with e' | e' <;>
            rw [e'] <;> push_cast <;> omega
    have hRE := hadm.curve_edges _ _ hrs e he
    have hu : h.cut.IsCutStep (κ.cutPt (s - 1)) (β ts) :=
      ⟨s - 1 + E, (sh (s - 1) (by omega)).symm, by
        rw [show s - 1 + E + 1 = s + E by ring, ← sh s (by omega), hzs]⟩
    have hv : h.cut.IsCutStep (β ts) (κ.cutPt (s + 1)) :=
      ⟨s + E, by rw [← sh s (by omega), hzs], by rw [sh (s + 1) (by omega)]; congr 1; ring⟩
    have hu' : κ.IsCutStep (κ.cutPt (s - 1)) (β ts) :=
      ⟨s - 1, rfl, by rw [show s - 1 + 1 = s by ring, hzs]⟩
    have hv' : κ.IsCutStep (β ts) (κ.cutPt (s + 1)) := ⟨s, hzs, rfl⟩
    have hinj := h.cut.cutPt_injective
    have cutEdge_c : h.cut.isCutEdge e → False := by
      rintro ⟨k', hk'⟩
      have hzc : β ts = h.cut.cutPt (s + E) := by rw [← sh s (by omega), hzs]
      rcases he with ⟨ep, ez⟩ | ⟨ep, ez⟩ <;> rcases hk' with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have : k' + 1 = s + E := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + E by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + E := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + E by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + E := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + E by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' + 1 = s + E := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + E by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
    rcases hRE with hc | ⟨hlo, hhi⟩
    · exact cutEdge_c hc
    · by_cases hc : h.cut.isCutEdge e
      · exact cutEdge_c hc
      by_cases hd : κ.isCutEdge e
      · exact hp.1 (κ.onCut_of_cutEdge he hd).1
      have hbt : e.base = β ts ∨ e.tip = β ts := by
        rcases he with ⟨-, ez⟩ | ⟨-, ez⟩
        · exact Or.inr ez.symm
        · exact Or.inl ez.symm
      obtain ⟨⟨-, hlo'⟩, -⟩ := (h.cut.g1_12 κ hu hv hu' hv').2.2 e hbt hc hd
      have hR := hlo'.mp hlo
      obtain ⟨f1, -, -⟩ := κ.flank_parity_of_offcut
        ((UnitEdge.traverses_comm _ _ _).mp he) hp.1
      unfold TwoEndedCut.RightCell at hR
      rw [f1, hp.2] at hR
      have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
      exact hz _ hR
  rcases (h.stateCut_onCut_iff hps _).mp hts2 with ⟨z, hz, e⟩ | ⟨t', h1, h2, e⟩ | hR
  · exact onF z hz e
  · rcases eq_or_lt_of_le h1 with e4 | hlt
    · rw [← e4, embPt_tile P (by omega)] at e
      exact htile e.symm
    · exfalso
      refine arc (A + ((t' - 4 * M : ℕ) : ℤ)) (by omega) ?_
      rw [hA, show ((-a).toNat : ℤ) + ((t' - 4 * M : ℕ) : ℤ) =
          (((-a).toNat + (t' - 4 * M) : ℕ) : ℤ) by push_cast; ring,
        h.stateCut_cutPt_core hps (by unfold stateLen; omega), stateFn_R2 hps (by omega),
        show 4 * M + ((-a).toNat + (t' - 4 * M) - (-a).toNat) = t' by omega]
      exact e
  · exfalso
    rw [onOpenRay_north_iff, hg] at hR
    obtain ⟨hR1, hR2⟩ := hR
    refine arc ((stateLen k M a : ℤ) + (((β ts).2 - h.cut.y1).toNat : ℕ)) (by
      unfold stateLen; omega) ?_
    rw [h.stateCut_cutPt_end hps]
    refine Prod.ext hR1.symm ?_
    show h.cut.y1 + ((((β ts).2 - h.cut.y1).toNat : ℕ) : ℤ) = (β ts).2
    omega

/-- Under DEG the dropped final vertex is a translated vertex, never `pos(P_M)` (H3: `P_M + w`
is not on `c`); hence `pos(P_M) ∈ r` gives `pos(P_M) ∈ r̂`. -/
theorem IsShield.stateM_mem_cutRoute (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f)
    (hiM : i + 1 < M) : pathPos P M ∈ cutRoute h := by
  have hk := h.lt_len
  have hr := h.stateM_mem_route hps hiM
  unfold cutRoute
  by_cases hd : FinalEdgeDeg P i j k (route h)
  · have hd' := hd
    obtain ⟨pre, a', b', hrt, -, n, hn1, hn2, hnab⟩ := hd'
    rw [normalize_of_deg hd, hrt, show pre ++ [a', b'] = (pre ++ [a']) ++ [b'] by simp,
      List.dropLast_concat]
    rw [hrt] at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr | hr
    · exact List.mem_append_left _ hr
    · rw [hr]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · exfalso
      have hb : ∃ c, j + 1 ≤ c ∧ c ≤ k ∧
          b' = Position.translate (backShift P i j) (pathPos P c) := by
        rcases Sym2.eq_iff.mp hnab with ⟨-, hb⟩ | ⟨-, hb⟩
        · exact ⟨n + 1, by omega, by omega, hb⟩
        · exact ⟨n, hn1, by omega, hb⟩
      obtain ⟨c, hc1, hc2, hbc⟩ := hb
      have := (hps.sep 1 le_rfl).2 0 le_rfl
      rw [shiftPt_one_fwd, hps.shape.endpoint, hr, hbc, scale4_back_translate,
        ← embPt_tile P (by omega)] at this
      exact this (h.onCut_embPt (by have := h.lt_ij; have := h.le_jk; omega) (by omega))
  · rw [normalize_of_not hd]; exact hr

end Visit

/-! ## The completed reset at a partial state, and Lemma A (direct reset or Claim R) -/

section Reset

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ M s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem shiftPt_one_fwd' (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j 1 = scale4Position (fwdShift P i j) := by
  simp only [shiftPt, scale4Position, fwdShift, Pi.sub_apply, one_mul]

theorem scale4_translatePos (w X : Position 2) :
    scale4Position (Position.translate w X) = scale4Position X + scale4Position w := by
  simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem fwd_eq_iff (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) {X Y : Position 2} :
    Position.translate (fwdShift P i j) X = Y ↔
      X + ((1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = Y := by
  constructor <;> intro e <;> rw [← e] <;> funext c <;>
    simp only [Position.translate, fwdShift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Nat.cast_one, one_mul] <;> ring

/-- The start column of `g` is the column of the tail of `f`. -/
theorem IsShield.stateCut_X0 (h : IsShield S P i j k) (hps : PartialState h m₀ M s a f) :
    (h.stateCut hps).X0 = (f a).1 := by
  unfold TwoEndedCut.X0
  rw [h.stateCut_pt hps (Nat.zero_le _), stateFn_R1 (Nat.zero_le _)]
  simp

/-- **H3 ⇒ `f + P_iP_j` is strictly right of `g`.**  It misses `f` and `c ⊇ g ∖ f` (H3), and its
south tail lies east of the tail of `g`. -/
theorem PartialState.fw_strictRight_g {h : IsShield S P i j k} (hps : PartialState h m₀ M s a f)
    {z : ℤ} (hz : z ≤ 0) : (h.stateCut hps).StrictRight (f z + shiftPt P i j 1) := by
  have hv := h.vector_east
  have hcut := hps.shape.cutoff_nonpos
  have s1 : ∀ z1 z2 : ℤ, z1 ≤ 0 → z2 ≤ 0 → f z1 + shiftPt P i j 1 ≠ f z2 := fun z1 z2 h1 h2 => by
    have := (hps.sep 1 le_rfl).1 z1 z2 h1 h2; rwa [Nat.cast_one] at this
  have s2 : ∀ z1 : ℤ, z1 ≤ 0 → ¬h.cut.OnCut (f z1 + shiftPt P i j 1) := fun z1 h1 => by
    have := (hps.sep 1 le_rfl).2 z1 h1; rwa [Nat.cast_one] at this
  have hoff : ∀ z', z' ≤ 0 → ¬(h.stateCut hps).OnCut (f z' + shiftPt P i j 1) := by
    intro z' hz' hon
    rcases (h.stateCut_onCut_iff hps _).mp hon with ⟨z'', hz'', e⟩ | ⟨t, h1, h2, e⟩ | hr
    · exact s1 z' z'' hz' hz'' e.symm
    · apply s2 z' hz'
      rw [← e]; exact h.onCut_embPt (by have := hps.shape.m_lo; omega) h2
    · apply s2 z' hz'
      rw [onOpenRay_north_iff] at hr
      have e : f z' + shiftPt P i j 1 = ((glueMid P k).1, (f z' + shiftPt P i j 1).2) :=
        Prod.ext hr.1 rfl
      rw [e]; exact h.onCut_kcol hr.2.le
  have htail : ∀ r : ℕ, (h.stateCut hps).StrictRight (f (a - r) + shiftPt P i j 1) := by
    intro r
    refine south_strictRight (h.stateCut hps) rfl rfl ?_ ?_
    · rw [h.stateCut_X0, hps.shape.tail_pt r]
      simp only [Prod.fst_add, shiftPt]
      linarith
    · intro r'
      have e : (((f (a - r) + shiftPt P i j 1).1, (f (a - r) + shiftPt P i j 1).2 - r') : Point) =
          f (a - ((r + r' : ℕ) : ℤ)) + shiftPt P i j 1 := by
        rw [hps.shape.tail_pt r, hps.shape.tail_pt (r + r')]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add]; push_cast; ring
      rw [e]
      exact hoff _ (by omega)
  rcases le_or_gt z a with hza | hza
  · have := htail (a - z).toNat
    rwa [show a - ((a - z).toNat : ℤ) = z by omega] at this
  · set n : ℕ := (z - a).toNat with hn
    have hstep : ∀ r < n, UnitStep (f (a + r) + shiftPt P i j 1)
        (f (a + (r + 1 : ℕ)) + shiftPt P i j 1) := by
      intro r hr
      apply unitStep_add
      have := hps.shape.step (a + r) (by omega)
      rwa [show a + ((r + 1 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
    have hpar := (h.stateCut hps).pointParity_walk (fun r => f (a + r) + shiftPt P i j 1) n hstep
      (fun r hr => hoff _ (by omega)) n le_rfl
    simp only [Nat.cast_zero, add_zero] at hpar
    have h0 := htail 0
    simp only [Nat.cast_zero, sub_zero] at h0
    rw [show a + (n : ℤ) = z by omega] at hpar
    exact ⟨hoff z hz, by rw [hpar]; exact h0.2⟩

/-- **Row 36j, the reset data at a partial state** (the source analysis §2.3–2.4).  For a partial state
`(M, f)` with `i + 1 < M` and `j < k`: the route index `b` of `P_M`, the last route contact
`a < b` with its unique target `v'`, no contact in `(a, b]` (at `b` by H3), and the forward run
`R_{a..b} = P_{u'..M}` (Claim 3.10). -/
theorem IsShield.state_contact_data (h : IsShield S P i j k) (hjk : j < k)
    (hps : PartialState h m₀ M s a f) (hiM : i + 1 < M) :
    ∃ b a' u' v', a' < b ∧ b < (cutRoute h).length ∧ i + 1 ≤ u' ∧ u' < M ∧ i + 1 ≤ v' ∧
      v' ≤ k ∧ rv (cutRoute h) b = pathPos P M ∧
      (∀ d, d ≤ b - a' → rv (cutRoute h) (a' + d) = pathPos P (u' + d)) ∧ u' + (b - a') = M ∧
      Contact h a' v' ∧ (∀ v, Contact h a' v → v = v') ∧
      ∀ a'', a' < a'' → a'' ≤ b → ∀ v, ¬Contact h a'' v := by
  classical
  have hk := h.lt_len
  have hij := h.lt_ij
  have hMk := hps.shape.m_hi
  have hlo := hps.shape.m_lo
  obtain ⟨b, hbl, hbget⟩ := List.mem_iff_getElem.mp (h.stateM_mem_cutRoute hps hiM)
  have hrb : rv (cutRoute h) b = pathPos P M := by rw [rv_eq hbl]; exact hbget
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [rv_zero h] at hrb
    have := pathPos_inj P (by omega) (by omega) hrb
    omega
  have hc0 : Contact h 0 (j + 1) := ⟨by omega, hjk, by rw [rv_zero h, h.fwd_succ]⟩
  let F : Finset ℕ := (Finset.range b).filter fun a => ∃ v, Contact h a v
  have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), _, hc0⟩
  obtain ⟨a', haF, hmax⟩ := F.exists_max_image id ⟨0, h0F⟩
  obtain ⟨hab, v', hv'⟩ := Finset.mem_filter.mp haF
  rw [Finset.mem_range] at hab
  have hnc : ∀ a'', a' < a'' → a'' ≤ b → ∀ v, ¬Contact h a'' v := by
    intro a'' h1 h2 v hc
    rcases lt_or_eq_of_le h2 with hlt | rfl
    · have := hmax a'' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, v, hc⟩)
      simp only [id] at this; omega
    · obtain ⟨hv1, hv2, e⟩ := hc
      rw [hrb] at e
      have := (hps.sep 1 le_rfl).2 0 le_rfl
      rw [shiftPt_one_fwd, hps.shape.endpoint, ← scale4_translatePos, e,
        ← embPt_tile P (by omega)] at this
      exact this (h.onCut_embPt (by omega) (by omega))
  have huniq : ∀ v, Contact h a' v → v = v' := by
    rintro v ⟨-, hv2, hv⟩
    have := hv'.2.1
    exact pathPos_inj P (by omega) (by omega) (hv.symm.trans hv'.2.2)
  have hrun := contact_run_forward h hbl hab hrb hMk hlo hnc
  obtain ⟨h1, h2, e⟩ := hrun (b - a') le_rfl
  rw [show b - (b - a') = a' by omega] at e
  refine ⟨b, a', M - (b - a'), v', hab, hbl, h1, by omega, hv'.1, hv'.2.1, hrb, fun d hd => ?_,
    by omega, hv', huniq, hnc⟩
  obtain ⟨-, -, e'⟩ := hrun (b - a' - d) (by omega)
  rw [show b - (b - a' - d) = a' + d by omega,
    show M - (b - a' - d) = M - (b - a') + d by omega] at e'
  exact e'

/-- **Translated source contacts with exponent `q`.**  If no tile `P_n`, `b < n ≤ m`, is moved by
`q·P_iP_j` onto a tile of `P_{i+1..k}`, then a micro point `σ ∈ [4b, 4m]` of `E[P] + q·P_iP_j`
on `E[P_{i+1..k}]` (index `τ ∈ [4(i+1), 4k]`) is the tile `P_b + q·P_iP_j = P_{τ/4}`. -/
theorem trans_q_contact (hk : k + 1 < P.nodes.length) {b m q : ℕ} (hmk : m ≤ k)
    (hnc : ∀ n d, b < n → n ≤ m → i + 1 ≤ d → d ≤ k →
      pathPos P n + (q : ℤ) • (pathPos P j - pathPos P i) ≠ pathPos P d)
    {σ τ : ℕ} (h1 : 4 * b ≤ σ) (h2 : σ ≤ 4 * m) (h3 : 4 * (i + 1) ≤ τ) (h4 : τ ≤ 4 * k)
    (e : embPt P σ + shiftPt P i j q = embPt P τ) :
    σ = 4 * b ∧ τ % 4 = 0 ∧
      pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) = pathPos P (τ / 4) := by
  have hτlen : τ < 4 * (P.nodes.length - 1) := by omega
  have hσlen : σ < 4 * (P.nodes.length - 1) := by omega
  obtain ⟨c1, c2, hc⟩ : ∃ c1 c2 : ℤ, shiftPt P i j q = (4 * c1, 4 * c2) := ⟨_, _, rfl⟩
  have tileOf : ∀ n, n % 4 = 0 → n < 4 * (P.nodes.length - 1) →
      embPt P n = scale4Position (pathPos P (n / 4)) := fun n hn hn' => by
    have := embPt_tile P (n := n / 4) (by omega)
    rwa [show 4 * (n / 4) = n by omega] at this
  by_cases hτ0 : τ % 4 = 0
  · have eτ := tileOf τ hτ0 hτlen
    have e' := e
    rw [hc, eτ] at e'
    have e0 := congrArg Prod.fst e'
    have e1 := congrArg Prod.snd e'
    simp only [Prod.fst_add, Prod.snd_add, scale4Position] at e0 e1
    have hσ0 : σ % 4 = 0 := embPt_tile_index P hσlen (p := embPt P σ)
      ⟨⟨pathPos P (τ / 4) 0 - c1, by linarith⟩, ⟨pathPos P (τ / 4) 1 - c2, by linarith⟩⟩ rfl
    rw [tileOf σ hσ0 hσlen, eτ] at e
    have et := transEq_of_scale4 P i j _ _ _ e
    have hσb : σ / 4 = b := by
      by_contra hne
      exact hnc (σ / 4) (τ / 4) (by omega) (by omega) (by omega) (by omega) et
    refine ⟨by omega, hτ0, ?_⟩
    rw [← hσb]; exact et
  · exfalso
    by_cases hσ0 : σ % 4 = 0
    · have e' := e
      rw [hc, tileOf σ hσ0 hσlen] at e'
      have e0 := congrArg Prod.fst e'
      have e1 := congrArg Prod.snd e'
      simp only [Prod.fst_add, Prod.snd_add, scale4Position] at e0 e1
      exact hτ0 (embPt_tile_index P hτlen (p := embPt P τ)
        ⟨⟨pathPos P (σ / 4) 0 + c1, by linarith⟩, ⟨pathPos P (σ / 4) 1 + c2, by linarith⟩⟩ rfl)
    · have e2 : embPt P (4 * (σ / 4) + σ % 4) + shiftPt P i j q =
          embPt P (4 * (τ / 4) + τ % 4) := by
        rw [Nat.div_add_mod, Nat.div_add_mod]; exact e
      rcases embPt_overlap P i j q (b := σ / 4) (c := τ / 4) (by omega) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e2 with ⟨-, eB, -⟩ | ⟨-, eB, -⟩
      · exact hnc (σ / 4 + 1) (τ / 4 + 1) (by omega) (by omega) (by omega) (by omega) eB
      · exact hnc (σ / 4 + 1) (τ / 4) (by omega) (by omega) (by omega) (by omega) eB

/-- **Row 36j, piece 2** (F2 §1.5 "`Q′ ∩ f′ ⊆ {P_{m′}}` for `t ≥ 2`" and §2 "sub-case
`u′ > m`").  Let `f' = caseBCurve P i j b m t f` be the Case-B curve and `E[P_{u'..M}]` a run
with no later contact.  Unless `t = 1` and `u' ≤ m`, a micro point of `E[P_{u'..M}] + P_iP_j` on
`f'` is the start `P_{u'} + P_iP_j`: on the old part `f + t·w` it would put `f + (t−1)·w` on `c`
(H3) or, for `t = 1`, a point of `E[P_{u'..}]` on `f` (H2 forces `P_m`, before `u'`); on the
reversed part `E[P_{b..m}] + t·w` it is a source contact of exponent `t − 1` (E1 leaves only
`P_b`, so the point is `P_M`) or, for `t = 1`, a source point before `u'`. -/
theorem IsShield.caseB_curve_trans (h : IsShield S P i j k) {u m v b t M' : ℕ}
    (hst : OrdinaryState h m₀ u m v s a f) (hext : ExtremalContact P i j k u m b t M')
    {u' : ℕ} (hu1 : i + 1 ≤ u') (hdir : 2 ≤ t ∨ m < u') (hu'M : u' ≤ M') (hMk : M' ≤ k)
    (hnc : ∀ n d, u' < n → n ≤ M' → i + 1 ≤ d → d ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P d)
    {τ : ℕ} (h1 : 4 * u' ≤ τ) (h2 : τ ≤ 4 * M') {z : ℤ} (hz : z ≤ 0)
    (e : caseBCurve P i j b m t f z = embPt P τ + shiftPt P i j 1) : τ = 4 * u' := by
  have hk := h.lt_len
  have hbm := hext.cand.2.1
  have ht := hext.cand.2.2.1
  have hub := hext.cand.1
  have hmk : m ≤ k := hst.shape.m_hi
  have hsep : ∀ q : ℕ, 1 ≤ q → ∀ z', z' ≤ 0 → ¬h.cut.OnCut (f z' + shiftPt P i j q) :=
    fun q hq z' hz' => (hst.sep q hq).2 z' hz'
  have hsplit : shiftPt P i j (t : ℤ) = shiftPt P i j ((t - 1 : ℕ) : ℤ) + shiftPt P i j 1 := by
    rw [← shiftPt_add]; congr 1; omega
  rcases caseBCurve_cases P i j b m t f hbm hz with ⟨hz1, ef⟩ | ⟨n, hn, rfl, ef⟩
  · rw [ef] at e
    set z' := z + 4 * ((m : ℤ) - b)
    have hz' : z' ≤ 0 := by omega
    rcases hdir with ht2 | hmu
    · exfalso
      rw [hsplit, ← add_assoc] at e
      have e' := add_right_cancel e
      exact hsep (t - 1) (by omega) z' hz' (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
    · rcases Nat.lt_or_ge t 2 with ht1 | ht2
      · obtain rfl : t = 1 := by omega
        rw [Nat.cast_one] at e
        have e' := add_right_cancel e
        have hon : h.cut.OnCut (f z') := by rw [e']; exact h.onCut_embPt (by omega) (by omega)
        have hz0 := (hst.inC z' hz').2.mp hon
        rw [hz0, hst.f0] at e'
        have := embPt_inj P (by omega) (by omega) e'
        omega
      · exfalso
        rw [hsplit, ← add_assoc] at e
        have e' := add_right_cancel e
        exact hsep (t - 1) (by omega) z' hz' (by rw [e']; exact h.onCut_embPt (by omega) (by omega))
  · rw [ef] at e
    rcases Nat.lt_or_ge t 2 with ht1 | ht2
    · obtain rfl : t = 1 := by omega
      rw [Nat.cast_one] at e
      have := embPt_inj P (by omega) (by omega) (add_right_cancel e)
      omega
    · rw [hsplit, ← add_assoc] at e
      have e' := add_right_cancel e
      obtain ⟨-, hτ0, et⟩ := trans_q_contact (i := i) (j := j) (b := b) (m := m) (q := t - 1) hk hmk
        (fun n d hn1 hn2 hd1 hd2 ed =>
          hext.no_later hn1 hn2 (q := t - 1) (by omega) hd1 hd2 ed)
        (σ := 4 * b + n) (τ := τ) (by omega) (by omega) (by omega) (by omega) e'
      -- `P_{τ/4} + w = P_b + t·w = P_{M'}`
      have hM := hext.cand.2.2.2.2.2
      obtain ⟨a0, a1⟩ := (transEq_iff P i j _ _ _).mp et
      obtain ⟨b0, b1⟩ := (transEq_iff P i j _ _ _).mp hM
      have htt : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [htt] at a0 a1
      have hcont : Position.translate (fwdShift P i j) (pathPos P (τ / 4)) = pathPos P M' := by
        refine position2_ext ?_ ?_ <;>
          simp only [Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
        · linear_combination b0 - a0
        · linear_combination b1 - a1
      by_contra hne
      exact hnc (τ / 4) M' (by omega) (by omega) (by have := hext.cand.2.2.2.1; omega) hMk hcont

/-- **Row 36j, Lemma A** (`caseB_direct_or_claimR`, the source analysis, the source analysis §3.1; F2 §1.5 and §2).
At a Case-B step `(b, t, M)` of an ordinary state, given row 33 and the typed common route: the
Case-B curve completes to an ordinary state at `M`, or to a special state at `M`, or the step is
the Claim-R pattern `b = u`, `t = 1`, `M = v` with condition L. -/
theorem IsShield.caseB_direct_or_claimR (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h) (hR : CommonRoute h)
    {u m v b t M' : ℕ} (hst : OrdinaryState h m₀ u m v s a f)
    (hext : ExtremalContact P i j k u m b t M') (hB : m < M') :
    (∃ u' v', OrdinaryState h m₀ u' M' v' (s + t) (caseBCutoff b m a)
        (caseBCurve P i j b m t f)) ∨
      (∃ u', SpecialState h m₀ u' M' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f)) ∨
      (b = u ∧ t = 1 ∧ M' = v ∧ m < v ∧ NoIntermediateContact P i j k m v) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hP' : ProduciblePath S P := ⟨parent, hP⟩
  have hps := h.caseB_partialState hm hst hext hB
  have hlo := hst.shape.m_lo
  have hMk := hps.shape.m_hi
  have hum := hst.contact.um
  have hmv := hst.contact.mv
  have hvk := hst.contact.hi
  obtain ⟨br, ar, u', v', hab, hb, hu1, hu'M, hv1, hvk', hrb, hrun, hbam, hc, huniq, hnc⟩ :=
    h.state_contact_data hjk hps (by omega)
  have hv := contact_ge_succ_j h hP h33 (by omega) hc
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  have hra : rv (cutRoute h) ar = pathPos P u' := by
    have := hrun 0 (Nat.zero_le _); simpa using this
  -- a contact at a run index after `ar`
  have runContact : ∀ n d, u' < n → n ≤ M' → i + 1 ≤ d → d ≤ k →
      pathPos P n + ((1 : ℕ) : ℤ) • (pathPos P j - pathPos P i) = pathPos P d → False := by
    intro n d h1 h2 h3 h4 ed
    exact hnc' n d h1 h2 h3 h4 ((fwd_eq_iff P i j).mpr ed)
  by_cases hfail : t = 1 ∧ u' ≤ m
  · -- the Claim-R pattern
    obtain ⟨rfl, hum'⟩ := hfail
    have hM := hext.cand.2.2.2.2.2
    rw [Nat.cast_one] at hM
    have hub := hext.cand.1
    have hbm := hext.cand.2.1
    have hx : TransEmb P i j u m 1 (embPt P (4 * b) + shiftPt P i j 1) :=
      ⟨4 * b, by omega, by omega, rfl⟩
    have hbM : embPt P (4 * b) + shiftPt P i j 1 = scale4Position (pathPos P M') := by
      rw [embPt_tile P (by omega)]; exact scale4_of_transEq P i j b M' 1 hM
    have hon : h.cut.OnCut (embPt P (4 * b) + shiftPt P i j 1) := by
      rw [hbM, ← embPt_tile P (by omega)]; exact h.onCut_embPt (by omega) (by omega)
    have e := hst.contact.cut_once _ hx hon
    rw [hbM] at e
    have hMv : M' = v := pathPos_inj P (by omega) (by omega) (scale4Position_injective e)
    have huv := hst.uv
    rw [← hMv, ← hbM, ← embPt_tile P (by omega)] at huv
    have hbu : b = u := by
      have := embPt_inj P (by omega) (by omega) (add_right_cancel huv)
      omega
    have hu'b : u' = b := by
      rcases lt_trichotomy u' b with hlt | heq | hgt
      · exfalso
        apply hnc (ar + (b - u')) (by omega) (by omega) M'
        refine ⟨by omega, hMk, ?_⟩
        rw [hrun (b - u') (by omega), show u' + (b - u') = b by omega, fwd_eq_iff, Nat.cast_one]
        exact hM
      · exact heq
      · exfalso
        have hcand : ContactCandidate P i j k u m u' 1 v' :=
          ⟨by omega, hum', le_rfl, hv1, hvk', (fwd_eq_iff P i j).mp hcu⟩
        rcases hext.max u' 1 v' hcand with h1 | ⟨h1, -⟩ <;> omega
    refine Or.inr (Or.inr ⟨hbu, rfl, hMv, by omega, fun b' h1 h2 d hd1 hd2 ed => ?_⟩)
    exact runContact b' d (by omega) (by omega) hd1 hd2 ed
  -- the direct reset
  have hdir : 2 ≤ t ∨ m < u' := by have := hext.cand.2.2.1; omega
  set w4 := scale4Position (fwdShift P i j) with hw4
  have hs1 : shiftPt P i j 1 = w4 := shiftPt_one_fwd' P i j
  have hX0 : embPt P (4 * u') + w4 = scale4Position (pathPos P v') := by
    rw [embPt_tile P (by omega), ← hcu, scale4_translatePos]
  have key : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M' → ∀ s', 4 * i + 2 ≤ s' → s' ≤ 4 * k + 2 →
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
  have cutc : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M' →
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
  have bdry : ∀ t', 4 * u' ≤ t' → t' ≤ 4 * M' →
      StateBoundaryPoint P k M' (caseBCurve P i j b m t f) (embPt P t' + w4) →
      embPt P t' + w4 = scale4Position (pathPos P v') ∨
        (v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t' + w4)) := by
    intro t' ht1 ht2 hx
    rcases hx with ⟨z, hz, ez⟩ | ⟨s', h1, h2, he⟩ | hr
    · rw [← hs1] at ez
      have := h.caseB_curve_trans hst hext hu1 hdir hu'M.le hMk hnc' ht1 ht2 hz ez
      subst this
      exact Or.inl hX0
    · exact key t' ht1 ht2 s' (by omega) h2 he
    · exact absurd hr (trans_misses_north h hu1 hMk ht1 ht2)
  -- `M ≤ v'`: the translated run joins `P_{v'}` to `P_M + w` without meeting `g`
  have hMv : M' ≤ v' := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨-, -, hleft, -⟩ := h.stateCut_facts hps
    set κ := h.stateCut hps with hκ
    have hL : κ.StrictLeft (scale4Position (pathPos P v')) := by
      rw [← embPt_tile P (by omega)]; exact hleft _ (by omega) (by omega)
    set N := 4 * (M' - u') with hN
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
    have hNpt : β N = caseBCurve P i j b m t f 0 + shiftPt P i j 1 := by
      simp only [β]
      rw [hps.shape.endpoint, show 4 * u' + N = 4 * M' by omega, embPt_tile P (by omega), hs1]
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
  have hTE : ∀ x, TransEmb P i j u' M' 1 x → ∃ t', 4 * u' ≤ t' ∧ t' ≤ 4 * M' ∧
      x = embPt P t' + w4 := by
    rintro x ⟨t', h1, h2, rfl⟩
    exact ⟨t', h1, h2, by rw [hs1]⟩
  by_cases hsp : v' = k ∧ Position.translate (fwdShift P i j) (pathPos P (u' + 1)) =
      pathPos P (k + 1)
  · right; left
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

/-- **Row 36j, `ResetDichotomy`** (Lemma A) from row 33 and the typed common route. -/
theorem IsShield.resetDichotomy_of_route (h : IsShield S P i j k)
    {parent : Node 2 (GluePort Label)} (hP : SeedAnchored S parent P) (hjk : j < k)
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h) (hR : CommonRoute h) :
    ResetDichotomy h m₀ := by
  intro u m v s a f b t M' hst hext hB
  rcases h.caseB_direct_or_claimR hP hjk hm h33 hR hst hext hB with hd | hd | hd
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr hd))

end Reset

end MRW20
end Tile
