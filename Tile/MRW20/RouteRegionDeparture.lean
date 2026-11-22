/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RouteRegionExcursion
import Tile.MRW20.RegionD
import Tile.MRW20.RouteRegion

/-!
# Row 33 (Claim 3.13): the first departure of `r̂` from `D`

Everything is read in the frame moved back by `P_jP_i`: the cut `d` becomes
`δ = d − P_jP_i` (`dlt`), whose core is the moved-back curve `Bpt (4j+2) … Bpt (4k+2)` from the
midpoint of glue `i` to `shieldBase`, with the south ray `l^i` and the north ray `l^k + P_jP_i`.
`E[r̂ + P_iP_j] ⊆ D` (edge-aware) is `E[r̂] ⊆ δ`-right (edge-aware), by G1.15 (translation).

The walk is the core of the route cut `ρ` up to `r̂_last` (its entry half bond, shared with `δ`,
followed by `E[r̂]`).  G1.16′ gives its first non-right micro step against `δ`; it is classified
here and each case is reduced to `excursion_false` or to a local contradiction.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Delta

variable {law : Model.InteractionLaw (GluePort Label)}

/-- `4·P_jP_i` as a translation of the micro grid. -/
def bshPos (P : TypedPath 2 law) (i j : ℕ) : Position 2 := fun c => 4 * backShift P i j c

theorem tau_bshPos (P : TypedPath 2 law) (i j : ℕ) :
    MicroPath.tau (bshPos P i j) = bsh P i j := rfl

theorem flankLo_shift (E : UnitEdge) (τ : Point) : (E.shift τ).flankLo = E.flankLo + τ := by
  obtain ⟨u, v⟩ := τ
  rcases E with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    simp only [UnitEdge.shift, UnitEdge.flankLo, Prod.mk_add_mk] <;> exact pt_eq (by ring) (by ring)

theorem flankHi_shift (E : UnitEdge) (τ : Point) : (E.shift τ).flankHi = E.flankHi + τ := by
  rcases E with b | b <;> rfl

/-- A unit step runs along exactly one unit edge. -/
theorem traverses_eq {E F : UnitEdge} {p q : Point} (hE : E.Traverses p q) (hF : F.Traverses p q) :
    E = F := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rcases E with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases F with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
    simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq,
      UnitEdge.horizontal.injEq, UnitEdge.vertical.injEq, reduceCtorEq] at hE hF ⊢ <;> omega

/-- The endpoints of a right step are closed right. -/
theorem rightStep_closedRight (κ : TwoEndedCut) {p q : Point} (hs : κ.RightStep p q) :
    κ.ClosedRight q := by
  obtain ⟨e, he, hr⟩ := hs
  by_cases hq : κ.OnCut q
  · exact Or.inl hq
  rcases hr with hc | ⟨h1, -⟩
  · exact Or.inl (κ.onCut_of_cutEdge he hc).2
  · obtain ⟨f1, -, -⟩ := κ.flank_parity_of_offcut he hq
    unfold TwoEndedCut.RightCell at h1
    exact Or.inr ⟨hq, by rw [← f1]; exact h1⟩

end Delta

section Dlt

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **The cut `δ = d − P_jP_i`.** -/
noncomputable def dlt (h : IsShield S P i j k) : TwoEndedCut := h.cutD.translate (bshPos P i j)

theorem dlt_cutPt (h : IsShield S P i j k) (t : ℤ) :
    (dlt h).cutPt t = h.cutD.cutPt t + bsh P i j :=
  h.cutD.cutPt_translate (bshPos P i j) t

theorem dlt_m (h : IsShield S P i j k) : (dlt h).m = 4 * (k - j) :=
  (h.cutD.translate_m (bshPos P i j)).trans h.cutD_m

theorem bv_j_succ (h : IsShield S P i j k) : bv P i j (j + 1) = pathPos P (i + 1) :=
  translate_back_eq_iff.mpr h.fwd_succ.symm

theorem Bpt_entry (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    Bpt P i j (4 * j + 2 + v) = Ppt P (4 * i + 2 + v) := by
  have hlen := h.lt_len
  have hjk := h.le_jk
  rw [show 4 * j + 2 + v = 4 * j + (2 + v) by omega, Bpt_seg (by omega) (by omega), bv_j h,
    bv_j_succ h, show 4 * i + 2 + v = 4 * i + (2 + v) by omega,
    Ppt_seg P h.east_i.1 (by omega)]

/-- The core of `δ` is the moved-back curve from glue `i` to `shieldBase`. -/
theorem dlt_cutPt_core (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * (k - j)) :
    (dlt h).cutPt (t : ℤ) = Bpt P i j (4 * j + 2 + t) := by
  have hij := h.lt_ij
  have hjk := h.le_jk
  rw [dlt_cutPt, h.cutD_cutPt (by omega)]
  have e : (t : ℤ) + 4 * ((j : ℤ) - i) = ((t + 4 * (j - i) : ℕ) : ℤ) := by push_cast; omega
  rw [e, h.cut.cutPt_nat (by rw [h.cut_m]; omega), cut_core_pt h (by omega)]
  unfold Bpt; congr 2; omega

theorem rho_cutPt_entry (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    (rho h).cutPt (v : ℤ) = Bpt P i j (4 * j + 2 + v) := by
  have hW := qStar_contact h
  show (rcCut hW).cutPt _ = _
  rw [rcCut_cutPt_nat hW (by omega), rcF_A hW hv, Bpt_entry h hv]

theorem dlt_core_zero (h : IsShield S P i j k) : (dlt h).core.pt 0 = (rho h).core.pt 0 := by
  have a := (dlt h).cutPt_nat (x := 0) (Nat.zero_le _)
  have b := (rho h).cutPt_nat (x := 0) (Nat.zero_le _)
  have c := dlt_cutPt_core h (t := 0) (Nat.zero_le _)
  have d := rho_cutPt_entry h (v := 0) (Nat.zero_le _)
  exact a.symm.trans (c.trans (d.symm.trans b))

/-- The south ray of `δ` is the south ray `l^i` of `ρ`. -/
theorem dlt_ray0 (h : IsShield S P i j k) {p : Point} (hp : (dlt h).OnRay0 p) :
    (rho h).OnRay0 p := by
  obtain ⟨n, hn, rfl⟩ := hp
  refine ⟨n, hn, ?_⟩
  have hd : (dlt h).d0 = (rho h).d0 := rfl
  unfold TwoEndedCut.ray0Pt TwoEndedCut.X0 TwoEndedCut.y0
  rw [hd, dlt_core_zero h]

/-- The north ray of `δ` is the translated ray `l^k + P_jP_i` above `shieldBase`. -/
theorem dlt_ray1 (h : IsShield S P i j k) {p : Point} (hp : (dlt h).OnRay1 p) :
    ∃ n, 1 ≤ n ∧ p = shieldRayPt P i j k n := by
  have hjk := h.le_jk
  obtain ⟨n, hn, rfl⟩ := hp
  refine ⟨n, hn, ?_⟩
  have em : (dlt h).core.pt (dlt h).m = shieldBase P i j k := by
    rw [← (dlt h).cutPt_nat le_rfl, dlt_m h, dlt_cutPt_core h le_rfl,
      show 4 * j + 2 + 4 * (k - j) = 4 * k + 2 by omega, Bpt_shieldBase h]
  have hd : (dlt h).d1.coefficient = 1 := rfl
  unfold TwoEndedCut.ray1Pt TwoEndedCut.X1 TwoEndedCut.y1 shieldRayPt
  rw [em, hd, one_mul]

/-- A point of `ρ` is not on the north ray of `δ` (Claim 3.4 and nesting). -/
theorem rho_not_dlt_ray1 (h : IsShield S P i j k) {p : Point} (hp : (rho h).OnCut p) :
    ¬(dlt h).OnRay1 p := by
  intro hr
  obtain ⟨n, hn, rfl⟩ := dlt_ray1 h hr
  exact not_closedRight_of_strictLeft h.cut ((h.claim34 n).2.2 hn)
    (closedRight_of_rcOnCut (qStar_contact h) hp)

/-! ### Transfer to `d` -/

theorem dlt_transfer_pt (h : IsShield S P i j k) {x : Point}
    (hx : (dlt h).ClosedRight (x + bsh P i j)) : h.cutD.ClosedRight x :=
  ((h.cutD.g1_15_translate (bshPos P i j)).2.2.2.2.2.2.2.2.2 x).mp hx

theorem dlt_transfer_edge (h : IsShield S P i j k) {E : UnitEdge}
    (hE : (dlt h).RightEdge (E.shift (bsh P i j))) : h.cutD.RightEdge E := by
  have g := h.cutD.g1_15_translate (bshPos P i j)
  rcases hE with hc | ⟨h1, h2⟩
  · exact Or.inl ((g.2.2.1 E).mp hc)
  · right
    unfold TwoEndedCut.RightCell at h1 h2 ⊢
    rw [flankLo_shift] at h1
    rw [flankHi_shift] at h2
    have s1 := g.2.2.2.1 E.flankLo
    have s2 := g.2.2.2.1 E.flankHi
    have hv := g.2.2.2.2.2.1
    exact ⟨by rw [← s1, ← hv]; exact h1, by rw [← s2, ← hv]; exact h2⟩

theorem shift_back_pt (A : Position 2) :
    scale4Position (Position.translate (fwdShift P i j) A) + bsh P i j = scale4Position A := by
  unfold bsh
  rw [← scale4_translate, back_fwd]

theorem shift_back_seg (A B : Position 2) (σ : ℕ) :
    segPt (Position.translate (fwdShift P i j) A) (Position.translate (fwdShift P i j) B) σ +
      bsh P i j = segPt A B σ := by
  unfold bsh
  rw [← segPt_translate, back_fwd, back_fwd]

/-- **Assembly.**  If every micro step of the walk `ρ.cutPt 0, …, ρ.cutPt (rcM)` is a right step
of `δ`, then `E[r̂ + P_iP_j]` is in `D`, edge-aware. -/
theorem translatedRouteInD_of_steps (h : IsShield S P i j k)
    (hst : ∀ u < rcM (rW h), (dlt h).RightStep ((rho h).cutPt (u : ℤ))
        ((rho h).cutPt ((u + 1 : ℕ) : ℤ))) :
    TranslatedRouteInD h := by
  have hW := qStar_contact h
  have h0 : (dlt h).OnCut ((rho h).cutPt ((0 : ℕ) : ℤ)) :=
    ⟨0, by rw [rho_cutPt_entry h (Nat.zero_le _), ← dlt_cutPt_core h (Nat.zero_le _)]; rfl⟩
  have hpt : ∀ u ≤ rcM (rW h), (dlt h).ClosedRight ((rho h).cutPt (u : ℤ)) := by
    intro u hu
    rcases u with _ | u
    · exact Or.inl h0
    · exact rightStep_closedRight _ (hst u (by omega))
  have hstep : ∀ u < rcM (rW h), ∀ E : UnitEdge,
      E.Traverses ((rho h).cutPt (u : ℤ)) ((rho h).cutPt ((u + 1 : ℕ) : ℤ)) →
          (dlt h).RightEdge E := by
    intro u hu E hE
    obtain ⟨e0, he0, hr⟩ := hst u hu
    rw [traverses_eq hE he0]; exact hr
  have hM : rcM (rW h) = 2 + 4 * ((cutRoute h).length - 1) := rfl
  have hvx : ∀ g (hg : g < (cutRoute h).length),
      (rho h).cutPt ((2 + 4 * g : ℕ) : ℤ) = scale4Position ((cutRoute h)[g]) := by
    intro g hg
    rw [← rW_vertexAt h hg]; exact rcCut_vertex hW hg
  have hbd : ∀ g σ (hg : g + 1 < (cutRoute h).length), σ ≤ 4 →
      (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) =
        segPt ((cutRoute h)[g]) ((cutRoute h)[g + 1]) σ := by
    intro g σ hg hσ
    rw [← rW_vertexAt h (by omega), ← rW_vertexAt h hg]; exact rcCut_bond hW hg hσ
  refine ⟨fun x hx => ?_, fun x y hxy E hE => ?_⟩
  · apply dlt_transfer_pt h
    rcases hx with ⟨y, hy, rfl⟩ | ⟨e, he, t, ht, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hy
      have hg' : g < (cutRoute h).length := by simpa [translatedRoute] using hg
      simp only [translatedRoute, List.getElem_map]
      rw [shift_back_pt, ← hvx g hg']
      exact hpt _ (by omega)
    · obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
      have hm' : m + 1 < (cutRoute h).length := by simpa [translatedRoute] using hm
      simp only [translatedRoute, List.getElem_map]
      rw [shift_back_seg, ← hbd m t hm' ht]
      exact hpt _ (by omega)
  · obtain ⟨e, he, t, ht, rfl, rfl⟩ := hxy
    obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    have hm' : m + 1 < (cutRoute h).length := by simpa [translatedRoute] using hm
    apply dlt_transfer_edge h
    have hE' := (TwoEndedCut.shift_traverses E (bsh P i j) _ _).mpr hE
    simp only [translatedRoute, List.getElem_map] at hE'
    rw [shift_back_seg, shift_back_seg, ← hbd m t hm' ht.le, ← hbd m (t + 1) hm' ht,
      show 2 + 4 * m + (t + 1) = (2 + 4 * m + t) + 1 by ring] at hE'
    exact hstep _ (by omega) _ hE'

end Dlt

/-! ## Local combinatorics at a common vertex -/

section Turns

/-- **S3 corner.**  `δ` enters with heading `h` and leaves with `o`; the outgoing direction `e` of
`ρ` is `δ`-left of `o` and the incoming side `p` of `ρ` is `δ`-right of `o`.  Then `o` is right of
`e` for `ρ` (entered with heading `p.opposite`). -/
theorem order_s3 {h o e p : Direction 2} (h1 : signedOutgoingOrder .positive h e o)
    (h2 : signedOutgoingOrder .positive h o p) : signedOutgoingOrder .positive p.opposite e o := by
  revert h1 h2
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases o with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    rcases direction_cases p with rfl | rfl | rfl | rfl <;> decide

/-- **S4 corner.**  `δ` enters with heading `h` and leaves with `o`; `ρ` comes from the `δ`-right
side `p` and leaves backwards along `δ` (direction `h.opposite`).  Then `o` is right of that exit
for `ρ`. -/
theorem order_s4 {h o p : Direction 2} (h2 : signedOutgoingOrder .positive h o p) :
    signedOutgoingOrder .positive p.opposite h.opposite o := by
  revert h2
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases o with rfl | rfl | rfl | rfl <;>
    rcases direction_cases p with rfl | rfl | rfl | rfl <;> decide

theorem order_WWN : signedOutgoingOrder .positive west west north := by decide
theorem order_ENE : signedOutgoingOrder .positive east north east := by decide
theorem not_order_WNW : ¬signedOutgoingOrder .positive west north west := by decide

theorem heading_symm {A B : Position 2} (hAB : Adjacent A B) :
    incomingHeading hAB.symm = (incomingHeading hAB).opposite :=
  (incomingHeading_eq_iff hAB.symm _).mpr (translate_opposite_incomingHeading hAB).symm

theorem segPt_three_opp {A B : Position 2} (hAB : Adjacent A B) :
    segPt A B 3 = scale4Position B + stepVector (incomingHeading hAB).opposite := by
  rw [segPt_three_heading hAB, stepVector_opposite, add_neg_cancel_right]

theorem seg1_x_mod {A Z : Position 2} (hAZ : Adjacent A Z) : (segPt A Z 1).1 % 4 ≠ 2 := by
  rcases segPt_cases hAZ with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;>
    simp only [Nat.cast_one] <;> omega

end Turns

section Nbrs

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem rho_X0 (h : IsShield S P i j k) : (rho h).X0 = 4 * pathPos P i 0 + 2 := by
  show (rcCut (qStar_contact h)).X0 = _
  rw [rcCut_X0, cut_X0 h]

theorem shieldBase_x_mod (h : IsShield S P i j k) : (shieldBase P i j k).1 % 4 = 2 := by
  have := glueMid_k_mod h
  simp only [shieldBase, Prod.fst_add]
  omega

/-- **Micro neighbours on `δ`.**  A first micro point of a bond at `bv c` (`j+1 ≤ c ≤ k`) lies on
`δ` only along the bonds of `δ`. -/
theorem dlt_nbr (h : IsShield S P i j k) {c : ℕ} (hc1 : j + 1 ≤ c) (hck : c ≤ k) {Z : Position 2}
    (hZ : Adjacent (bv P i j c) Z) (hon : (dlt h).OnCut (segPt (bv P i j c) Z 1)) :
    Z = bv P i j (c - 1) ∨ Z = bv P i j (c + 1) := by
  have hlen := h.lt_len
  have hjk := h.le_jk
  rcases ((dlt h).onCut_iff _).mp hon with ⟨u, hu, e⟩ | h0 | h1
  · rw [dlt_m h] at hu
    rw [← (dlt h).cutPt_nat (by rw [dlt_m h]; exact hu), dlt_cutPt_core h hu] at e
    obtain ⟨t, ht⟩ : ∃ t, t = 4 * j + 2 + u := ⟨_, rfl⟩
    rw [← ht] at e
    by_cases h4 : t % 4 = 0
    · rw [show t = 4 * (t / 4) by omega, Bpt_vertex (by omega)] at e
      have := segPt_tile hZ (k := 1) (by norm_num) (c := bv P i j (t / 4) 0)
        (r := bv P i j (t / 4) 1) e.symm
      omega
    · rw [Bpt_mod h (by omega)] at e
      have hs := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := t / 4) (by omega)) hZ
        (Nat.pos_of_ne_zero h4) (Nat.mod_lt _ (by norm_num)) (by norm_num : 1 ≤ 4) e
      rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have := bv_inj (by omega) (by omega) e1
        right; rw [← e2, this]
      · have := bv_inj (by omega) (by omega) e2
        left; rw [← e1, show c - 1 = t / 4 by omega]
  · obtain ⟨n, -, e⟩ := dlt_ray0 h h0
    have hx := congrArg Prod.fst e
    simp only [TwoEndedCut.ray0Pt, rho_X0 h] at hx
    exact absurd (by rw [← hx]; omega) (seg1_x_mod hZ)
  · obtain ⟨n, -, e⟩ := dlt_ray1 h h1
    have hx := congrArg Prod.fst e
    simp only [shieldRayPt] at hx
    exact absurd (by rw [hx]; exact shieldBase_x_mod h) (seg1_x_mod hZ)

/-- **Micro neighbours on `ρ`.**  A first micro point of a bond at a non-final route vertex `r_g`
lies on `ρ` only along the bonds of `ρ` at `r_g`. -/
theorem rho_nbr (h : IsShield S P i j k) {g : ℕ} (hg : g + 1 < (cutRoute h).length) {Z : Position 2}
    (hZ : Adjacent ((route h)[g]'(by have := (cutRoute_prefix h).length_le; omega)) Z)
    (hon : (rho h).OnCut (segPt ((route h)[g]'(by have := (cutRoute_prefix h).length_le; omega)) Z
        1)) :
    Z = rPred h g ∨ Z = (route h)[g + 1]'(by have := (cutRoute_prefix h).length_le; omega) := by
  have hW := qStar_contact h
  have hl := (cutRoute_prefix h).length_le
  have hnd := route_nodup h
  rcases rho_point_cases h hon with h0 | h1 | ⟨w, w1, w2, ew⟩ | ⟨m, hm, em⟩ |
      ⟨m, σ, hm, σ0, σ4, em⟩ | ⟨v, v0, v2, ev⟩
  · obtain ⟨n, -, e⟩ := h0
    have hx := congrArg Prod.fst e
    simp only [TwoEndedCut.ray0Pt, rho_X0 h] at hx
    exact absurd (by rw [← hx]; omega) (seg1_x_mod hZ)
  · have hx := (rho_ray1 h h1).1
    exact absurd (by rw [hx]; exact glueMid_k_mod h) (seg1_x_mod hZ)
  · have hs := sym2_of_segPt (pathPos_adjacent P (a := i)
      (by have := h.lt_len; have := h.lt_ik; omega))
      hZ (by omega) (by omega) (by norm_num : 1 ≤ 4) ew.symm
    rcases Sym2.eq_iff.mp hs with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact absurd (by rw [e1]; exact List.getElem_mem _) (route_i_not_mem h)
    · left
      obtain ⟨rest, hr⟩ := cutRoute_head h
      have h0 : (route h)[0]'(by omega) = pathPos P (i + 1) := by
        rw [cutRoute_getElem h (by omega)]; simp [hr]
      have := hnd.getElem_inj_iff.mp (e2.symm.trans h0.symm)
      subst this
      simp [rPred, e1]
  · rw [rW_vertexAt_route h hm] at em
    have := segPt_tile hZ (k := 1) (by norm_num) (c := ((route h)[m]'(by omega)) 0)
      (r := ((route h)[m]'(by omega)) 1) em
    omega
  · have hs := sym2_of_segPt ((rW h).adjacent_vertexAt hm) hZ σ0 σ4 (by norm_num : 1 ≤ 4) em.symm
    rw [rW_vertexAt_route h (by omega), rW_vertexAt_route h hm] at hs
    rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hnd.getElem_inj_iff.mp e1
      subst this
      right; exact e2.symm
    · have := hnd.getElem_inj_iff.mp e2
      left
      have hg0 : g ≠ 0 := by omega
      simp only [rPred, if_neg hg0]
      rw [rW_vertexAt_route h (by omega), ← e1]
      congr 1; omega
  · have hs := sym2_of_segPt (adj_tstar hW) hZ v0 (by omega) (by norm_num : 1 ≤ 4) ev.symm
    have hpos : 0 < (cutRoute h).length := rc_len_pos hW
    have hlt1 : (cutRoute h).length - 1 < (cutRoute h).length := Nat.sub_lt hpos Nat.one_pos
    have hlv : lastV (rW h) = (route h)[(cutRoute h).length - 1]'(lt_of_lt_of_le hlt1 hl) :=
      rW_vertexAt_route h hlt1
    rcases Sym2.eq_iff.mp hs with ⟨e1, -⟩ | ⟨e1, e2⟩
    · have := hnd.getElem_inj_iff.mp (hlv.symm.trans e1)
      omega
    · exfalso
      rw [← e1, ← e2, segPt_symm _ _ (by norm_num : 1 ≤ 4)] at ev
      have := segPt_index_inj (adj_tstar hW) ev
      omega

end Nbrs

/-! ## At `shieldBase` -/

section ShieldBase

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- The moved-back glue `k` bond is horizontal: `Bpt (4k+σ) = 4·bv_k + (dσ, 0)`, `d = ±1`. -/
theorem Bpt_k (h : IsShield S P i j k) : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
    ∀ σ ≤ 4, Bpt P i j (4 * k + σ) = (4 * bv P i j k 0 + d * σ, 4 * bv P i j k 1) := by
  have hlen := h.lt_len
  obtain ⟨-, -, hyP⟩ := glueMid_k h
  have hy : bv P i j (k + 1) 1 = bv P i j k 1 := by
    simp only [bv, Position.translate, Pi.add_apply]; rw [hyP]
  rcases segPt_cases (bv_adj (P := P) (i := i) (j := j) (n := k) (by omega)) with
    ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩
  · exact ⟨1, Or.inl rfl, fun σ hσ => by rw [Bpt_seg (by omega) hσ, e']; exact pt_eq (by ring) rfl⟩
  · exact ⟨-1, Or.inr rfl, fun σ hσ => by rw [Bpt_seg (by omega) hσ, e']; exact pt_eq (by ring) rfl⟩
  · omega
  · omega

theorem segPt_offgrid {A B : Position 2} (hAB : Adjacent A B) (σ : ℕ)
    (h1 : (segPt A B σ).1 % 4 = 2) (h2 : (segPt A B σ).2 % 4 = 1) : False := by
  rcases segPt_cases hAB with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] at h1 h2 <;>
    simp only at h1 h2 <;> omega

theorem shieldRayPt_one (h : IsShield S P i j k) :
    shieldRayPt P i j k 1 = shieldBase P i j k + stepVector north := by
  rw [stepVector_north]; unfold shieldRayPt
  exact pt_eq (by simp) (by simp)

/-- The north tail of `δ` starts at `shieldBase`. -/
theorem dlt_north (h : IsShield S P i j k) :
    (dlt h).cutPt (((4 * (k - j) : ℕ) : ℤ) + 1) = shieldBase P i j k + stepVector north := by
  have hjk := h.le_jk
  have em : (dlt h).core.pt (dlt h).m = shieldBase P i j k := by
    rw [← (dlt h).cutPt_nat le_rfl, dlt_m h, dlt_cutPt_core h le_rfl,
      show 4 * j + 2 + 4 * (k - j) = 4 * k + 2 by omega, Bpt_shieldBase h]
  have e := (dlt h).cutPt_ray1' 1
  rw [dlt_m h] at e
  rw [show (((4 * (k - j) : ℕ) : ℤ) + 1) = ((4 * (k - j) : ℕ) : ℤ) + ((1 : ℕ) : ℤ) by simp, e,
    ← shieldRayPt_one h]
  have hd : (dlt h).d1.coefficient = 1 := rfl
  unfold TwoEndedCut.X1 TwoEndedCut.y1 shieldRayPt
  rw [em, hd]; simp

theorem Bpt_k3_not_dlt (h : IsShield S P i j k) : ¬(dlt h).OnCut (Bpt P i j (4 * k + 3)) := by
  have hlen := h.lt_len
  have hjk := h.le_jk
  obtain ⟨d, hd, hB⟩ := Bpt_k h
  intro hon
  rcases ((dlt h).onCut_iff _).mp hon with ⟨u, hu, e⟩ | h0 | h1
  · rw [dlt_m h] at hu
    rw [← (dlt h).cutPt_nat (by rw [dlt_m h]; exact hu), dlt_cutPt_core h hu] at e
    have := Bpt_inj (by omega) (by omega) e
    omega
  · obtain ⟨n, -, e⟩ := dlt_ray0 h h0
    have hx := congrArg Prod.fst e
    simp only [TwoEndedCut.ray0Pt, rho_X0 h] at hx
    rw [hB 3 (by norm_num)] at hx
    simp only at hx
    rcases hd with rfl | rfl <;> omega
  · obtain ⟨n, -, e⟩ := dlt_ray1 h h1
    have hx := congrArg Prod.fst e
    simp only [shieldRayPt] at hx
    rw [← Bpt_shieldBase h, hB 3 (by norm_num), hB 2 (by norm_num)] at hx
    simp only at hx
    rcases hd with rfl | rfl <;> omega

/-- `δ` at `shieldBase`: it arrives along the glue `k` bond and leaves north. -/
theorem dlt_corner_k (h : IsShield S P i j k) (hjk : j < k) :
    (dlt h).IsCutStep (Bpt P i j (4 * k + 1)) (shieldBase P i j k) ∧
      (dlt h).IsCutStep (shieldBase P i j k) (shieldBase P i j k + stepVector north) := by
  have hm : 1 ≤ 4 * (k - j) := by omega
  refine ⟨⟨((4 * (k - j) - 1 : ℕ) : ℤ), ?_, ?_⟩, ⟨((4 * (k - j) : ℕ) : ℤ), ?_, dlt_north h⟩⟩
  · rw [dlt_cutPt_core h (by omega)]; congr 1; omega
  · rw [show ((4 * (k - j) - 1 : ℕ) : ℤ) + 1 = ((4 * (k - j) : ℕ) : ℤ) by omega,
      dlt_cutPt_core h le_rfl, ← Bpt_shieldBase h]; congr 1; omega
  · rw [dlt_cutPt_core h le_rfl, ← Bpt_shieldBase h]; congr 1; omega

/-- The point beyond `shieldBase` on the glue `k` bond is `δ`-right iff glue `k` points east. -/
theorem dlt_Bpt_k3 (h : IsShield S P i j k) (hjk : j < k) {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hB : ∀ σ ≤ 4, Bpt P i j (4 * k + σ) = (4 * bv P i j k 0 + d * σ, 4 * bv P i j k 1)) :
    (d = 1 → (dlt h).StrictRight (Bpt P i j (4 * k + 3))) ∧
      (d = -1 → ¬(dlt h).StrictRight (Bpt P i j (4 * k + 3))) := by
  obtain ⟨c1, c2⟩ := dlt_corner_k h hjk
  have hoff := Bpt_k3_not_dlt h
  have hsb := Bpt_shieldBase h
  rw [hB 2 (by norm_num)] at hsb
  rw [← hsb] at c1 c2
  rw [hB 1 (by norm_num)] at c1
  rw [hB 3 (by norm_num)] at hoff ⊢
  constructor
  · rintro rfl
    have g := (dlt h).g1_17 (h := east) (o := north) (e := east) c1 c2
      (by rw [stepVector_east]; exact pt_eq (by push_cast; ring) (by ring)) rfl
      (by rw [stepVector_east]; exact pt_eq (by push_cast; ring) (by ring)) hoff
    exact g.1.mpr order_ENE
  · rintro rfl hr
    have g := (dlt h).g1_17 (h := west) (o := north) (e := west) c1 c2
      (by rw [stepVector_west]; exact pt_eq (by push_cast; ring) (by ring)) rfl
      (by rw [stepVector_west]; exact pt_eq (by push_cast; ring) (by ring)) hoff
    exact not_order_WNW (g.1.mp hr)

/-- **`ρ` cannot run west through `shieldBase`**: the point above it would be right of `ρ`, hence
in `C`, but it is strictly left of `c` (Claim 3.4). -/
theorem rho_west_false (h : IsShield S P i j k) {K : ℤ} (hK : 1 ≤ K)
    (e0 : (rho h).cutPt (K - 1) = shieldBase P i j k + stepVector east)
    (e1 : (rho h).cutPt K = shieldBase P i j k)
    (e2 : (rho h).cutPt (K + 1) = shieldBase P i j k + stepVector west) : False := by
  have hW := qStar_contact h
  have hsx := shieldBase_x_mod h
  have hsy : (shieldBase P i j k).2 % 4 = 0 := by
    obtain ⟨d, -, hB⟩ := Bpt_k h
    rw [← Bpt_shieldBase h, hB 2 (by norm_num)]; simp only; omega
  have hoff : ¬(rho h).OnCut (shieldBase P i j k + stepVector north) := by
    intro hon
    have qx : (shieldBase P i j k + stepVector north).1 % 4 = 2 := by
      rw [stepVector_north]; simp only [Prod.fst_add]; omega
    have qy : (shieldBase P i j k + stepVector north).2 % 4 = 1 := by
      rw [stepVector_north]; simp only [Prod.snd_add]; omega
    rcases rho_point_cases h hon with h0 | h1 | ⟨w, -, -, ew⟩ | ⟨m, hm, em⟩ |
        ⟨m, σ, hm, -, -, em⟩ | ⟨v, -, -, ev⟩
    · obtain ⟨n, hn, e⟩ := h0
      have a := (rho h).cutPt_ray0' (n + 1)
      have b := (rho h).cutPt_ray0' n
      have hd0 : (rho h).d0.coefficient = -1 := rfl
      rw [hd0] at a b
      unfold TwoEndedCut.ray0Pt at e
      rw [hd0, stepVector_north] at e
      have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      simp only [Prod.fst_add, Prod.snd_add] at ex ey
      have : (rho h).cutPt (-((n + 1 : ℕ) : ℤ)) = (rho h).cutPt K := by
        rw [a, e1]; refine Prod.ext ?_ ?_ <;> simp only <;> push_cast <;> omega
      have := (rho h).cutPt_injective this
      omega
    · have hx := (rho_ray1 h h1).1
      rw [stepVector_north] at hx
      simp only [Prod.fst_add, add_zero] at hx
      exact Bpt_shieldBase_x h (by rw [Bpt_shieldBase h]; exact hx)
    · exact segPt_offgrid (pathPos_adjacent P (a := i)
        (by have := h.lt_len; have := h.lt_ik; omega))
        w (by rw [← ew]; exact qx) (by rw [← ew]; exact qy)
    · rw [em] at qx; simp only [scale4Position] at qx; omega
    · exact segPt_offgrid ((rW h).adjacent_vertexAt hm) σ (by rw [← em]; exact qx)
        (by rw [← em]; exact qy)
    · exact segPt_offgrid (adj_tstar hW) v (by rw [← ev]; exact qx) (by rw [← ev]; exact qy)
  have g := (rho h).g1_17 (h := west) (o := west) (e := north)
    (q := shieldBase P i j k + stepVector north)
    ⟨K - 1, rfl, by rw [sub_add_cancel]⟩ ⟨K, rfl, rfl⟩
    (by rw [e0, e1, add_assoc, stepVector_east, stepVector_west]
        refine Prod.ext ?_ ?_ <;> simp)
    (by rw [e1, e2]) (by rw [e1]) hoff
  have hr := g.1.mpr order_WWN
  have hc := (rcCut_nest hW).2.2.2.1 _ hr
  rw [← shieldRayPt_one h] at hc
  exact not_closedRight_of_strictLeft h.cut ((h.claim34 1).2.2 le_rfl) (Or.inr hc)

end ShieldBase

/-! ## The corner argument -/

section Corner

theorem cutPt_dir (κ : TwoEndedCut) (K : ℤ) :
    ∃ d : Direction 2, κ.cutPt K = κ.cutPt (K - 1) + stepVector d := by
  have := κ.cutPt_unitStep (K - 1)
  rw [sub_add_cancel] at this
  exact exists_dir this

/-- **G1.17 at a common cut point.**  `κ` and `σ` pass through `X = κ(U) = σ(S)`.  If `σ` leaves
to the strict left of `κ` and either arrives along `κ` (S1/S2) or from the strict right of `κ`
(S3), or if `σ` leaves backwards along `κ` arriving from its strict right (S4), then the next
point `κ(U+1)` of `κ`, when off `σ`, is strictly right of `σ`. -/
theorem corner_right (κ σ : TwoEndedCut) {U S : ℤ} (hX : κ.cutPt U = σ.cutPt S)
    (hoff : ¬σ.OnCut (κ.cutPt (U + 1)))
    (hcase : (κ.StrictLeft (σ.cutPt (S + 1)) ∧
        (σ.cutPt (S - 1) = κ.cutPt (U - 1) ∨ κ.StrictRight (σ.cutPt (S - 1)))) ∨
      (σ.cutPt (S + 1) = κ.cutPt (U - 1) ∧ κ.StrictRight (σ.cutPt (S - 1)))) :
    σ.StrictRight (κ.cutPt (U + 1)) := by
  obtain ⟨hk, ek⟩ := cutPt_dir κ U
  obtain ⟨ok, fk⟩ := cutPt_dir κ (U + 1)
  obtain ⟨hs, es⟩ := cutPt_dir σ S
  obtain ⟨os, fs⟩ := cutPt_dir σ (S + 1)
  rw [add_sub_cancel_right] at fk fs
  have hq : κ.cutPt (U + 1) = σ.cutPt S + stepVector ok := by rw [fk, hX]
  have gs := σ.g1_17 (h := hs) (o := os) (e := ok) ⟨S - 1, rfl, by rw [sub_add_cancel]⟩
    ⟨S, rfl, rfl⟩ es fs hq hoff
  apply gs.1.mpr
  have prevS : σ.cutPt (S - 1) = σ.cutPt S + stepVector hs.opposite := by
    rw [stepVector_opposite, es, add_neg_cancel_right]
  have prevK : κ.cutPt (U - 1) = κ.cutPt U + stepVector hk.opposite := by
    rw [stepVector_opposite, ek, add_neg_cancel_right]
  rcases hcase with ⟨hL, hin⟩ | ⟨hback, hR⟩
  · have hq' : σ.cutPt (S + 1) = κ.cutPt U + stepVector os := by rw [fs, hX]
    have gk := κ.g1_17 (h := hk) (o := ok) (e := os) ⟨U - 1, rfl, by rw [sub_add_cancel]⟩
      ⟨U, rfl, rfl⟩ ek fk hq' hL.1
    have o1 := gk.2.mp hL
    rcases hin with he | hR
    · have : stepVector hs = stepVector hk := by
        have a1 := es; have a2 := ek
        rw [he, ← hX] at a1
        exact add_left_cancel (a1.symm.trans a2)
      rw [stepVector_injective this]; exact o1
    · have hp : σ.cutPt (S - 1) = κ.cutPt U + stepVector hs.opposite := by rw [prevS, hX]
      have gk' := κ.g1_17 (h := hk) (o := ok) (e := hs.opposite)
          ⟨U - 1, rfl, by rw [sub_add_cancel]⟩
        ⟨U, rfl, rfl⟩ ek fk hp hR.1
      have o2 := gk'.1.mp hR
      have := order_s3 o1 o2
      rwa [Direction.opposite_opposite] at this
  · have hos : os = hk.opposite := by
      apply stepVector_injective
      have a1 : κ.cutPt U + stepVector os = κ.cutPt U + stepVector hk.opposite := by
        rw [← prevK, ← hback, fs, hX]
      exact add_left_cancel a1
    have hp : σ.cutPt (S - 1) = κ.cutPt U + stepVector hs.opposite := by rw [prevS, hX]
    have gk' := κ.g1_17 (h := hk) (o := ok) (e := hs.opposite) ⟨U - 1, rfl, by rw [sub_add_cancel]⟩
      ⟨U, rfl, rfl⟩ ek fk hp hR.1
    have := order_s4 (gk'.1.mp hR)
    rw [Direction.opposite_opposite] at this
    rw [hos]; exact this

end Corner

/-! ## Reverse incoming: the moved-back curve followed backwards -/

section Reverse

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem rl (h : IsShield S P i j k) : (cutRoute h).length ≤ (route h).length :=
  (cutRoute_prefix h).length_le

theorem rho_bond (h : IsShield S P i j k) {g σ : ℕ} (hg : g + 1 < (cutRoute h).length)
    (hσ : σ ≤ 4) :
    (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) =
      segPt ((route h)[g]'(by have := rl h; omega)) ((route h)[g + 1]'(by have := rl h; omega))
          σ := by
  have := rcCut_bond (qStar_contact h) hg hσ
  rwa [rW_vertexAt_route h (by omega), rW_vertexAt_route h hg] at this

theorem route_zero (h : IsShield S P i j k) (h0 : 0 < (cutRoute h).length) :
    (route h)[0]'(by have := rl h; omega) = bv P i j (j + 1) := by
  obtain ⟨rest, hr⟩ := cutRoute_head h
  rw [cutRoute_getElem h h0, bv_j_succ h]; simp [hr]

theorem dlt_cutPt_vertex (h : IsShield S P i j k) {a : ℕ} (ha1 : j + 1 ≤ a) (hak : a ≤ k) :
    (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ)) = scale4Position (bv P i j a) ∧
    (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) + 1) = segPt (bv P i j a) (bv P i j (a + 1)) 1 ∧
    (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1) =
        segPt (bv P i j a) (bv P i j (a - 1)) 1 := by
  have hlen := h.lt_len
  refine ⟨?_, ?_, ?_⟩
  · rw [dlt_cutPt_core h (by omega), show 4 * j + 2 + (4 * a - 4 * j - 2) = 4 * a by omega,
      Bpt_vertex (by omega)]
  · rw [show ((4 * a - 4 * j - 2 : ℕ) : ℤ) + 1 = ((4 * a - 4 * j - 1 : ℕ) : ℤ) by omega,
      dlt_cutPt_core h (by omega), show 4 * j + 2 + (4 * a - 4 * j - 1) = 4 * a + 1 by omega,
      Bpt_seg (by omega) (by norm_num)]
  · rw [show ((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1 = ((4 * a - 4 * j - 3 : ℕ) : ℤ) by omega,
      dlt_cutPt_core h (by omega), show 4 * j + 2 + (4 * a - 4 * j - 3) = 4 * (a - 1) + 3 by omega,
      Bpt_seg (by omega) (by norm_num), show a - 1 + 1 = a by omega,
      segPt_symm _ _ (by norm_num : 3 ≤ 4)]

/-- **A reversed moved-back glue `k` bond** `bv_{k+1} → bv_k` on the route is impossible: for an
east glue `ρ` runs west through `shieldBase` (Claim 3.4); for a west glue its first micro point
is strictly left of `δ` before the first departure. -/
theorem rb_false (h : IsShield S P i j k) (hjk : j < k) {m : ℕ} (hm : m + 1 < (cutRoute h).length)
    (e1 : (route h)[m]'(by have := rl h; omega) = bv P i j (k + 1))
    (e2 : (route h)[m + 1]'(by have := rl h; omega) = bv P i j k)
    (hcl : (dlt h).ClosedRight ((rho h).cutPt ((2 + 4 * m + 1 : ℕ) : ℤ))) : False := by
  have hlen := h.lt_len
  obtain ⟨d, hd, hB⟩ := Bpt_k h
  have hpt : ∀ σ τ, σ ≤ 4 → σ + τ = 4 →
      (rho h).cutPt ((2 + 4 * m + σ : ℕ) : ℤ) = Bpt P i j (4 * k + τ) := by
    intro σ τ hσ hστ
    rw [rho_bond h hm hσ, e1, e2, segPt_symm _ _ hσ, show 4 - σ = τ by omega,
      Bpt_seg (by omega) (by omega)]
  rcases hd with rfl | rfl
  · apply rho_west_false h (K := ((2 + 4 * m + 2 : ℕ) : ℤ)) (by omega)
    · rw [show ((2 + 4 * m + 2 : ℕ) : ℤ) - 1 = ((2 + 4 * m + 1 : ℕ) : ℤ) by omega,
        hpt 1 3 (by norm_num) rfl, ← Bpt_shieldBase h, hB 3 (by norm_num), hB 2 (by norm_num),
        stepVector_east]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
    · rw [hpt 2 2 (by norm_num) rfl, Bpt_shieldBase h]
    · rw [show ((2 + 4 * m + 2 : ℕ) : ℤ) + 1 = ((2 + 4 * m + 3 : ℕ) : ℤ) by omega,
        hpt 3 1 (by norm_num) rfl, ← Bpt_shieldBase h, hB 1 (by norm_num), hB 2 (by norm_num),
        stepVector_west]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  · rw [hpt 1 3 (by norm_num) rfl] at hcl
    rcases hcl with hc | hr
    · exact Bpt_k3_not_dlt h hc
    · exact (dlt_Bpt_k3 h hjk (Or.inr rfl) hB).2 rfl hr

/-- **S4, tracked backwards.**  If the route arrives at `r_{b+1} = bv_c` and then follows the
moved-back curve backwards to `bv_{c−1}`, then — following it back while it stays on the moved-back
curve — some earlier route vertex leaves the moved-back curve, and there `δ`'s next micro point
is strictly right of `ρ`: an excursion.  Reaching `r_0 = bv_{j+1}` or `bv_{k+1}` is impossible. -/
theorem s4_false (h : IsShield S P i j k) (hjk : j < k) : ∀ b c : ℕ,
    (hb : b + 1 < (cutRoute h).length) →
    (route h)[b]'(by have := rl h; omega) = bv P i j c →
    (route h)[b + 1]'(by have := rl h; omega) = bv P i j (c - 1) → j + 2 ≤ c → c ≤ k →
    (∀ u ≤ 2 + 4 * b, (dlt h).ClosedRight ((rho h).cutPt (u : ℤ))) → False := by
  have hlen := h.lt_len
  have hnd := route_nodup h
  intro b
  induction b with
  | zero =>
    intro c hb e0 _ hc _ _
    have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega)
        ((route_zero h (by omega)).symm.trans e0)
    omega
  | succ b ih =>
    intro c hb e0 e1 hc1 hck hcl
    by_cases hp : (route h)[b]'(by have := rl h; omega) = bv P i j (c + 1)
    · rcases Nat.lt_or_ge c k with hlt | hge
      · exact ih (c + 1) (by omega) hp (by rw [show c + 1 - 1 = c by omega]; exact e0) (by omega)
          hlt
          (fun u hu => hcl u (by omega))
      · obtain rfl : c = k := by omega
        exact rb_false h hjk (m := b) (by omega) hp e0 (hcl _ (by omega))
    by_cases hq : (route h)[b]'(by have := rl h; omega) = bv P i j (c - 1)
    · have := hnd.getElem_inj_iff.mp (hq.trans e1.symm)
      omega
    obtain ⟨hX, hDn, hDp⟩ := dlt_cutPt_vertex h (a := c) (by omega) hck
    have hadjp : Adjacent (bv P i j c) ((route h)[b]'(by have := rl h; omega)) := by
      rw [← e0]; exact (route_adj h (g := b) (by have := rl h; omega)).symm
    have hnext : (rho h).cutPt (((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) + 1) =
        (dlt h).cutPt (((4 * c - 4 * j - 2 : ℕ) : ℤ) - 1) := by
      rw [hDp, show ((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) + 1 = ((2 + 4 * (b + 1) + 1 : ℕ) : ℤ) by omega,
        rho_bond h hb (by norm_num), e0, e1]
    have hRp : (dlt h).StrictRight ((rho h).cutPt (((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) - 1)) := by
      rw [show ((2 + 4 * (b + 1) + 0 : ℕ) : ℤ) - 1 = ((2 + 4 * b + 3 : ℕ) : ℤ) by omega]
      have hc := hcl (2 + 4 * b + 3) (by omega)
      rw [rho_bond h (g := b) (by omega) (by norm_num), e0, segPt_symm _ _ (by norm_num : 3 ≤ 4)]
        at hc ⊢
      rcases hc with hon | hr
      · exfalso
        rcases dlt_nbr h (c := c) (by omega) hck hadjp hon with h1 | h1
        · exact hq h1
        · exact hp h1
      · exact hr
    have hoff : ¬(rho h).OnCut ((dlt h).cutPt (((4 * c - 4 * j - 2 : ℕ) : ℤ) + 1)) := by
      rw [hDn]
      intro hon
      rw [← e0] at hon
      have hadj : Adjacent ((route h)[b + 1]'(by have := rl h; omega)) (bv P i j (c + 1)) := by
        rw [e0]; exact bv_adj (by omega)
      rcases rho_nbr h (g := b + 1) hb hadj hon with h1 | h1
      · apply hp
        rw [h1]; simp only [rPred, show b + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
        exact (rW_vertexAt_route h (g := b) (by omega)).symm
      · have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (h1.trans e1)
        omega
    have hR := corner_right (dlt h) (rho h) (U := ((4 * c - 4 * j - 2 : ℕ) : ℤ))
      (S := ((2 + 4 * (b + 1) + 0 : ℕ) : ℤ))
      (by rw [hX, rho_bond h hb (by norm_num), segPt_zero, e0]) hoff (Or.inr ⟨hnext, hRp⟩)
    rw [hDn] at hR
    exact excursion_false h (b := b + 1) (c := c) (by omega) (by omega) hck e0
      (by rw [Bpt_seg (by omega) (by norm_num)]; exact hR)

end Reverse

/-! ## The first departure -/

section Departure

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **First departure at a route vertex** `r_g = bv_a` (S1–S4). -/
theorem lattice_false (h : IsShield S P i j k) (hjk : j < k) {g a : ℕ}
    (hg : g + 1 < (cutRoute h).length)
    (hga : (route h)[g]'(by have := rl h; omega) = bv P i j a) (ha1 : j + 1 ≤ a) (hak : a ≤ k)
    (hnotcut : ∀ K : ℤ, (rho h).cutPt ((2 + 4 * g : ℕ) : ℤ) = (dlt h).cutPt K →
      ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1) = (dlt h).cutPt (K + 1) ∨
        (rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1) = (dlt h).cutPt (K - 1)) → False)
    (hcl : ∀ u ≤ 2 + 4 * g, (dlt h).ClosedRight ((rho h).cutPt (u : ℤ)))
    (hend : ¬(dlt h).OnCut ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1)) →
      (dlt h).StrictLeft ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1))) : False := by
  have hlen := h.lt_len
  have hl := rl h
  obtain ⟨hX, hDn, hDp⟩ := dlt_cutPt_vertex h ha1 hak
  have hS : (rho h).cutPt ((2 + 4 * g : ℕ) : ℤ) = scale4Position (bv P i j a) := by
    have := rho_bond h hg (σ := 0) (by norm_num)
    rw [Nat.add_zero] at this
    rw [this, segPt_zero, hga]
  have hRn : (rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) + 1) =
      segPt (bv P i j a) ((route h)[g + 1]'(by omega)) 1 := by
    rw [show ((2 + 4 * g : ℕ) : ℤ) + 1 = ((2 + 4 * g + 1 : ℕ) : ℤ) by push_cast; ring,
      rho_bond h hg (by norm_num), hga]
  have hXS := hX.trans hS.symm
  have hadjn : Adjacent (bv P i j a) ((route h)[g + 1]'(by omega)) := by
    rw [← hga]; exact route_adj h (by omega)
  have hnn1 : (route h)[g + 1]'(by omega) ≠ bv P i j (a + 1) := fun e =>
    hnotcut _ hXS.symm (Or.inl (by rw [hRn, hDn, e]))
  have hnn2 : (route h)[g + 1]'(by omega) ≠ bv P i j (a - 1) := fun e =>
    hnotcut _ hXS.symm (Or.inr (by rw [hRn, hDp, e]))
  have hL := hend (by
    rw [hRn]; intro hon
    rcases dlt_nbr h ha1 hak hadjn hon with e | e
    · exact hnn2 e
    · exact hnn1 e)
  have hadjd : Adjacent ((route h)[g]'(by omega)) (bv P i j (a + 1)) := by
    rw [hga]; exact bv_adj (by omega)
  have finish : rPred h g ≠ bv P i j (a + 1) →
      ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) - 1) =
          (dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1) ∨
        (dlt h).StrictRight ((rho h).cutPt (((2 + 4 * g : ℕ) : ℤ) - 1))) → False := by
    intro hpn hin
    have hoff : ¬(rho h).OnCut ((dlt h).cutPt (((4 * a - 4 * j - 2 : ℕ) : ℤ) + 1)) := by
      rw [hDn, ← hga]; intro hon
      rcases rho_nbr h hg hadjd hon with e | e
      · exact hpn e.symm
      · exact hnn1 e.symm
    have hR := corner_right (dlt h) (rho h) hXS hoff (Or.inl ⟨hL, hin⟩)
    rw [hDn] at hR
    exact excursion_false h (b := g) (c := a) (by omega) ha1 hak hga
      (by rw [Bpt_seg (by omega) (by norm_num)]; exact hR)
  rcases g with _ | g
  · have ha : a = j + 1 := by
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega)
        ((route_zero h (by omega)).symm.trans hga)
      omega
    apply finish
    · simp only [rPred, if_true]
      rw [← bv_j h]; intro e
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) e
      omega
    · left
      rw [show ((2 + 4 * 0 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by norm_num,
        show ((4 * a - 4 * j - 2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
        rho_cutPt_entry h (by norm_num), dlt_cutPt_core h (by omega)]
  · have hpred : rPred h (g + 1) = (route h)[g]'(by omega) := by
      simp only [rPred, show g + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
      exact rW_vertexAt_route h (by omega)
    have hRp : (rho h).cutPt (((2 + 4 * (g + 1) : ℕ) : ℤ) - 1) =
        segPt (bv P i j a) ((route h)[g]'(by omega)) 1 := by
      rw [show ((2 + 4 * (g + 1) : ℕ) : ℤ) - 1 = ((2 + 4 * g + 3 : ℕ) : ℤ) by omega,
        rho_bond h (g := g) (by omega) (by norm_num), hga, segPt_symm _ _ (by norm_num : 3 ≤ 4)]
    by_cases p1 : (route h)[g]'(by omega) = bv P i j (a + 1)
    · rcases Nat.lt_or_ge a k with hlt | hge
      · exact s4_false h hjk g (a + 1) (by omega) p1 (by rw [show a + 1 - 1 = a by omega]; exact
                                                          hga)
          (by omega) (by omega) (fun u hu => hcl u (by omega))
      · obtain rfl : a = k := by omega
        exact rb_false h hjk (m := g) (by omega) p1 hga (hcl _ (by omega))
    apply finish (by rw [hpred]; exact p1)
    by_cases p2 : (route h)[g]'(by omega) = bv P i j (a - 1)
    · left; rw [hRp, hDp, p2]
    · right
      have hc := hcl (2 + 4 * g + 3) (by omega)
      rw [show ((2 + 4 * g + 3 : ℕ) : ℤ) = ((2 + 4 * (g + 1) : ℕ) : ℤ) - 1 by omega, hRp] at hc
      rw [hRp]
      rcases hc with hon | hr
      · exfalso
        have hadjp : Adjacent (bv P i j a) ((route h)[g]'(by omega)) := by
          rw [← hga]; exact (route_adj h (g := g) (by omega)).symm
        rcases dlt_nbr h ha1 hak hadjp hon with e | e
        · exact p2 e
        · exact p1 e
      · exact hr

/-- **First departure inside a bond**: only possible as a straight continuation through
`shieldBase`, which is excluded at both glue orientations. -/
theorem nonlattice_false (h : IsShield S P i j k) (hjk : j < k) {g σ u : ℕ}
    (hg : g + 1 < (cutRoute h).length) (hσ0 : 0 < σ) (hσ4 : σ < 4) (hu2 : 2 ≤ u)
    (hu : u ≤ 4 * (k - j))
    (he : (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) = (dlt h).cutPt (u : ℤ))
    (hnotcut : ∀ K : ℤ, (rho h).cutPt ((2 + 4 * g + σ : ℕ) : ℤ) = (dlt h).cutPt K →
      ((rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1) = (dlt h).cutPt (K + 1) ∨
        (rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1) = (dlt h).cutPt (K - 1)) → False)
    (hend : ¬(dlt h).OnCut ((rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1)) →
      (dlt h).StrictLeft ((rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1))) : False := by
  have hlen := h.lt_len
  have hl := rl h
  obtain ⟨t, ht⟩ : ∃ t, t = 4 * j + 2 + u := ⟨_, rfl⟩
  have hB : (dlt h).cutPt (u : ℤ) = Bpt P i j t := by rw [dlt_cutPt_core h hu, ht]
  have hβ := rho_bond h hg hσ4.le
  have hβ1 : (rho h).cutPt (((2 + 4 * g + σ : ℕ) : ℤ) + 1) =
      segPt ((route h)[g]'(by omega)) ((route h)[g + 1]'(by omega)) (σ + 1) := by
    rw [show ((2 + 4 * g + σ : ℕ) : ℤ) + 1 = ((2 + 4 * g + (σ + 1) : ℕ) : ℤ) by push_cast; ring,
      rho_bond h hg (by omega)]
  have hadj := route_adj h (g := g) (by omega)
  have e1 := hβ.symm.trans (he.trans hB)
  by_cases h4 : t % 4 = 0
  · rw [show t = 4 * (t / 4) by omega, Bpt_vertex (by omega)] at e1
    have := segPt_tile hadj hσ4 (c := bv P i j (t / 4) 0) (r := bv P i j (t / 4) 1) e1
    omega
  rw [Bpt_mod h (by omega)] at e1
  obtain ⟨n, hn⟩ : ∃ n, n = t / 4 := ⟨_, rfl⟩
  rw [← hn] at e1
  have hs := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := n) (by omega)) hadj
    (Nat.pos_of_ne_zero h4) (Nat.mod_lt _ (by norm_num)) hσ4.le e1.symm
  rcases Sym2.eq_iff.mp hs with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · rw [← f1, ← f2] at e1 hβ1
    have hσt := segPt_index_inj (bv_adj (by omega)) e1
    by_cases ht2 : t + 1 ≤ 4 * k + 2
    · apply hnotcut u he (Or.inl ?_)
      rw [hβ1, show (u : ℤ) + 1 = ((u + 1 : ℕ) : ℤ) by push_cast; ring,
        dlt_cutPt_core h (by omega), show 4 * j + 2 + (u + 1) = 4 * n + (σ + 1) by omega,
        Bpt_seg (by omega) (by omega)]
    · obtain rfl : n = k := by omega
      obtain rfl : σ = 2 := by omega
      obtain ⟨d, hd, hBk⟩ := Bpt_k h
      rcases hd with rfl | rfl
      · have e3 : (rho h).cutPt (((2 + 4 * g + 2 : ℕ) : ℤ) + 1) = Bpt P i j (4 * n + 3) := by
          rw [hβ1, Bpt_seg (by omega) (by norm_num)]
        have hL := hend (by rw [e3]; exact Bpt_k3_not_dlt h)
        rw [e3] at hL
        exact not_closedRight_of_strictLeft _ hL
          (Or.inr ((dlt_Bpt_k3 h hjk (Or.inl rfl) hBk).1 rfl))
      · apply rho_west_false h (K := ((2 + 4 * g + 2 : ℕ) : ℤ)) (by omega)
        · rw [show ((2 + 4 * g + 2 : ℕ) : ℤ) - 1 = ((2 + 4 * g + 1 : ℕ) : ℤ) by omega,
            rho_bond h hg (by norm_num), ← f1, ← f2, ← Bpt_seg (by omega) (by norm_num),
            ← Bpt_shieldBase h, hBk 1 (by norm_num), hBk 2 (by norm_num), stepVector_east]
          refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
        · rw [hβ, ← f1, ← f2, ← Bpt_seg (by omega) (by norm_num), Bpt_shieldBase h]
        · rw [hβ1, ← Bpt_seg (by omega) (by norm_num), ← Bpt_shieldBase h, hBk 3 (by norm_num),
            hBk 2 (by norm_num), stepVector_west]
          refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
  · rw [← f1, ← f2] at e1 hβ1
    rw [segPt_symm _ _ hσ4.le] at e1
    have hσt := segPt_index_inj (bv_adj (by omega)) e1
    apply hnotcut u he (Or.inr ?_)
    rw [hβ1, segPt_symm _ _ (by omega : σ + 1 ≤ 4), show (u : ℤ) - 1 = ((u - 1 : ℕ) : ℤ) by omega,
      dlt_cutPt_core h (by omega), show 4 * j + 2 + (u - 1) = 4 * n + (4 - (σ + 1)) by omega,
      Bpt_seg (by omega) (by omega)]

/-- **Row 33 — Claim 3.13** (mrw. 1330–1654): `E[r̂ + P_iP_j]` is in `D`, edge-aware, for a
shield with `j < k`. -/
theorem translatedRouteInD (h : IsShield S P i j k) (hjk : j < k) : TranslatedRouteInD h := by
  apply translatedRouteInD_of_steps h
  by_contra hne
  push Not at hne
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := rl h
  have hM : rcM (rW h) = 2 + 4 * ((cutRoute h).length - 1) := rfl
  have hpos : 0 < (cutRoute h).length := rc_len_pos hW
  have h0 : (dlt h).OnCut ((rho h).cutPt ((0 : ℕ) : ℤ)) :=
    ⟨0, by rw [rho_cutPt_entry h (Nat.zero_le _), ← dlt_cutPt_core h (Nat.zero_le _)]; rfl⟩
  obtain ⟨s, hsn, -, -, hon, hprops, hcl, hend⟩ := (dlt h).g1_16'
    (fun u : ℕ => (rho h).cutPt (u : ℤ)) (rcM (rW h))
    (fun u _ => by have := (rho h).cutPt_unitStep (u : ℤ); push_cast; exact this) h0 hne
  try push_cast at hprops hend
  have hnotcut : ∀ K : ℤ, (rho h).cutPt (s : ℤ) = (dlt h).cutPt K →
      ((rho h).cutPt ((s : ℤ) + 1) = (dlt h).cutPt (K + 1) ∨
        (rho h).cutPt ((s : ℤ) + 1) = (dlt h).cutPt (K - 1)) → False := by
    intro K e1 e2
    obtain ⟨E, hE⟩ := UnitEdge.exists_traverses ((rho h).cutPt_unitStep (s : ℤ))
    apply (hprops E hE).1
    rcases e2 with e2 | e2
    · exact ⟨K, by rw [← e1, ← e2]; exact hE⟩
    · exact ⟨K - 1, by rw [sub_add_cancel, ← e1, ← e2]; exact (UnitEdge.traverses_comm _ _ _).mp hE⟩
  have hs2 : 2 ≤ s := by
    by_contra hs2
    apply hnotcut s (by rw [rho_cutPt_entry h (by omega), ← dlt_cutPt_core h (by omega)])
        (Or.inl ?_)
    rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by push_cast; ring, rho_cutPt_entry h (by omega),
      dlt_cutPt_core h (by omega)]
  rcases ((dlt h).onCut_iff _).mp hon with ⟨u, hu, eu⟩ | hr0 | hr1
  · have hu' : u ≤ 4 * (k - j) := by rw [dlt_m h] at hu; exact hu
    have eu' : (rho h).cutPt (s : ℤ) = (dlt h).cutPt (u : ℤ) :=
      eu.symm.trans ((dlt h).cutPt_nat hu).symm
    have hu2 : 2 ≤ u := by
      by_contra hu2
      rw [dlt_cutPt_core h hu', ← rho_cutPt_entry h (by omega)] at eu'
      have := (rho h).cutPt_injective eu'
      omega
    obtain ⟨g, σ, hσ4, hsg⟩ : ∃ g σ, σ < 4 ∧ s = 2 + 4 * g + σ :=
      ⟨(s - 2) / 4, (s - 2) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    have hg : g + 1 < (cutRoute h).length := by omega
    subst hsg
    by_cases hσ : σ = 0
    · subst hσ
      rw [Nat.add_zero] at eu' hnotcut hcl hend
      have e2 := rho_bond h hg (σ := 0) (by norm_num)
      rw [Nat.add_zero, segPt_zero, eu', dlt_cutPt_core h hu'] at e2
      have h4 := Bpt_lattice h (by omega) e2
      rw [show 4 * j + 2 + u = 4 * ((4 * j + 2 + u) / 4) by omega, Bpt_vertex (by omega)] at e2
      have hga := (scale4_inj e2).symm
      exact lattice_false h hjk hg hga (by omega) (by omega)
        (fun K a b => hnotcut K (by exact_mod_cast a) (by exact_mod_cast b))
        (fun v hv => hcl v hv) (by exact_mod_cast hend)
    · exact nonlattice_false h hjk hg (Nat.pos_of_ne_zero hσ) hσ4 hu2 hu' eu'
        (fun K a b => hnotcut K (by exact_mod_cast a) (by exact_mod_cast b))
        (by exact_mod_cast hend)
  · obtain ⟨n, hn, e⟩ := dlt_ray0 h hr0
    have a := (rho h).cutPt_ray0' n
    unfold TwoEndedCut.ray0Pt at e
    rw [e] at a
    have := (rho h).cutPt_injective a
    omega
  · exact rho_not_dlt_ray1 h ⟨s, rfl⟩ hr1

end Departure

/-- **Row 33 in the shape consumed by `shieldLemma_of_rows`** (its hypothesis `hD`). -/
theorem translatedRouteInD_rows :
    ∀ (S : System 2 Label), S.TemperatureOne →
      ∀ (parent : Node 2 (GluePort Label)) (P : TypedPath 2 S.glue.interactionLaw),
        SeedAnchored S parent P →
        ∀ i j k (h : IsShield S P i j k),
          P.nodes.length = k + 2 → j < k → TranslatedRouteInD h :=
  fun _ _ _ _ _ _ _ _ h _ hjk => translatedRouteInD h hjk

end Route
end MRW20
end Tile
