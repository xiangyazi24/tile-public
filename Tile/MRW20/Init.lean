/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.TwoWay
import Tile.MRW20.Route.Contacts
import Tile.Geometry.Planar.TwoEndedCutContact

/-!
# MRW20 Claim 3.15: the initial contact `(u₀, m₀, v₀)` (rows 35a, 35)

MRW20 PLAN v10 §2 rows **35a** (mrw. 1828–1849) and **35** (Claim 3.15, mrw. 1795–1902).

> Let `b` be the index with `R_b = P_{m₀}`.  Let `a ∈ {0, …, b−1}` be the largest index such that
> there is `v₀ ∈ {i+1, …, k}` with `R_a + P_iP_j = P_{v₀}` (`a = 0`, `v₀ = j+1` works).

Reading (S2a §5, repair of row 35a: **maximise the route index `a`**, not `v₀`; uniqueness of
`v₀` is concluded).  The route is `r̂ = Route.cutRoute h`; in the clean branch of row 34 the
positions of `R` are exactly `r̂` (`TwoWay.cleanPrefix h = cutRoute h`), so indices of `R` are
indices of `r̂` and `R_s = routeNode (r̂_s)`.  `rv r n` is the total accessor of the word `r`.

* Row 35a, `initial_contact`: from `pos(P_{m₀}) ∈ r̂` (the first paragraph of the proof of
  Claim 3.15, mrw. 1805–1825: `R` crosses `L_{m₀}` exactly at `pos(P_{m₀})`; recorded as the
  premise `hb`, see below) and `j < k`: the unique route index `b` of `P_{m₀}`, `0 < b`, the
  largest contact index `a < b` with a unique `v₀`, and no contact at any route index in
  `(a, b)`.  `initial_contact_upto_b` adds index `b` itself (by Claim 3.6 (2): `P_{m₀} + P_iP_j`
  is the top of `L_{m₀} + P_iP_j`, which misses `E[P_{i+1..k}]`), i.e. the tile-level form of
  Conclusion 4: `{R_{a..b}} + P_iP_j` meets `P_{i+1..k}` only in `R_a + P_iP_j = P_{v₀}`.
* `routeNode_m0`: in the clean branch `R_b = P_{m₀}` as a typed node.
* Row 35 pieces proved here: `contact_ge_succ_j` (`v₀ ≥ j + 1` given row 33 and Claim 3.12),
  `seam_typed` (Conclusion 2 as typed nodes, `P_{u₀} = P_{v₀} + P_jP_i`, in the clean branch
  whenever `R_a = pos(P_{u₀})`).
* Open for row 35: `pos(P_{m₀}) ∈ r̂` (planar crossing of `L_{m₀}`), Conclusion 1 (`u₀ ≤ m₀ ≤ v₀`,
  needs Claim 3.10 = row 29 and Claim 3.13), Conclusion 3 (`⊆ C⁺`), and the micro-level
  (edge-aware) form of Conclusion 4.  See `comms/route3-report.md`.
-/

namespace Tile
namespace MRW20
namespace Init

open Geometry Geometry.Planar ATAM ATAM.Paths Route TwoWay

variable {Label : Type*} [DecidableEq Label]

/-- Total accessor of a word of positions. -/
def rv (r : List (Position 2)) (n : ℕ) : Position 2 := r.getD n 0

theorem rv_eq {r : List (Position 2)} {n : ℕ} (hn : n < r.length) : rv r n = r[n] := by
  unfold rv; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 35a.**  A translated contact at route index `a`: `r̂_a + P_iP_j = pos(P_v)`,
`i+1 ≤ v ≤ k`. -/
def Contact (h : IsShield S P i j k) (a v : ℕ) : Prop :=
  i + 1 ≤ v ∧ v ≤ k ∧ Position.translate (fwdShift P i j) (rv (cutRoute h) a) = pathPos P v

theorem rv_zero (h : IsShield S P i j k) : rv (cutRoute h) 0 = pathPos P (i + 1) := by
  obtain ⟨rest, hr⟩ := cutRoute_head h
  rw [hr]; rfl

/-- **Row 35a — the initial contact** (mrw. 1828–1849; repair: maximise the route index `a`).
If `pos(P_{m₀})` is a vertex of `r̂` and `j < k`, then `P_{m₀}` is at a unique route index
`b > 0`, there is a largest route index `a < b` with a translated contact, its source index `v₀`
is unique, and no route index strictly between `a` and `b` has a translated contact. -/
theorem initial_contact (h : IsShield S P i j k) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (hb : pathPos P m₀ ∈ cutRoute h) :
    ∃ b a v₀, b < (cutRoute h).length ∧ a < b ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      Contact h a v₀ ∧
      (∀ b', b' < (cutRoute h).length → rv (cutRoute h) b' = pathPos P m₀ → b' = b) ∧
      (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' < b → ∀ v, ¬Contact h a' v := by
  classical
  have hk := h.lt_len
  have hij := h.lt_ij
  have h35 := h.claim35 hjk hm
  have hmk := hm.eligible.hi
  obtain ⟨b, hbl, hbget⟩ := List.mem_iff_getElem.mp hb
  have hrb : rv (cutRoute h) b = pathPos P m₀ := by rw [rv_eq hbl]; exact hbget
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [rv_zero h] at hrb
    have := pathPos_inj P (by omega) (by omega) hrb
    omega
  have hc0 : Contact h 0 (j + 1) := ⟨by omega, hjk, by rw [rv_zero h, h.fwd_succ]⟩
  let F : Finset ℕ := (Finset.range b).filter fun a => ∃ v, Contact h a v
  have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), _, hc0⟩
  obtain ⟨a, haF, hmax⟩ := F.exists_max_image id ⟨0, h0F⟩
  obtain ⟨hab, v₀, hv₀⟩ := Finset.mem_filter.mp haF
  rw [Finset.mem_range] at hab
  refine ⟨b, a, v₀, hbl, hab, hrb, hv₀, ?_, ?_, ?_⟩
  · intro b' hb' hrb'
    rw [rv_eq hb'] at hrb'
    exact ((cutRoute_facts h).1.getElem_inj_iff).mp (hrb'.trans hbget.symm)
  · rintro v ⟨-, hv2, hv⟩
    have := hv₀.2.1
    exact pathPos_inj P (by omega) (by omega) (hv.symm.trans hv₀.2.2)
  · intro a' ha' ha'b v hc
    have := hmax a' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha'b, v, hc⟩)
    simp only [id] at this
    omega

/-- **Row 35a/35, index `b`** (Claim 3.6 (2), `n = 1`): `P_{m₀} + P_iP_j` is not a tile of
`P_{i+1..k}`. -/
theorem no_contact_m0 (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) (v : ℕ)
    (hv1 : i + 1 ≤ v) (hv2 : v ≤ k) :
    Position.translate (fwdShift P i j) (pathPos P m₀) ≠ pathPos P v := by
  have hk := h.lt_len
  intro e
  have h36 := (h.claim36 hm).2 1 one_pos (4 * v) (by omega) (by omega)
  apply h36
  rw [embPt_tile P (by omega), ← e]
  simp only [domRayShift, Set.mem_ofPred_eq, scale4Position, Position.translate, fwdShift,
    Pi.add_apply, Pi.sub_apply, Nat.cast_one, one_mul]
  omega

/-- **Row 35a with index `b`** (tile-level Conclusion 4 of Claim 3.15): no route index in
`(a, b]` has a translated contact. -/
theorem initial_contact_upto_b (h : IsShield S P i j k) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (hb : pathPos P m₀ ∈ cutRoute h) :
    ∃ b a v₀, b < (cutRoute h).length ∧ a < b ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v := by
  obtain ⟨b, a, v₀, hbl, hab, hrb, hc, -, huniq, hlater⟩ := initial_contact h hjk hm hb
  refine ⟨b, a, v₀, hbl, hab, hrb, hc, huniq, fun a' ha' ha'b v hc' => ?_⟩
  rcases lt_or_eq_of_le ha'b with hlt | rfl
  · exact hlater a' ha' hlt v hc'
  · obtain ⟨hv1, hv2, e⟩ := hc'
    rw [hrb] at e
    exact no_contact_m0 h hm v hv1 hv2 e

/-- **Row 35a, typed.**  In the clean branch of row 34 (`pos(R) = r̂`), the node of `R` at
`pos(P_{m₀})` is `P_{m₀}` itself. -/
theorem routeNode_m0 (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (hfull : cleanPrefix h = cutRoute h) (hb : pathPos P m₀ ∈ cutRoute h) :
    routeNode P i j k (pathPos P m₀) = pathNode P m₀ := by
  have hk := h.lt_len
  rw [← hfull] at hb
  obtain ⟨hb1, hb2⟩ := mem_cleanPrefix h hb
  have ha := routeTile_agrees (P := P) (i := i) (j := j) (k := k) (by omega)
    (orig_or_trans h hb1) hb2
  have e : (pathNode P m₀).2 = routeTile P i j k (pathPos P m₀) :=
    ha.1 m₀ hm.eligible.lo hm.eligible.hi rfl
  unfold routeNode; rw [← e]; rfl

/-- **Row 35, `v₀ ≥ j + 1`** (mrw. 1899–1901 in the paper's case analysis; here direct):
given row 33, every translated route vertex is in `D`, and Claim 3.12 puts `P_{0..j}` strictly
left of `d`. -/
theorem contact_ge_succ_j (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (h33 : TranslatedRouteInD h) {a v : ℕ}
    (ha : a < (cutRoute h).length) (hc : Contact h a v) : j + 1 ≤ v := by
  obtain ⟨-, -, e⟩ := hc
  have hD := h33.vertex (List.getElem_mem ha)
  rw [← rv_eq ha, e] at hD
  by_contra hlt
  exact not_closedRight_of_strictLeft _ ((h.claim312 ⟨parent, hP⟩).2 v (by omega)) hD

/-- **Row 35, Conclusion 2, typed** (mrw. 1798–1799, 1833–1846): in the clean branch, if the
contact vertex `R_a` is `pos(P_{u₀})` with `i+1 ≤ u₀ ≤ k` and `v₀ ≥ j + 1`, then
`P_{u₀} = P_{v₀} + P_jP_i` as typed nodes. -/
theorem seam_typed (h : IsShield S P i j k) (hfull : cleanPrefix h = cutRoute h) {a u₀ v₀ : ℕ}
    (ha : a < (cutRoute h).length) (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hu1 : i + 1 ≤ u₀) (hu2 : u₀ ≤ k) (hu : rv (cutRoute h) a = pathPos P u₀) :
    pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) := by
  have hk := h.lt_len
  obtain ⟨-, hv2, e⟩ := hc
  have hmem : rv (cutRoute h) a ∈ cleanPrefix h := by
    rw [hfull, rv_eq ha]; exact List.getElem_mem ha
  obtain ⟨-, hnc⟩ := mem_cleanPrefix h hmem
  have hback : Position.translate (backShift P i j) (pathPos P v₀) = pathPos P u₀ := by
    rw [translate_back_eq_iff, ← hu]; exact e.symm
  refine Prod.ext hback.symm ?_
  by_contra hne
  exact hnc ⟨u₀, v₀, hu1, hu2, hv, hv2, hu.symm, hback.trans hu.symm, hne⟩

/-! ## Claim 3.15, first paragraph: the route passes through `pos(P_{m₀})` (mrw. 1805–1825) -/

section Crossing

theorem segPt_rev (A B : Position 2) {l : ℕ} (hl : l ≤ 4) : segPt B A l = segPt A B (4 - l) := by
  simp only [segPt, Prod.mk.injEq]
  constructor <;> (push_cast [Nat.cast_sub hl]; ring)

theorem segPt_interior_ne {A B : Position 2} (hAB : Adjacent A B) {l : ℕ} (hl1 : 1 ≤ l)
    (hl3 : l ≤ 3) (X : Position 2) : segPt A B l ≠ scale4Position X := by
  intro e
  rcases segPt_cases hAB with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ <;>
    rw [e'] at e <;> simp only [scale4Position, Prod.mk.injEq] at e <;> omega

/-- Edges of the route off `P_i` are source bonds of one of the two copies, in either
orientation. -/
theorem bond_cases (h : IsShield S P i j k) {y x : Position 2} (he : GraphEdge P i j k y x)
    (hy : y ≠ pathPos P i) (hx : x ≠ pathPos P i) :
    (∃ a, i + 1 ≤ a ∧ a < k ∧ ((y = pathPos P a ∧ x = pathPos P (a + 1)) ∨
      (y = pathPos P (a + 1) ∧ x = pathPos P a))) ∨
    ∃ a, j + 1 ≤ a ∧ a < k ∧
      ((y = Position.translate (backShift P i j) (pathPos P a) ∧
          x = Position.translate (backShift P i j) (pathPos P (a + 1))) ∨
        (y = Position.translate (backShift P i j) (pathPos P (a + 1)) ∧
          x = Position.translate (backShift P i j) (pathPos P a))) := by
  rcases he with hE | ⟨n, hn1, hn2, hE⟩ | ⟨n, hn1, hn2, hE⟩
  · rcases Sym2.eq_iff.mp hE with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl hy
    · exact absurd rfl hx
  · exact Or.inl ⟨n, hn1, hn2, Sym2.eq_iff.mp hE⟩
  · exact Or.inr ⟨n, hn1, hn2, Sym2.eq_iff.mp hE⟩

/-- A route vertex on the closed ray `L_{m₀}` is `pos(P_{m₀})` (Claim 3.6). -/
theorem onL_vertex (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {y : Position 2}
    (hv : GraphVertex P i j k y) (hy : y ≠ pathPos P i) (hL : scale4Position y ∈ domRay P m₀) :
    y = pathPos P m₀ := by
  have hk := h.lt_len
  have hij := h.lt_ij
  rcases hv with rfl | ⟨n, h1, h2, rfl⟩ | ⟨n, h1, h2, rfl⟩
  · exact absurd rfl hy
  · have := (h.claim36 hm).1 (4 * n) (by omega) (by omega)
      (by rw [embPt_tile P (by omega)]; exact hL)
    rw [embPt_tile P (by omega)] at this
    exact scale4Position_injective this
  · exfalso
    apply (h.claim36 hm).2 1 one_pos (4 * n) (by omega) (by omega)
    rw [embPt_tile P (by omega)]
    obtain ⟨hL1, hL2⟩ := hL
    simp only [scale4Position, Position.translate, backShift, Pi.add_apply, Pi.sub_apply] at hL1 hL2
    simp only [domRayShift, Set.mem_ofPred_eq, scale4Position, Nat.cast_one, one_mul]
    omega

/-- No interior micro point of a route bond is on the closed ray `L_{m₀}` (Claim 3.6). -/
theorem onL_bond (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {y x : Position 2}
    (he : GraphEdge P i j k y x) (hy : y ≠ pathPos P i) (hx : x ≠ pathPos P i) {l : ℕ}
    (hl1 : 1 ≤ l) (hl3 : l ≤ 3) : segPt y x l ∉ domRay P m₀ := by
  have hk := h.lt_len
  have hij := h.lt_ij
  intro hL
  rcases bond_cases h he hy hx with ⟨a, ha1, ha2, hyx⟩ | ⟨a, ha1, ha2, hyx⟩
  · obtain ⟨t, ht1, ht2, et⟩ : ∃ t, 4 * (i + 1) ≤ t ∧ t ≤ 4 * k ∧ segPt y x l = embPt P t := by
      rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨4 * a + l, by omega, by omega, (embPt_bond P (by omega) (by omega)).symm⟩
      · refine ⟨4 * a + (4 - l), by omega, by omega, ?_⟩
        rw [segPt_rev _ _ (by omega), embPt_bond P (by omega) (by omega)]
    have := (h.claim36 hm).1 t ht1 ht2 (by rw [← et]; exact hL)
    exact segPt_interior_ne (GraphEdge.adjacent hk he h.lt_ik) hl1 hl3 _ (et.trans this)
  · obtain ⟨t, ht1, ht2, et⟩ : ∃ t, 4 * (i + 1) ≤ t ∧ t ≤ 4 * k ∧
        (segPt y x l).1 = 4 * backShift P i j 0 + (embPt P t).1 ∧
        (segPt y x l).2 = 4 * backShift P i j 1 + (embPt P t).2 := by
      rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨4 * a + l, by omega, by omega, ?_⟩
        rw [embPt_bond P (by omega) (by omega)]
        simp only [segPt, Position.translate, Pi.add_apply]
        constructor <;> ring
      · refine ⟨4 * a + (4 - l), by omega, by omega, ?_⟩
        rw [embPt_bond P (by omega) (by omega), ← segPt_rev _ _ (by omega)]
        simp only [segPt, Position.translate, Pi.add_apply]
        constructor <;> ring
    apply (h.claim36 hm).2 1 one_pos t ht1 ht2
    obtain ⟨hL1, hL2⟩ := hL
    obtain ⟨e1, e2⟩ := et
    simp only [domRayShift, Set.mem_ofPred_eq, Nat.cast_one, one_mul]
    simp only [backShift, Pi.sub_apply] at e1 e2
    constructor <;> omega

/-- The micro walk of the route `r` (`walkPt` along `r`, point `n mod 4` of bond `n / 4`). -/
theorem walk_onL (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {t : ℕ}
    (ht : t ≤ 4 * ((route h).length - 1))
    (hL : walkPt (rv (route h)) 0 t ∈ domRay P m₀) : pathPos P m₀ ∈ route h := by
  have hqne := route_ne_nil h
  have hlen : 0 < (route h).length := List.length_pos_iff.mpr hqne
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  by_cases hl : t % 4 = 0
  · rw [walkPt_of_mod hl, zero_add] at hL
    have hc : t / 4 < (route h).length := by omega
    rw [rv_eq hc] at hL
    have hmem := List.getElem_mem hc
    have := onL_vertex h hm (hvert _ hmem).1 (hvert _ hmem).2 hL
    rw [← this]; exact hmem
  · exfalso
    have hc : t / 4 + 1 < (route h).length := by omega
    unfold walkPt at hL
    rw [zero_add, rv_eq (by omega), rv_eq hc] at hL
    have he := List.isChain_iff_getElem.mp hch (t / 4) hc
    exact onL_bond h hm he (hvert _ (List.getElem_mem _)).2 (hvert _ (List.getElem_mem _)).2
      (by omega) (by omega) hL

/-- The cut `c^{m₀}` from `pos(P_{m₀})` on is the cut `c` shifted by `4m₀ − 4i − 2`. -/
theorem dom_cutPt_shift (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {s : ℤ}
    (hs : 0 ≤ s) :
    (h.dominantCut hm).cutPt s = h.cut.cutPt (s + ((4 * m₀ - (4 * i + 2) : ℕ) : ℤ)) := by
  have hk := h.lt_len
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  have hκm : (h.dominantCut hm).m = 4 * (k - m₀) + 2 := h.domCore_len hm
  have hcm : h.cut.m = 4 * (k - i) := h.cut_m
  by_cases hsm : s ≤ (h.dominantCut hm).m
  · rw [hκm] at hsm
    rw [(h.dominantCut hm).cutPt_core hs (by rw [hκm]; exact hsm),
      h.cut.cutPt_core (by omega) (by rw [hcm]; omega)]
    show (h.domCore hm).pt _ = (glueCore (positionPath P) h.lt_ik.le h.len_pos).pt _
    rw [h.domCore_pt hm (by omega), glueCore_pt _ _ _ (by omega)]
    show embPt P _ = embPt P _
    congr 1
    omega
  · rw [hκm] at hsm
    rw [(h.dominantCut hm).cutPt_ray1 (by rw [hκm]; omega),
      h.cut.cutPt_ray1 (by rw [hcm]; omega)]
    have e1 : (h.dominantCut hm).core.pt (h.dominantCut hm).m =
        scale4Midpoint (pathPos P k) (pathPos P (k + 1)) := by
      show (h.domCore hm).pt (h.domCore hm).len = _
      rw [h.domCore_len, h.domCore_pt hm le_rfl,
        show 4 * m₀ + (4 * (k - m₀) + 2) = 4 * k + 2 by omega, embPt_bond P hk (by norm_num),
        segPt_two]
    have e2 : h.cut.core.pt h.cut.m =
        scale4Midpoint ((positionPath P).vertexAt k) ((positionPath P).vertexAt (k + 1)) :=
      glueCut_end
    rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at e2
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1, e2]
    have hc1 : (h.dominantCut hm).d1.coefficient = 1 := rfl
    have hc2 : h.cut.d1.coefficient = 1 := rfl
    rw [hc1, hc2, hκm, hcm]
    refine Prod.ext rfl ?_
    show _ + 1 * (s - ((4 * (k - m₀) + 2 : ℕ) : ℤ)) =
      _ + 1 * (s + ((4 * m₀ - (4 * i + 2) : ℕ) : ℤ) - ((4 * (k - i) : ℕ) : ℤ))
    omega

/-- **Row 35 (Claim 3.15, mrw. 1805–1825), first paragraph.**  In the prefix normal form
`|P| = k + 2`, for a producible `P` with `j < k`, the route `r` passes through `pos(P_{m₀})`.
The micro walk along `r` followed by the terminal half segment starts strictly left of
`c^{m₀}` (at `pos(P_{i+1})`, `split_minus`) and ends on its north tail; at the first contact
the walk is either on the closed ray `L_{m₀}`, where Claim 3.6 leaves only the vertex
`pos(P_{m₀})`, or on the common arc of `c` and `c^{m₀}`, where the incoming step, a
`RightEdge` of `c` (row 28), would be a cut edge of `c^{m₀}` or have right flanks for
`c^{m₀}` (G1.12), against the strict left side of its start. -/
theorem m0_mem_route (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) :
    pathPos P m₀ ∈ route h := by
  classical
  have hk := h.lt_len
  have hik := h.lt_ik
  have h35 := h.claim35 hjk hm
  have hmk := hm.eligible.hi
  have hqne := route_ne_nil h
  have hqlen : 0 < (route h).length := List.length_pos_iff.mpr hqne
  obtain ⟨-, hch, hvert, -⟩ := route_facts h
  have hadm := qStar_admissible h
  -- the last route vertex and the terminal condition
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
  -- the start is strictly left of `c^{m₀}`
  have hβ0 : β 0 = scale4Position (pathPos P (i + 1)) := by
    rw [hβw _ (Nat.zero_le _), walkPt_of_mod (by norm_num), zero_add, Nat.zero_div]
    obtain ⟨rest, hr⟩ := route_head h
    rw [hq, hr]; rfl
  have hS : (h.dominantCut hm).StrictLeft (β 0) := by
    rw [hβ0]; exact (h.split_minus hP hlen hm (i + 1) le_rfl h35.le).2 h35
  -- the end is on the north tail of `c^{m₀}`
  have e1 : (h.dominantCut hm).core.pt (h.dominantCut hm).m = glueMid P k := by
    show (h.domCore hm).pt (h.domCore hm).len = _
    rw [h.domCore_len, h.domCore_pt hm le_rfl,
      show 4 * m₀ + (4 * (k - m₀) + 2) = 4 * k + 2 by omega, embPt_bond P hk (by norm_num),
      segPt_two]
    rfl
  have hend : (h.dominantCut hm).OnCut (β (4 * N + 2)) := by
    rw [hβt _ (by omega), show 4 * N + 2 - 4 * N = 2 by omega]
    refine ⟨(h.dominantCut hm).m + ((4 * L 1 - Y).toNat : ℤ), ?_⟩
    rw [TwoEndedCut.cutPt_ray1']
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1]
    have hc1 : (h.dominantCut hm).d1.coefficient = 1 := rfl
    rw [hc1]
    refine Prod.ext ?_ ?_
    · show X = _; push_cast; omega
    · show Y + 1 * ((4 * L 1 - Y).toNat : ℤ) = 4 * L 1; omega
  -- the first contact
  have hex : ∃ t, t ≤ 4 * N + 2 ∧ (h.dominantCut hm).OnCut (β t) := ⟨_, le_rfl, hend⟩
  set ts := Nat.find hex with hts
  obtain ⟨hts1, hts2⟩ : ts ≤ 4 * N + 2 ∧ (h.dominantCut hm).OnCut (β ts) := Nat.find_spec hex
  have hmin : ∀ t, t < ts → ¬(h.dominantCut hm).OnCut (β t) := fun t ht hc =>
    Nat.find_min hex ht ⟨by omega, hc⟩
  have hts0 : 0 < ts := by
    rcases Nat.eq_zero_or_pos ts with e | e
    · exact absurd (e ▸ hts2) hS.1
    · exact e
  have hp : (h.dominantCut hm).StrictLeft (β (ts - 1)) := by
    have hw := (h.dominantCut hm).pointParity_walk β (ts - 1)
      (fun t ht => hstep t (by omega)) (fun t ht => hmin t (by omega)) (ts - 1) le_rfl
    exact ⟨hmin _ (by omega), by rw [hw]; exact hS.2⟩
  -- contact on the closed ray `L_{m₀}`
  have onL : β ts ∈ domRay P m₀ → pathPos P m₀ ∈ q := by
    intro hLz
    by_cases hw : ts ≤ 4 * N
    · rw [hβw _ hw] at hLz; exact walk_onL h hm hw hLz
    · exfalso
      rw [hβt _ (by omega)] at hLz
      obtain ⟨hL1, -⟩ := hLz
      simp only at hL1
      have : ts - 4 * N = 1 ∨ ts - 4 * N = 2 := by omega
      rcases this with e | e <;> rw [e] at hL1 <;> rcases hσX.2 with e' | e' <;> rw [e'] at hL1 <;>
        push_cast at hL1 <;> omega
  -- contact on the common arc: impossible
  have arc : ∀ s : ℤ, 1 ≤ s → (h.dominantCut hm).cutPt s = β ts → False := by
    intro s hs1 hzs
    set D : ℤ := ((4 * m₀ - (4 * i + 2) : ℕ) : ℤ) with hD
    have sh := fun (s' : ℤ) (hs' : 0 ≤ s') => dom_cutPt_shift h hm (s := s') hs'
    obtain ⟨e, he⟩ := UnitEdge.exists_traverses (hstep (ts - 1) (by omega))
    rw [show ts - 1 + 1 = ts by omega] at he
    -- the step `β (ts − 1) → β ts` is a step of the curve of `q*`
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
    -- cut steps of both cuts around the contact
    have hu : h.cut.IsCutStep ((h.dominantCut hm).cutPt (s - 1)) (β ts) :=
      ⟨s - 1 + D, (sh (s - 1) (by omega)).symm, by
        rw [show s - 1 + D + 1 = s + D by ring, ← sh s (by omega), hzs]⟩
    have hv : h.cut.IsCutStep (β ts) ((h.dominantCut hm).cutPt (s + 1)) :=
      ⟨s + D, by rw [← sh s (by omega), hzs], by rw [sh (s + 1) (by omega)]; congr 1; ring⟩
    have hu' : (h.dominantCut hm).IsCutStep ((h.dominantCut hm).cutPt (s - 1)) (β ts) :=
      ⟨s - 1, rfl, by rw [show s - 1 + 1 = s by ring, hzs]⟩
    have hv' : (h.dominantCut hm).IsCutStep (β ts) ((h.dominantCut hm).cutPt (s + 1)) :=
      ⟨s, hzs, rfl⟩
    have hinj := h.claim32.1
    -- a cut edge of `c` at the contact is a cut edge of `c^{m₀}`
    have cutEdge_c : h.cut.isCutEdge e → False := by
      rintro ⟨k', hk'⟩
      have hzc : β ts = h.cut.cutPt (s + D) := by rw [← sh s (by omega), hzs]
      rcases he with ⟨ep, ez⟩ | ⟨ep, ez⟩ <;> rcases hk' with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · have : k' + 1 = s + D := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + D by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + D := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + D by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' = s + D := hinj (by rw [a1, ← ez, hzc])
        apply hp.1; rw [ep, ← a2, show k' + 1 = s + 1 + D by omega, ← sh (s + 1) (by omega)]
        exact ⟨_, rfl⟩
      · have : k' + 1 = s + D := hinj (by rw [a2, ← ez, hzc])
        apply hp.1; rw [ep, ← a1, show k' = s - 1 + D by omega, ← sh (s - 1) (by omega)]
        exact ⟨_, rfl⟩
    rcases hRE with hc | ⟨hlo, hhi⟩
    · exact cutEdge_c hc
    · by_cases hc : h.cut.isCutEdge e
      · exact cutEdge_c hc
      by_cases hd : (h.dominantCut hm).isCutEdge e
      · exact hp.1 ((h.dominantCut hm).onCut_of_cutEdge he hd).1
      have hbt : e.base = β ts ∨ e.tip = β ts := by
        rcases he with ⟨-, ez⟩ | ⟨-, ez⟩
        · exact Or.inr ez.symm
        · exact Or.inl ez.symm
      obtain ⟨⟨-, hlo'⟩, -⟩ := (h.cut.g1_12 (h.dominantCut hm) hu hv hu' hv').2.2 e hbt hc hd
      have hR := hlo'.mp hlo
      obtain ⟨f1, -, -⟩ := (h.dominantCut hm).flank_parity_of_offcut
        ((UnitEdge.traverses_comm _ _ _).mp he) hp.1
      unfold TwoEndedCut.RightCell at hR
      rw [f1, hp.2] at hR
      have hz : ∀ a : ZMod 2, a ≠ a + 1 := by decide
      exact hz _ hR
  rcases h.dominantCut_onCut hm hts2 with ⟨s, hs, hzs⟩ | hLb | hR
  · by_cases hs0 : s = 0
    · subst hs0
      rw [add_zero, embPt_tile P (by omega)] at hzs
      exact onL (by rw [← hzs]; exact ⟨rfl, le_rfl⟩)
    · exfalso
      refine arc (s : ℤ) (by omega) ?_
      rw [TwoEndedCut.cutPt_nat (by show s ≤ (h.domCore hm).len; rw [h.domCore_len hm]; omega)]
      show (h.domCore hm).pt s = _
      rw [h.domCore_pt hm hs]; exact hzs
  · exact onL ⟨hLb.1, hLb.2.le⟩
  · exfalso
    have hR' := (onOpenRay_vert_iff _ _ .positive).mp hR
    obtain ⟨hR1, hR2⟩ := hR'
    have hc1 : AxisSign.positive.coefficient = 1 := rfl
    rw [hc1] at hR2
    have hYm : Y = (scale4Midpoint (pathPos P k) (pathPos P (k + 1))).2 := rfl
    rw [← hYm] at hR2
    refine arc ((h.dominantCut hm).m + ((β ts).2 - Y)) (by omega) ?_
    rw [(h.dominantCut hm).cutPt_ray1 (by omega)]
    unfold TwoEndedCut.X1 TwoEndedCut.y1
    rw [e1]
    have hd1 : (h.dominantCut hm).d1.coefficient = 1 := rfl
    rw [hd1]
    refine Prod.ext ?_ ?_
    · exact hR1.symm
    · show Y + 1 * ((h.dominantCut hm).m + ((β ts).2 - Y) - (h.dominantCut hm).m) = (β ts).2
      ring

/-- Under DEG the dropped final vertex is a translated vertex, never `pos(P_{m₀})`
(Claim 3.6 (2)); hence `pos(P_{m₀}) ∈ r` gives `pos(P_{m₀}) ∈ r̂`. -/
theorem m0_mem_cutRoute_of_route (h : IsShield S P i j k) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (hr : pathPos P m₀ ∈ route h) : pathPos P m₀ ∈ cutRoute h := by
  have hk := h.lt_len
  unfold cutRoute
  by_cases hd : FinalEdgeDeg P i j k (route h)
  · have hd' := hd
    obtain ⟨pre, a, b, hrt, -, n, hn1, hn2, hnab⟩ := hd'
    rw [normalize_of_deg hd, hrt, show pre ++ [a, b] = (pre ++ [a]) ++ [b] by simp,
      List.dropLast_concat]
    rw [hrt] at hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | hr | hr
    · exact List.mem_append_left _ hr
    · rw [hr]; exact List.mem_append_right _ (List.mem_singleton_self _)
    · exfalso
      have hb : ∃ c, j + 1 ≤ c ∧ c ≤ k ∧
          b = Position.translate (backShift P i j) (pathPos P c) := by
        rcases Sym2.eq_iff.mp hnab with ⟨-, hb⟩ | ⟨-, hb⟩
        · exact ⟨n + 1, by omega, by omega, hb⟩
        · exact ⟨n, hn1, by omega, hb⟩
      obtain ⟨c, hc1, hc2, hbc⟩ := hb
      have e : Position.translate (fwdShift P i j) (pathPos P m₀) = pathPos P c := by
        rw [hr, hbc]; exact fwd_back _
      exact no_contact_m0 h hm c (by have := h.lt_ij; omega) hc2 e
  · rw [normalize_of_not hd]; exact hr

/-- **Row 35a, unconditional form** (prefix normal form `|P| = k + 2`, `P` producible,
`j < k`): the initial contact of `initial_contact` exists. -/
theorem initial_contact_of_shield (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ} (hm : IsDominant P i j k m₀) :
    ∃ b a v₀, b < (cutRoute h).length ∧ a < b ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v :=
  initial_contact_upto_b h hjk hm
    (m0_mem_cutRoute_of_route h hm (m0_mem_route h hP hlen hjk hm))

end Crossing

/-! ## Claim 3.15: the contact run `R_{a..b}` is a run of `P` (mrw. 1839–1846) -/

section Run

/-- Between the last contact `a` and `b`, every route edge is an original source bond
(`R_{a+1..b}` has no translated vertex, so no translated edge enters it). -/
theorem contact_step (h : IsShield S P i j k) {a b : ℕ} (hb : b < (cutRoute h).length)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) {s : ℕ} (has : a ≤ s) (hsb : s < b) :
    ∃ n, i + 1 ≤ n ∧ n < k ∧
      ((rv (cutRoute h) s = pathPos P n ∧ rv (cutRoute h) (s + 1) = pathPos P (n + 1)) ∨
        (rv (cutRoute h) s = pathPos P (n + 1) ∧ rv (cutRoute h) (s + 1) = pathPos P n)) := by
  have hij := h.lt_ij
  obtain ⟨-, hch, hvert, -⟩ := cutRoute_facts h
  have he := List.isChain_iff_getElem.mp hch s (by omega)
  rw [← rv_eq (by omega), ← rv_eq (by omega)] at he
  have hm1 : rv (cutRoute h) s ∈ cutRoute h := by rw [rv_eq (by omega)]; exact List.getElem_mem _
  have hm2 : rv (cutRoute h) (s + 1) ∈ cutRoute h := by
    rw [rv_eq (by omega)]; exact List.getElem_mem _
  rcases bond_cases h he (hvert _ hm1).2 (hvert _ hm2).2 with ⟨n, h1, h2, hyx⟩ | ⟨n, h1, h2, hyx⟩
  · exact ⟨n, h1, h2, hyx⟩
  · exfalso
    obtain ⟨n', hn1, hn2, hx⟩ : ∃ n', j + 1 ≤ n' ∧ n' ≤ k ∧
        rv (cutRoute h) (s + 1) = Position.translate (backShift P i j) (pathPos P n') := by
      rcases hyx with ⟨-, hx⟩ | ⟨-, hx⟩
      · exact ⟨n + 1, by omega, by omega, hx⟩
      · exact ⟨n, h1, by omega, hx⟩
    exact hnc (s + 1) (by omega) (by omega) n' ⟨by omega, hn2, by rw [hx]; exact fwd_back _⟩

/-- **Claim 3.15 (mrw. 1839–1846): `R_{a..b}` is a run of `P` ending at `P_{m₀}`.**  Reading back
from `R_b = P_{m₀}`, the route vertices `R_{b−d}`, `d ≤ b − a`, are `P_{m₀−d}` for all `d`, or
`P_{m₀+d}` for all `d` (simplicity of `r̂` forbids turning back).  The paper's `u₀ < m₀` (first
alternative) is Claim 3.10 (row 29). -/
theorem contact_run (h : IsShield S P i j k) {a b m₀ : ℕ} (hb : b < (cutRoute h).length)
    (hab : a < b) (hrb : rv (cutRoute h) b = pathPos P m₀) (hm0 : m₀ ≤ k)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    (∀ d, d ≤ b - a → i + 1 ≤ m₀ - d ∧ d ≤ m₀ ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ - d)) ∨
      ∀ d, d ≤ b - a → m₀ + d ≤ k ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ + d) := by
  have hk := h.lt_len
  have hnd := (cutRoute_facts h).1
  have rvinj : ∀ s s', s < (cutRoute h).length → s' < (cutRoute h).length →
      rv (cutRoute h) s = rv (cutRoute h) s' → s = s' := fun s s' hs hs' e => by
    rw [rv_eq hs, rv_eq hs'] at e; exact hnd.getElem_inj_iff.mp e
  -- the predecessor of `P_c` on the run is `P_{c−1}` or `P_{c+1}`
  have pred : ∀ s, a ≤ s → s < b → ∀ c, c ≤ k → rv (cutRoute h) (s + 1) = pathPos P c →
      (i + 1 ≤ c - 1 ∧ 1 ≤ c ∧ rv (cutRoute h) s = pathPos P (c - 1)) ∨
        (c + 1 ≤ k ∧ rv (cutRoute h) s = pathPos P (c + 1)) := by
    intro s has hsb c hc e
    obtain ⟨n, h1, h2, hyx⟩ := contact_step h hb hnc has hsb
    rcases hyx with ⟨hy, hx⟩ | ⟨hy, hx⟩
    · have : c = n + 1 := pathPos_inj P (by omega) (by omega) (e.symm.trans hx)
      left; subst this; exact ⟨by omega, by omega, by rw [hy]; rfl⟩
    · have : c = n := pathPos_inj P (by omega) (by omega) (e.symm.trans hx)
      right; subst this; exact ⟨by omega, hy⟩
  have hb1 : rv (cutRoute h) (b - 1 + 1) = pathPos P m₀ := by
    rw [show b - 1 + 1 = b by omega]; exact hrb
  rcases pred (b - 1) (by omega) (by omega) m₀ hm0 hb1 with ⟨hc1, hc2, hdec⟩ | ⟨hc1, hinc⟩
  · left
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · refine ⟨?_, by omega, by simpa using hrb⟩
          omega
        · exact ⟨hc1, hc2, hdec⟩
      · obtain ⟨-, i1, e1⟩ := ih (d - 1) (by omega) (by omega)
        obtain ⟨-, -, e2⟩ := ih (d - 2) (by omega) (by omega)
        rcases pred (b - d) (by omega) (by omega) (m₀ - (d - 1)) (by omega)
          (by rw [show b - d + 1 = b - (d - 1) by omega]; exact e1) with ⟨h1, h2, h3⟩ | ⟨-, h3⟩
        · exact ⟨by omega, by omega, by rw [h3]; congr 1; omega⟩
        · exfalso
          have := rvinj (b - d) (b - (d - 2)) (by omega) (by omega)
            (by rw [h3, e2]; congr 1; omega)
          omega
  · right
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · exact ⟨by omega, by simpa using hrb⟩
        · exact ⟨hc1, hinc⟩
      · obtain ⟨i1, e1⟩ := ih (d - 1) (by omega) (by omega)
        obtain ⟨-, e2⟩ := ih (d - 2) (by omega) (by omega)
        rcases pred (b - d) (by omega) (by omega) (m₀ + (d - 1)) i1
          (by rw [show b - d + 1 = b - (d - 1) by omega]; exact e1) with ⟨-, -, h3⟩ | ⟨h1, h3⟩
        · exfalso
          have := rvinj (b - d) (b - (d - 2)) (by omega) (by omega)
            (by rw [h3, e2]; congr 1; omega)
          omega
        · exact ⟨by omega, by rw [h3]; congr 1; omega⟩

/-- **Claim 3.15 (mrw. 1839–1846), the run is forward.**  With Claim 3.10 (row 29,
`claim_3_10_cutRoute`), the run `R_{a..b}` of `contact_run` reads `P_{m₀−(b−a)..m₀}` forward:
`R_{b−d} = P_{m₀−d}` for `d ≤ b − a`.  The backward alternative would put `P_{m₀+1}` before
`P_{m₀}` on `r̂`, an inversion. -/
theorem contact_run_forward (h : IsShield S P i j k) {a b m₀ : ℕ} (hb : b < (cutRoute h).length)
    (hab : a < b) (hrb : rv (cutRoute h) b = pathPos P m₀) (hm0 : m₀ ≤ k) (hlo : i + 1 ≤ m₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    ∀ d, d ≤ b - a → i + 1 ≤ m₀ - d ∧ d ≤ m₀ ∧ rv (cutRoute h) (b - d) = pathPos P (m₀ - d) := by
  rcases contact_run h hb hab hrb hm0 hnc with hrun | hrun
  · exact hrun
  · exfalso
    obtain ⟨h1, e1⟩ := hrun 1 (by omega)
    have := claim_3_10_cutRoute h (a := b - 1) (b := b) (d := m₀ + 1) (e := m₀) (by omega) hb
      ⟨by omega, h1⟩ ⟨hlo, hm0⟩ (by rw [← rv_eq (by omega)]; exact e1)
      (by rw [← rv_eq hb]; exact hrb)
    omega

/-- **Row 35 — Claim 3.15, the proved part** (mrw. 1795–1902).  In the prefix normal form, for a
seed-anchored `P` with `j < k`, given row 33 and the clean branch of row 34 (`pos(R) = r̂`):
there are `u₀, v₀` with `i+1 ≤ u₀ ≤ k`, `j+1 ≤ v₀ ≤ k`, the typed seam
`P_{u₀} = P_{v₀} + P_jP_i` (Conclusion 2), the run `R_{a..b} = P_{u₀..m₀}` read in one direction
forward, `u₀ + (b − a) = m₀` (so `u₀ < m₀`; Claim 3.10 via `contact_run_forward`), and the
tile-level Conclusion 4: along the run only `R_a + P_iP_j` is a tile of `P_{i+1..k}`, namely
`P_{v₀}`.  Open: `m₀ ≤ v₀`, Conclusion 3 (`⊆ C⁺`), and the micro-curve form of Conclusion 4. -/
theorem claim315_partial (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h)
    (hfull : cleanPrefix h = cutRoute h) :
    ∃ b a u₀ v₀, a < b ∧ b < (cutRoute h).length ∧ i + 1 ≤ u₀ ∧ u₀ ≤ k ∧ j + 1 ≤ v₀ ∧
      v₀ ≤ k ∧ rv (cutRoute h) a = pathPos P u₀ ∧ rv (cutRoute h) b = pathPos P m₀ ∧
      pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) ∧
      (∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u₀ + d)) ∧ u₀ + (b - a) = m₀ ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v := by
  have hk := h.lt_len
  obtain ⟨b, a, v₀, hb, hab, hrb, hc, huniq, hnc⟩ :=
    initial_contact_of_shield h ⟨parent, hP⟩ hlen hjk hm
  have hv := contact_ge_succ_j h hP h33 (by omega) hc
  have hmk := hm.eligible.hi
  have hlo := hm.eligible.lo
  have hrun := contact_run_forward h hb hab hrb hmk hlo hnc
  obtain ⟨h1, h2, e⟩ := hrun (b - a) le_rfl
  rw [show b - (b - a) = a by omega] at e
  refine ⟨b, a, m₀ - (b - a), v₀, hab, hb, h1, by omega, hv, hc.2.1, e, hrb,
    seam_typed h hfull (by omega) hc hv h1 (by omega) e, fun d hd => ?_, by omega, hc, huniq, hnc⟩
  obtain ⟨-, -, e'⟩ := hrun (b - a - d) (by omega)
  rw [show b - (b - a - d) = a + d by omega, show m₀ - (b - a - d) = m₀ - (b - a) + d by omega]
    at e'
  exact e'

end Run

/-! ## Claim 3.15, Conclusion 4 at micro level (mrw. 1880–1902)

The translated run `E[P_{u..m}] + P_iP_j` (micro points `embPt P t + 4·P_iP_j`, `t ∈ [4u, 4m]`)
against the cut `c`.  Two unit bonds of the grid with a common micro point share that point as
a tile point, or are the same bond; so every micro contact with `E[P]` reduces to tile contacts,
which the route data exclude after `u` (`hnc`). -/

section Micro

/-- `segPt` commutes with translation. -/
theorem segPt_translate (w A B : Position 2) (l : ℕ) :
    segPt (Position.translate w A) (Position.translate w B) l = segPt A B l + scale4Position w := by
  simp only [segPt, Position.translate, scale4Position, Pi.add_apply, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

theorem adjacent_translate (w : Position 2) {A B : Position 2} (h : Adjacent A B) :
    Adjacent (Position.translate w A) (Position.translate w B) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by simp only [Position.translate]; exact add_left_comm _ _ _⟩

/-- Two unit bonds with a common interior micro point are the same bond. -/
theorem segPt_same_bond {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D)
    {l l' : ℕ} (hl1 : 1 ≤ l) (hl : l < 4) (hl1' : 1 ≤ l') (hl' : l' < 4)
    (e : segPt A B l = segPt C D l') : (A = C ∧ B = D ∧ l = l') ∨ (A = D ∧ B = C) := by
  have h1 := segPt_meet hAB hCD hl hl' e
  have e' : segPt B A (4 - l) = segPt D C (4 - l') := by
    rw [segPt_rev A B (by omega), segPt_rev C D (by omega),
      show 4 - (4 - l) = l by omega, show 4 - (4 - l') = l' by omega]
    exact e
  have h2 := segPt_meet hAB.symm hCD.symm (by omega) (by omega) e'
  have hne : A ≠ B := by
    rintro rfl
    rcases adjacent_coords hAB with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h0⟩ | ⟨-, h0⟩ <;> omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl ⟨rfl, rfl, segPt_index_inj hCD e⟩
  · exact absurd rfl hne
  · exact absurd rfl hne
  · exact Or.inr ⟨rfl, rfl⟩

/-- The micro point `t` of `E[P]` as a point of bond `⌊t/4⌋`. -/
theorem embPt_div (P : TypedPath 2 S.glue.interactionLaw) {t : ℕ}
    (ht : t / 4 + 1 < P.nodes.length) :
    embPt P t = segPt (pathPos P (t / 4)) (pathPos P (t / 4 + 1)) (t % 4) := by
  have := embPt_bond P ht (l := t % 4) (by omega)
  rwa [Nat.div_add_mod] at this

/-- **Micro contacts of the translated run with `E[P]` between the glues `i` and `k`.**
Let `i+1 ≤ u ≤ m ≤ k`, and suppose no tile `P_n`, `u < n ≤ m`, is translated onto a tile of
`P_{i+1..k}` (`hnc`) and `P_u + P_iP_j ≠ P_{i+1}` (`hnot`).  If the micro point `t ∈ [4u, 4m]`
of `E[P] + P_iP_j` equals the micro point `s ∈ [4i+2, 4k+2]` of `E[P]`, then either it is the
tile `P_u + P_iP_j = P_{s/4}` (`t = 4u`), or (exit) `P_u + P_iP_j = P_k`,
`P_{u+1} + P_iP_j = P_{k+1}` and the point is on the exit half bond `(4k, 4k+2]`. -/
theorem trans_core_contact (hk : k + 1 < P.nodes.length) {u m : ℕ} (hu : i + 1 ≤ u)
    (hum : u ≤ m) (hmk : m ≤ k)
    (hnc : ∀ n v, u < n → n ≤ m → i + 1 ≤ v → v ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P v)
    (hnot : Position.translate (fwdShift P i j) (pathPos P u) ≠ pathPos P (i + 1))
    {t s : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) (hs1 : 4 * i + 2 ≤ s) (hs2 : s ≤ 4 * k + 2)
    (e : embPt P t + scale4Position (fwdShift P i j) = embPt P s) :
    (t = 4 * u ∧ s % 4 = 0 ∧ i + 1 ≤ s / 4 ∧ s / 4 ≤ k ∧
      Position.translate (fwdShift P i j) (pathPos P u) = pathPos P (s / 4)) ∨
    (u < m ∧ Position.translate (fwdShift P i j) (pathPos P u) = pathPos P k ∧
      Position.translate (fwdShift P i j) (pathPos P (u + 1)) = pathPos P (k + 1) ∧
      4 * k < s ∧ t = 4 * u + (s - 4 * k)) := by
  set w := fwdShift P i j with hw
  have hs := embPt_div P (t := s) (by omega)
  have hCD := pathPos_adjacent P (a := s / 4) (by omega)
  rcases eq_or_lt_of_le ht2 with htm | htm
  · -- the last tile `P_m + w`
    subst htm
    have e2 : segPt (pathPos P (s / 4)) (pathPos P (s / 4 + 1)) (s % 4) =
        scale4Position (Position.translate w (pathPos P m)) := by
      rw [← hs, ← e, embPt_tile P (by omega)]
      simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring
    obtain ⟨hl0, hx0, hx1⟩ := segPt_tile hCD (by omega) e2
    have hP' : pathPos P (s / 4) = Position.translate w (pathPos P m) := position2_ext hx0 hx1
    rcases eq_or_lt_of_le hum with rfl | hlt
    · exact Or.inl ⟨rfl, hl0, by omega, by omega, hP'.symm⟩
    · exact absurd hP'.symm (hnc m (s / 4) hlt le_rfl (by omega) (by omega))
  · have hc : t / 4 + 1 < P.nodes.length := by omega
    have ht := embPt_div P hc
    have hAB := adjacent_translate w (pathPos_adjacent P hc)
    have e1 : segPt (Position.translate w (pathPos P (t / 4)))
        (Position.translate w (pathPos P (t / 4 + 1))) (t % 4) =
        segPt (pathPos P (s / 4)) (pathPos P (s / 4 + 1)) (s % 4) := by
      rw [segPt_translate, ← ht, e, hs]
    rcases Nat.eq_zero_or_pos (t % 4) with hl0 | hl0
    · rw [hl0, segPt_zero] at e1
      obtain ⟨hl0', hx0, hx1⟩ := segPt_tile hCD (by omega) e1.symm
      have hP' : pathPos P (s / 4) = Position.translate w (pathPos P (t / 4)) :=
        position2_ext hx0 hx1
      rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
      · left
        refine ⟨by omega, hl0', by omega, by omega, ?_⟩
        rw [hu', hP']
      · exact absurd hP'.symm (hnc (t / 4) (s / 4) hlt (by omega) (by omega) (by omega))
    · rcases Nat.eq_zero_or_pos (s % 4) with hs0 | hs0
      · rw [hs0, segPt_zero] at e1
        exact absurd e1 (segPt_interior_ne hAB hl0 (by omega) _)
      rcases segPt_same_bond hAB hCD hl0 (by omega) hs0 (by omega) e1 with
        ⟨hA, hB, hll⟩ | ⟨hA, hB⟩
      · -- same orientation: `P_{c+1} + w = P_{c'+1}` forces `c' = k`
        by_cases hck : s / 4 + 1 ≤ k
        · exact absurd hB (hnc (t / 4 + 1) (s / 4 + 1) (by omega) (by omega) (by omega) hck)
        have hsk : s / 4 = k := by omega
        rw [hsk] at hA hB
        rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
        · right
          rw [← hu'] at hA hB
          exact ⟨by omega, hA, hB, by omega, by omega⟩
        · exact absurd hA (hnc (t / 4) k hlt (by omega) (by omega) le_rfl)
      · -- opposite orientation: `P_{c+1} + w = P_{c'}` forces `c' = i`
        by_cases hci : i + 1 ≤ s / 4
        · exact absurd hB (hnc (t / 4 + 1) (s / 4) (by omega) (by omega) hci (by omega))
        have hsi : s / 4 = i := by omega
        rw [hsi] at hA
        rcases eq_or_lt_of_le (show u ≤ t / 4 by omega) with hu' | hlt
        · rw [← hu'] at hA; exact absurd hA hnot
        · exact absurd hA (hnc (t / 4) (i + 1) hlt (by omega) le_rfl (by omega))

/-- **The translated run misses the open north ray `l^k`** (mrw. 1890–1895): this is the shield
condition `clear` (Definition 7(3)) translated by `P_iP_j`. -/
theorem trans_misses_north (h : IsShield S P i j k) {u m t : ℕ} (hu : i + 1 ≤ u) (hmk : m ≤ k)
    (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    ¬OnOpenRay (glueMid P k) north (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  have hik := h.lt_ik
  intro hray
  set a := (t - 1) / 4
  have ha : a + 1 < P.nodes.length := by omega
  have e := embPt_bond P ha (l := t - 4 * a) (by omega)
  rw [show 4 * a + (t - 4 * a) = t by omega] at e
  have hhit : SegmentHits (pathPos P a, pathPos P (a + 1)) (embPt P t) :=
    (segmentHits_iff (pathPos_adjacent P ha) _).mpr ⟨t - 4 * a, by omega, e⟩
  refine h.clear a (by omega) (by omega) (embPt P t) ?_ hhit
  rw [onOpenRay_north_iff] at hray ⊢
  obtain ⟨h1, h2⟩ := hray
  simp only [shieldBase, fwdShift, scale4Position, Prod.fst_add, Prod.snd_add, Pi.sub_apply]
    at h1 h2 ⊢
  constructor <;> linarith

/-- **Claim 3.15, Conclusion 4 against the cut `c`** (mrw. 1880–1902), for the run data of
`claim315_partial`: a micro point `x` of `E[P_{u..m}] + P_iP_j` on `c` is on the open south
ray `l^i`, or it is `pos(P_{v₀})` (at `t = 4u`), or (exit, the special case of mrw. 1942–1946)
`v₀ = k`, `P_{u+1} + P_iP_j = P_{k+1}` and `x` is on the exit half bond `(P_k, l^k(0)]`.
The north ray `l^k` is excluded (`trans_misses_north`); the `l^i` alternative is open. -/
theorem run_cut_contact (h : IsShield S P i j k) {a b u m v₀ : ℕ}
    (hu : i + 1 ≤ u) (hmk : m ≤ k) (hbam : u + (b - a) = m) (hab : a ≤ b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v)
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m)
    (hon : h.cut.OnCut (embPt P t + scale4Position (fwdShift P i j))) :
    OnOpenRay (glueMid P i) south (embPt P t + scale4Position (fwdShift P i j)) ∨
      (t = 4 * u ∧
        embPt P t + scale4Position (fwdShift P i j) = scale4Position (pathPos P v₀)) ∨
      (v₀ = k ∧ u < m ∧
        Position.translate (fwdShift P i j) (pathPos P (u + 1)) = pathPos P (k + 1) ∧
        ∃ s, 4 * k < s ∧ s ≤ 4 * k + 2 ∧
          embPt P s = embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hcu : Position.translate (fwdShift P i j) (pathPos P u) = pathPos P v₀ := by
    have e0 := hrun 0 (Nat.zero_le _)
    simp only [add_zero] at e0
    have := hc.2.2
    rwa [e0] at this
  have hnc' : ∀ n v, u < n → n ≤ m → i + 1 ≤ v → v ≤ k →
      Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P v := by
    intro n v h1 h2 h3 h4 e
    apply hnc (a + (n - u)) (by omega) (by omega) v
    refine ⟨h3, h4, ?_⟩
    rw [hrun (n - u) (by omega), show u + (n - u) = n by omega]
    exact e
  have hnot : Position.translate (fwdShift P i j) (pathPos P u) ≠ pathPos P (i + 1) := by
    rw [hcu]
    intro e
    have := pathPos_inj P (by have := hc.2.1; omega) (by omega) e
    omega
  rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
  · change embPt P s = _ at he
    rcases trans_core_contact hk hu (by omega) hmk hnc' hnot ht1 ht2 h1 h2 he.symm with
      ⟨rfl, -, -, -, -⟩ | ⟨hum, hA, hB, hsk, -⟩
    · right; left
      refine ⟨rfl, ?_⟩
      rw [embPt_tile P (by omega), ← hcu]
      simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk,
        Prod.mk.injEq]
      constructor <;> ring
    · right; right
      have hvk : v₀ = k := pathPos_inj P (by have := hc.2.1; omega) (by omega) (hcu.symm.trans hA)
      exact ⟨hvk, hum, hB, s, hsk, h2, he⟩
  · left
    rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
    exact hr
  · exfalso
    rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
    exact trans_misses_north h hu hmk ht1 ht2 hr

/-- **The open south ray `l^i` is strictly left of `d`** (used for Claim 3.15, Conclusion 4).
Walk from `pos(P_i)` (strictly left of `d`, Claim 3.12) along bond `i` to `l^i(0)` and down
`l^i`: no point is on `d` (bond `i` is before glue `j` on `P`; `l^i` meets no bond of `P`
(visibility of glue `i`), is off the column of `l^j` (`x_i < x_j`), and does not meet `l^k`
(else `l^k` would pass through `l^i(0)`, a point of bond `i`)), so the side parity is constant. -/
theorem ray_i_strictLeft_cutD (h : IsShield S P i j k) (hP : ProduciblePath S P) {x : Point}
    (hx : OnOpenRay (glueMid P i) south x) : h.cutD.StrictLeft x := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hv := h.vector_east
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  obtain ⟨-, hxj1, hyj1⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hgm : glueMid P i = (4 * pathPos P i 0 + 2, 4 * pathPos P i 1) := by
    simp only [glueMid, scale4Midpoint, hx1, hy1, Prod.mk.injEq]; constructor <;> ring
  have hgj : (glueMid P j).1 = 4 * pathPos P j 0 + 2 := by
    simp only [glueMid, scale4Midpoint, hxj1]; ring
  rw [onOpenRay_south_iff, hgm] at hx
  obtain ⟨hxa, hxb⟩ := hx
  have hbi : ∀ n, n ≤ 4 → embPt P (4 * i + n) = (4 * pathPos P i 0 + n, 4 * pathPos P i 1) := by
    intro n hn
    rw [embPt_bond P (by omega) hn]
    simp only [segPt, hx1, hy1, Prod.mk.injEq]; constructor <;> ring
  have hadj := pathPos_adjacent P (a := i) (by omega)
  have hobs : ∀ a, a + 1 < P.nodes.length → (pathPos P a, pathPos P (a + 1)) ∈ obstacles S P :=
    fun a ha => pathObstacles_subset S P (bond_mem P ha)
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) → embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega) e
  -- a core point of `d` is a point of a bond of `P` (index `≥ j`)
  have core_hits : ∀ s, 4 * j + 2 ≤ s → s ≤ 4 * k + 2 →
      SegmentHits (pathPos P ((s - 1) / 4), pathPos P ((s - 1) / 4 + 1)) (embPt P s) := by
    intro s h1 h2
    have e := embPt_bond P (c := (s - 1) / 4) (by omega) (l := s - 4 * ((s - 1) / 4)) (by omega)
    rw [show 4 * ((s - 1) / 4) + (s - 4 * ((s - 1) / 4)) = s by omega] at e
    exact (segmentHits_iff (pathPos_adjacent P (by omega)) _).mpr ⟨_, by omega, e⟩
  set N := (4 * pathPos P i 1 - x.2).toNat with hN
  let β : ℕ → Point := fun n =>
    if n ≤ 2 then embPt P (4 * i + n) else (4 * pathPos P i 0 + 2, 4 * pathPos P i 1 + 2 - n)
  have hβlo : ∀ n, n ≤ 2 → β n = (4 * pathPos P i 0 + n, 4 * pathPos P i 1) := by
    intro n hn; simp only [β, if_pos hn]; exact hbi n (by omega)
  have hβhi : ∀ n, 3 ≤ n → β n = (4 * pathPos P i 0 + 2, 4 * pathPos P i 1 + 2 - n) := by
    intro n hn; simp only [β, if_neg (show ¬n ≤ 2 by omega)]
  have hβx : β (N + 2) = x := by
    rw [hβhi _ (by omega)]
    ext
    · simp only; omega
    · simp only; push_cast; omega
  have hstep : ∀ n < N + 2, UnitStep (β n) (β (n + 1)) := by
    intro n hn
    rcases (by omega : n + 1 ≤ 2 ∨ n = 2 ∨ 3 ≤ n) with h1 | rfl | h1
    · rw [hβlo n (by omega), hβlo (n + 1) h1]
      dsimp only [UnitStep]; push_cast; omega
    · rw [hβlo 2 le_rfl, hβhi 3 le_rfl]
      dsimp only [UnitStep]; push_cast; omega
    · rw [hβhi n h1, hβhi (n + 1) (by omega)]
      dsimp only [UnitStep]; push_cast; omega
  have hoff : ∀ n ≤ N + 2, ¬h.cutD.OnCut (β n) := by
    intro n hn hon
    rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
    · change embPt P s = β n at he
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · have e' : embPt P s = embPt P (4 * i + n) := by
          rw [he]; simp only [β, if_pos (show n ≤ 2 by omega)]
        have := Winj s (4 * i + n) (by omega) (by omega) e'
        omega
      · refine h.vis_i.2 _ (hobs _ (by omega)) (embPt P s) ?_ (core_hits s h1 h2)
        have hgm' : scale4Midpoint (pathPos P i) (pathPos P (i + 1)) =
            (4 * pathPos P i 0 + 2, 4 * pathPos P i 1) := hgm
        rw [onOpenRay_south_iff, hgm', he, hβhi n h3]
        constructor
        · rfl
        · simp only; push_cast; omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      have hr' := ((onOpenRay_south_iff _ _).mp hr).1
      change (β n).1 = (glueMid P j).1 at hr'
      rw [hgj] at hr'
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · rw [hβlo n (by omega)] at hr'; simp only at hr'; omega
      · rw [hβhi n h3] at hr'; simp only at hr'; omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · refine h.vis_k.2 _ (hobs i (by omega)) (β n) hr ?_
        rw [hβlo n (by omega), ← hbi n (by omega)]
        have e := embPt_bond P (c := i) (by omega) (l := n) (by omega)
        exact (segmentHits_iff hadj _).mpr ⟨n, by omega, e⟩
      · have hr2 := (onOpenRay_north_iff _ _).mp hr
        rw [hβhi n h3] at hr2
        obtain ⟨r1, r2⟩ := hr2
        simp only at r1 r2
        refine h.vis_k.2 _ (hobs i (by omega)) (glueMid P i) ?_ (hits_mid hadj)
        rw [onOpenRay_north_iff, hgm]
        constructor
        · simp only; omega
        · simp only; push_cast at r2; omega
  have hw := h.cutD.pointParity_walk β (N + 2) hstep hoff
  have h0 : β 0 = scale4Position (pathPos P i) := by
    simp only [β, if_pos (show (0 : ℕ) ≤ 2 by omega), add_zero]
    exact embPt_tile P (by omega)
  have hl := ((h.claim312 hP).2 i hij.le).2
  refine ⟨?_, ?_⟩
  · rw [← hβx]; exact hoff _ le_rfl
  · rw [← hβx, hw (N + 2) le_rfl, h0]; exact hl

/-- **The translated run misses the open south ray `l^i`**, given row 33: its micro points are
micro points of `E[r̂] + P_iP_j ⊆ D`, and `l^i` is strictly left of `d`. -/
theorem run_misses_south (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (h33 : TranslatedRouteInD h) {a b u m : ℕ} (hb : b < (cutRoute h).length)
    (hbam : u + (b - a) = m) (hab : a ≤ b) (hmk : m ≤ k)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    ¬OnOpenRay (glueMid P i) south (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  intro hray
  obtain ⟨-, hx1, hy1⟩ := (gluePoints_east_iff P i).mp h.east_i
  have hcol := ((onOpenRay_south_iff _ _).mp hray).1
  simp only [glueMid, scale4Midpoint, hx1, Prod.fst_add, scale4Position] at hcol
  -- the point is interior to a bond: `t mod 4 ≠ 0`, so `t < 4m`
  have hc : t / 4 + 1 < P.nodes.length := by omega
  have ht := embPt_div P hc
  have hcol' := hcol
  rw [ht] at hcol'
  have hl : t % 4 ≠ 0 := by
    intro h0
    rw [h0, segPt_zero] at hcol'
    simp only [scale4Position] at hcol'
    omega
  have htm : t / 4 < m := by omega
  set c := t / 4 - u
  have hd1 := hrun c (by omega)
  have hd2 := hrun (c + 1) (by omega)
  rw [show u + c = t / 4 by omega] at hd1
  rw [show u + (c + 1) = t / 4 + 1 by omega, ← add_assoc] at hd2
  have hlen : a + c + 1 < (cutRoute h).length := by omega
  have hemb : EmbPt (translatedRoute P i j (cutRoute h))
      (embPt P t + scale4Position (fwdShift P i j)) := by
    right
    refine ⟨(Position.translate (fwdShift P i j) (pathPos P (t / 4)),
      Position.translate (fwdShift P i j) (pathPos P (t / 4 + 1))), ?_, t % 4, by omega, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨a + c, by simp [translatedRoute]; omega, ?_⟩
      simp only [translatedRoute, List.getElem_zip, List.getElem_tail, List.getElem_map]
      rw [← rv_eq (by omega), ← rv_eq hlen, hd1, hd2]
    · rw [segPt_translate, ← ht]
  have hD := h33.pts _ hemb
  exact not_closedRight_of_strictLeft h.cutD (ray_i_strictLeft_cutD h hP hray) hD

/-- The tile facts of the run data (`claim315_partial`): `P_u + P_iP_j = P_{v₀}`, no later tile
of the run is translated onto `P_{i+1..k}`, and `P_u + P_iP_j ≠ P_{i+1}`. -/
theorem run_facts (h : IsShield S P i j k) {a b u m v₀ : ℕ}
    (hbam : u + (b - a) = m) (hab : a ≤ b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) :
    Position.translate (fwdShift P i j) (pathPos P u) = pathPos P v₀ ∧
      (∀ n v, u < n → n ≤ m → i + 1 ≤ v → v ≤ k →
        Position.translate (fwdShift P i j) (pathPos P n) ≠ pathPos P v) ∧
      Position.translate (fwdShift P i j) (pathPos P u) ≠ pathPos P (i + 1) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hcu : Position.translate (fwdShift P i j) (pathPos P u) = pathPos P v₀ := by
    have e0 := hrun 0 (Nat.zero_le _)
    simp only [add_zero] at e0
    have := hc.2.2
    rwa [e0] at this
  refine ⟨hcu, ?_, ?_⟩
  · intro n v h1 h2 h3 h4 e
    apply hnc (a + (n - u)) (by omega) (by omega) v
    refine ⟨h3, h4, ?_⟩
    rw [hrun (n - u) (by omega), show u + (n - u) = n by omega]
    exact e
  · rw [hcu]
    intro e
    have := pathPos_inj P (by have := hc.2.1; omega) (by omega) e
    omega

/-- **Claim 3.15, Conclusion 1: `m₀ ≤ v₀`** (mrw. 1875–1902).  If `m₀ ≤ j`, then
`v₀ ≥ j + 1 > m₀`.  If `m₀ > j` and `v₀ < m₀`, then `P_{v₀}` is strictly left of `c^{m₀}`
(Claim 3.11 split, `split_minus`) and `P_{m₀} + P_iP_j` is strictly right (Claim 3.9), while the
translated run `E[P_{u..m₀}] + P_iP_j` joining them never meets `c^{m₀}`: not `L_{m₀}` (Claim 3.8),
not `E[P_{m₀..k}]` and the exit half bond (`trans_core_contact`: a contact would be `P_{v₀}` with
`v₀ ≥ m₀`), not `l^k` (`trans_misses_north`). -/
theorem m0_le_v0 (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) {m₀ : ℕ} (hm : IsDominant P i j k m₀) {a b u v₀ : ℕ}
    (hu : i + 1 ≤ u) (hbam : u + (b - a) = m₀) (hab : a < b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    (hc : Contact h a v₀) (hv : j + 1 ≤ v₀)
    (hnc : ∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) : m₀ ≤ v₀ := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hmk := hm.eligible.hi
  by_cases hmj : m₀ ≤ j
  · omega
  push_neg at hmj
  by_contra hlt
  push_neg at hlt
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  set κ := h.dominantCut hm with hκ
  have hL : κ.StrictLeft (scale4Position (pathPos P v₀)) :=
    ((h.split_minus hP hlen hm) v₀ (by omega) hlt.le).2 hlt
  have h38 := (h.claim38 hP hlen hm hmj).2
  have hWlen : MicroPath.len (microWalk (positionPath P)) = 4 * (k + 1) := by
    unfold MicroPath.len; rw [microWalk_length, positionPath_length]; omega
  set N := 4 * (m₀ - u) with hN
  let β : ℕ → Point := fun n => embPt P (4 * u + n) + scale4Position (fwdShift P i j)
  have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
    intro n hn
    have := (microWalk (positionPath P)).pt_unitStep (n := 4 * u + n) (by rw [hWlen]; omega)
    simp only [β, embPt]
    rw [show 4 * u + (n + 1) = 4 * u + n + 1 by omega]
    revert this
    generalize MicroPath.pt (microWalk (positionPath P)) (4 * u + n) = p
    generalize MicroPath.pt (microWalk (positionPath P)) (4 * u + n + 1) = q
    intro hpq
    unfold UnitStep at hpq ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hoff : ∀ n ≤ N, ¬κ.OnCut (β n) := by
    intro n hn hon
    rcases h.dominantCut_onCut hm hon with ⟨t, ht, he⟩ | ⟨r1, r2⟩ | hr
    · rcases trans_core_contact hk hu (by omega) hmk hnc' hnot (t := 4 * u + n) (s := 4 * m₀ + t)
        (by omega) (by omega) (by omega) (by omega) he.symm with
        ⟨-, -, h1, h2, hA⟩ | ⟨-, hA, -, -, -⟩
      · have := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
        omega
      · have := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
        omega
    · have hmem : embPt P (4 * u + n) ∈ domRayShift P i j m₀ (-1) := by
        simp only [β, Prod.fst_add, Prod.snd_add, scale4Position, fwdShift, Pi.sub_apply]
          at r1 r2
        refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
      have e := h38 (4 * u + n) (by omega) (by omega) hmem
      simp only [β, e, Prod.snd_add, scale4Position, fwdShift, Pi.sub_apply] at r2
      linarith
    · exact trans_misses_north h hu hmk (t := 4 * u + n) (by omega) (by omega) hr
  have hw := κ.pointParity_walk β N hstep hoff N le_rfl
  have h0 : β 0 = scale4Position (pathPos P v₀) := by
    simp only [β, add_zero]
    rw [embPt_tile P (by omega), ← hcu]
    simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  have hNpt : β N ∈ domRayShift P i j m₀ 1 := by
    simp only [β]
    rw [show 4 * u + N = 4 * m₀ by omega, embPt_tile P (by omega)]
    simp only [domRayShift, scale4Position, fwdShift, Pi.sub_apply, Prod.fst_add, Prod.snd_add,
      Set.mem_ofPred_eq]
    constructor <;> push_cast <;> linarith
  have hR : κ.StrictRight (β N) := by
    rcases (h.claim39 hm 1 one_pos hNpt).2 with hon | hr
    · exact absurd hon (hoff N le_rfl)
    · exact hr
  have e1 := hR.2
  rw [hw, h0, hL.2] at e1
  have e2 := congrArg (fun z => z - κ.leftValue) e1
  simp at e2

/-- **`L_{m₀}` is strictly left of `d` when `m₀ ≤ j`** (mrw. 1897–1902): walk down from
`pos(P_{m₀})` (strictly left, Claim 3.12); `L_{m₀}` meets `E[P_{j..k}]` nowhere (Claim 3.6 and the
exit bond is off the tile columns) and lies on a tile column, off `l^j` and `l^k`. -/
theorem domRay_strictLeft_cutD (h : IsShield S P i j k) (hP : ProduciblePath S P) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (hmj : m₀ ≤ j) {x : Point} (hx : x ∈ domRay P m₀) :
    h.cutD.StrictLeft x := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  have hlo := hm.eligible.lo
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨-, hxj1, -⟩ := (gluePoints_east_iff P j).mp h.east_j
  have hkc := h.mid_k_col
  have Winj : ∀ t t', t ≤ 4 * (k + 1) → t' ≤ 4 * (k + 1) → embPt P t = embPt P t' → t = t' :=
    fun t t' ht ht' e => (e4_micro (positionPath P)).2.2.2 t t'
      (by rw [positionPath_length]; omega) (by rw [positionPath_length]; omega) e
  set N := (4 * pathPos P m₀ 1 - x.2).toNat with hN
  let β : ℕ → Point := fun n => (4 * pathPos P m₀ 0, 4 * pathPos P m₀ 1 - n)
  have hβx : β N = x := by
    ext
    · simp only [β]; omega
    · simp only [β]; omega
  have hstep : ∀ n < N, UnitStep (β n) (β (n + 1)) := by
    intro n _
    simp only [β]
    dsimp only [UnitStep]; push_cast; omega
  have hoff : ∀ n ≤ N, ¬h.cutD.OnCut (β n) := by
    intro n _ hon
    rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
    · change embPt P s = β n at he
      by_cases hsk : s ≤ 4 * k
      · have hmem : embPt P s ∈ domRay P m₀ := by
          rw [he]; exact ⟨rfl, by simp only [β]; omega⟩
        have e := (h.claim36 hm).1 s (by omega) hsk hmem
        rw [← embPt_tile P (by omega)] at e
        have := Winj s (4 * m₀) (by omega) (by omega) e
        omega
      · exact h.embPt_k_col (by omega) h2 (pathPos P m₀ 0) (by rw [he])
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      have hr' := ((onOpenRay_south_iff _ _).mp hr).1
      simp only [β, scale4Midpoint, hxj1] at hr'
      omega
    · rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      have hr' := ((onOpenRay_north_iff _ _).mp hr).1
      simp only [β, scale4Midpoint] at hr'
      omega
  have hw := h.cutD.pointParity_walk β N hstep hoff N le_rfl
  have h0 : β 0 = scale4Position (pathPos P m₀) := by
    simp only [β, scale4Position, Nat.cast_zero, sub_zero]
  have hl := ((h.claim312 hP).2 m₀ hmj).2
  refine ⟨?_, ?_⟩
  · rw [← hβx]; exact hoff _ le_rfl
  · rw [← hβx, hw, h0]; exact hl

/-- A micro point of the translated run is a micro point of `E[r̂] + P_iP_j`. -/
theorem run_embPt (h : IsShield S P i j k) {a b u m : ℕ} (hb : b < (cutRoute h).length)
    (hbam : u + (b - a) = m) (hab : a < b) (hmk : m ≤ k)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m) :
    EmbPt (translatedRoute P i j (cutRoute h)) (embPt P t + scale4Position (fwdShift P i j)) := by
  have hk := h.lt_len
  obtain ⟨c, l, hc1, hc2, hl, htc⟩ : ∃ c l, u ≤ c ∧ c < m ∧ l ≤ 4 ∧ t = 4 * c + l := by
    by_cases htm : t < 4 * m
    · exact ⟨t / 4, t % 4, by omega, by omega, by omega, by omega⟩
    · exact ⟨m - 1, 4, by omega, by omega, le_rfl, by omega⟩
  have e := embPt_bond P (c := c) (by omega) (l := l) hl
  rw [← htc] at e
  have hd1 := hrun (c - u) (by omega)
  have hd2 := hrun (c - u + 1) (by omega)
  rw [show u + (c - u) = c by omega] at hd1
  rw [show u + (c - u + 1) = c + 1 by omega, ← add_assoc] at hd2
  have hlen : a + (c - u) + 1 < (cutRoute h).length := by omega
  right
  refine ⟨(Position.translate (fwdShift P i j) (pathPos P c),
    Position.translate (fwdShift P i j) (pathPos P (c + 1))), ?_, l, hl, ?_⟩
  · rw [List.mem_iff_getElem]
    refine ⟨a + (c - u), by simp [translatedRoute]; omega, ?_⟩
    simp only [translatedRoute, List.getElem_zip, List.getElem_tail, List.getElem_map]
    rw [← rv_eq (by omega), ← rv_eq hlen, hd1, hd2]
  · rw [segPt_translate, ← e]

/-- **The translated run meets `L_{m₀}` only at `pos(P_{m₀})`** (mrw. 1877–1902): for `m₀ > j`
by Claim 3.8; for `m₀ ≤ j` it does not meet `L_{m₀}` at all (row 33 puts it in `D`, and `L_{m₀}`
is strictly left of `d`). -/
theorem run_domRay (h : IsShield S P i j k) (hP : ProduciblePath S P)
    (hlen : P.nodes.length = k + 2) {m₀ : ℕ} (hm : IsDominant P i j k m₀)
    (h33 : TranslatedRouteInD h) {a b u : ℕ} (hb : b < (cutRoute h).length) (hu : i + 1 ≤ u)
    (hbam : u + (b - a) = m₀) (hab : a < b)
    (hrun : ∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u + d))
    {t : ℕ} (ht1 : 4 * u ≤ t) (ht2 : t ≤ 4 * m₀)
    (hx : embPt P t + scale4Position (fwdShift P i j) ∈ domRay P m₀) :
    embPt P t + scale4Position (fwdShift P i j) = scale4Position (pathPos P m₀) := by
  have hk := h.lt_len
  have hmk := hm.eligible.hi
  by_cases hmj : j < m₀
  · obtain ⟨r1, r2⟩ := hx
    have hmem : embPt P t ∈ domRayShift P i j m₀ (-1) := by
      simp only [Prod.fst_add, Prod.snd_add, scale4Position, fwdShift, Pi.sub_apply] at r1 r2
      refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
    have e := (h.claim38 hP hlen hm hmj).2 t (by omega) (by omega) hmem
    rw [e]
    simp only [scale4Position, fwdShift, Pi.sub_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  · push_neg at hmj
    exfalso
    exact not_closedRight_of_strictLeft h.cutD (domRay_strictLeft_cutD h hP hm hmj hx)
      (h33.pts _ (run_embPt h hb hbam hab hmk hrun ht1 ht2))

/-- A point of `g₀ = concat(L_{m₀}^←, E[P_{m₀..k}], [P_k, l^k(0)], l^k)` (mrw. 1937–1939 at
`n = 0`; ShieldInduction's `StateBoundaryPoint P k m₀ (initialCurve P m₀)`, whose curve part
`{initialCurve P m₀ z | z ≤ 0}` is `L_{m₀}`). -/
def InitBoundaryPoint (P : TypedPath 2 S.glue.interactionLaw) (k m₀ : ℕ) (x : Point) : Prop :=
  x ∈ domRay P m₀ ∨ (∃ s, 4 * m₀ ≤ s ∧ s ≤ 4 * k + 2 ∧ embPt P s = x) ∨
    OnOpenRay (glueMid P k) north x

/-- A point of the closed exit half bond `[P_k, l^k(0)]` (ShieldInduction's `ExitHalfPoint`). -/
def ExitHalf (P : TypedPath 2 S.glue.interactionLaw) (k : ℕ) (x : Point) : Prop :=
  ∃ s, 4 * k ≤ s ∧ s ≤ 4 * k + 2 ∧ embPt P s = x

end Micro

section Claim315

/-- **Row 35 — Claim 3.15** (mrw. 1795–1902), in the prefix normal form, for a seed-anchored `P`
with `j < k`, given row 33 (`h33`) and the clean branch of row 34 (`hfull : pos(R) = r̂`).
There are route indices `a < b` and path indices `u₀, v₀` with
* Conclusion 1: `i + 1 ≤ u₀ < m₀ ≤ v₀ ≤ k`;
* Conclusion 2 (typed): `P_{u₀} = P_{v₀} + P_jP_i`, so `pos(P_{v₀}) − pos(P_{u₀}) = P_iP_j`;
* the run `R_{a..b} = P_{u₀..m₀}` (`r̂_{a+d} = pos(P_{u₀+d})`, `R_b = P_{m₀}`);
* the contact data of 35a (`a` the last route contact, `v₀` unique, none in `(a, b]`);
* Conclusion 4 at micro level, in the form consumed by the induction (H4 or SC-H4′): either every
  micro point of `E[P_{u₀..m₀}] + P_iP_j` on `c` or on `g₀` is `pos(P_{v₀})` (ordinary), or
  `v₀ = k`, `P_{u₀+1} + P_iP_j = P_{k+1}` and all those contacts lie on the closed exit half bond
  `[P_k, l^k(0)]` (special). -/
theorem claim315 (h : IsShield S P i j k) {parent : Node 2 (GluePort Label)}
    (hP : SeedAnchored S parent P) (hlen : P.nodes.length = k + 2) (hjk : j < k) {m₀ : ℕ}
    (hm : IsDominant P i j k m₀) (h33 : TranslatedRouteInD h)
    (hfull : cleanPrefix h = cutRoute h) :
    ∃ b a u₀ v₀, a < b ∧ b < (cutRoute h).length ∧ i + 1 ≤ u₀ ∧ u₀ < m₀ ∧ m₀ ≤ v₀ ∧ v₀ ≤ k ∧
      (∀ d, d ≤ b - a → rv (cutRoute h) (a + d) = pathPos P (u₀ + d)) ∧ u₀ + (b - a) = m₀ ∧
      pathPos P v₀ - pathPos P u₀ = pathPos P j - pathPos P i ∧
      pathNode P u₀ = Node.translate (backShift P i j) (pathNode P v₀) ∧
      Contact h a v₀ ∧ (∀ v, Contact h a v → v = v₀) ∧
      (∀ a', a < a' → a' ≤ b → ∀ v, ¬Contact h a' v) ∧
      (((∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            h.cut.OnCut (embPt P t + scale4Position (fwdShift P i j)) →
            embPt P t + scale4Position (fwdShift P i j) = scale4Position (pathPos P v₀)) ∧
          ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            InitBoundaryPoint P k m₀ (embPt P t + scale4Position (fwdShift P i j)) →
            embPt P t + scale4Position (fwdShift P i j) = scale4Position (pathPos P v₀)) ∨
        (v₀ = k ∧
          Position.translate (fwdShift P i j) (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          (∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            h.cut.OnCut (embPt P t + scale4Position (fwdShift P i j)) →
            ExitHalf P k (embPt P t + scale4Position (fwdShift P i j))) ∧
          ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
            InitBoundaryPoint P k m₀ (embPt P t + scale4Position (fwdShift P i j)) →
            ExitHalf P k (embPt P t + scale4Position (fwdShift P i j)))) := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hP' : ProduciblePath S P := ⟨parent, hP⟩
  obtain ⟨b, a, u₀, v₀, hab, hb, hu1, huk, hv, hvk, hra, hrb, hseam, hrun, hbam, hc, huniq, hnc⟩ :=
    claim315_partial h hP hlen hjk hm h33 hfull
  have hmk := hm.eligible.hi
  have hlo := hm.eligible.lo
  have hmv := m0_le_v0 h hP' hlen hm hu1 hbam hab hrun hc hv hnc
  obtain ⟨hcu, hnc', hnot⟩ := run_facts h hbam hab.le hrun hc hv hnc
  set w := fwdShift P i j with hw
  have hX0 : embPt P (4 * u₀) + scale4Position w = scale4Position (pathPos P v₀) := by
    rw [embPt_tile P (by omega), ← hcu]
    simp only [scale4Position, Position.translate, Pi.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  -- a contact with `E[P]` between the glues `i` and `k`
  have key : ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ → ∀ s, 4 * i + 2 ≤ s → s ≤ 4 * k + 2 →
      embPt P s = embPt P t + scale4Position w →
      embPt P t + scale4Position w = scale4Position (pathPos P v₀) ∨
        (v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t + scale4Position w)) := by
    intro t ht1 ht2 s hs1 hs2 he
    rcases trans_core_contact hk hu1 (by omega) hmk hnc' hnot ht1 ht2 hs1 hs2 he.symm with
      ⟨rfl, -, -, -, -⟩ | ⟨-, hA, hB, hsk, -⟩
    · exact Or.inl hX0
    · have hvk' : v₀ = k := pathPos_inj P (by omega) (by omega) (hcu.symm.trans hA)
      exact Or.inr ⟨hvk', hB, s, by omega, hs2, he⟩
  have cutc : ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
      h.cut.OnCut (embPt P t + scale4Position w) →
      embPt P t + scale4Position w = scale4Position (pathPos P v₀) ∨
        (v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t + scale4Position w)) := by
    intro t ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
    · exact key t ht1 ht2 s h1 h2 he
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega)] at hr
      exact run_misses_south h hP' h33 hb hbam hab.le hmk hrun ht1 ht2 hr
    · exfalso
      rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P hk] at hr
      exact trans_misses_north h hu1 hmk ht1 ht2 hr
  have bdry : ∀ t, 4 * u₀ ≤ t → t ≤ 4 * m₀ →
      InitBoundaryPoint P k m₀ (embPt P t + scale4Position w) →
      embPt P t + scale4Position w = scale4Position (pathPos P v₀) ∨
        (v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1) ∧
          ExitHalf P k (embPt P t + scale4Position w)) := by
    intro t ht1 ht2 hx
    rcases hx with hL | ⟨s, h1, h2, he⟩ | hr
    · have e := run_domRay h hP' hlen hm h33 hb hu1 hbam hab hrun ht1 ht2 hL
      exact key t ht1 ht2 (4 * m₀) (by omega) (by omega) (by rw [e, embPt_tile P (by omega)])
    · exact key t ht1 ht2 s (by omega) h2 he
    · exact absurd hr (trans_misses_north h hu1 hmk ht1 ht2)
  have hshift : pathPos P v₀ - pathPos P u₀ = pathPos P j - pathPos P i := by
    rw [← hcu]
    funext c
    simp only [hw, Position.translate, fwdShift, Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨b, a, u₀, v₀, hab, hb, hu1, by omega, hmv, hvk, hrun, hbam, hshift, hseam, hc, huniq,
    hnc, ?_⟩
  by_cases hsp : v₀ = k ∧ Position.translate w (pathPos P (u₀ + 1)) = pathPos P (k + 1)
  · right
    have hex : ExitHalf P k (scale4Position (pathPos P v₀)) :=
      ⟨4 * k, le_rfl, by omega, by rw [embPt_tile P (by omega), hsp.1]⟩
    refine ⟨hsp.1, hsp.2, fun t ht1 ht2 hon => ?_, fun t ht1 ht2 hx => ?_⟩
    · rcases cutc t ht1 ht2 hon with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
    · rcases bdry t ht1 ht2 hx with e | ⟨-, -, hE⟩
      · rw [e]; exact hex
      · exact hE
  · left
    refine ⟨fun t ht1 ht2 hon => ?_, fun t ht1 ht2 hx => ?_⟩
    · rcases cutc t ht1 ht2 hon with e | ⟨h1, h2, -⟩
      · exact e
      · exact absurd ⟨h1, h2⟩ hsp
    · rcases bdry t ht1 ht2 hx with e | ⟨h1, h2, -⟩
      · exact e
      · exact absurd ⟨h1, h2⟩ hsp

end Claim315

end Init
end MRW20
end Tile
