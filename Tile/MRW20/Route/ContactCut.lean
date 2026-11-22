/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Route.Candidate
import Tile.Geometry.Planar.TwoEndedCutContact

/-!
# Claim 3.10 (row 29): the auxiliary cut `s` and the no-inversion core

MRW20 PLAN v10 §2 row **29** (Claim 3.10, mrw. 1157–1257), proof P3 (`rounds/r03-pro-P3.md`
§§2–6, reconstruction F5-2 §2, displays restored by P6-3): the selector-free auxiliary-cut
nesting proof, valid for every admissible route after actual-last-edge DEG normalisation.

The route enters this file as a lattice path `W` with the facts `ContactWalk h W` (its first
vertex is `P_{i+1}`, it avoids `P_i`, every unit micro step of every bond is a `RightEdge` of
the cut `c`, its terminal half segment `[W_N, l^k(z)]` has `RightEdge` steps, and its final
bond is not `{P_k, P_{k+1}}`).  An inversion `W_a = P_d`, `W_b = P_e`, `a < b`, `e < d`, with `e`
minimal, is `Inversion`.  From these we build the auxiliary cut of mrw. 1189–1191

  `s = concat(l^i ←, [l^i(0), P_{i+1}], E[P_{i+1..e}], E[W_{b..N}], [W_N, l^k(z)], l^k_z)`

on the carrier `TwoEndedCut` (micro core: `E[P]` from the midpoint of glue `i` to `4·P_e`, then
`E[W]` from `4·W_b` to `4·W_N`, then two horizontal micro steps to the column of `l^k`; south
start tail, north end tail), and derive a contradiction:

1. `s` is a two-ended cut: its core is simple (minimality of `e`; the terminal half segment
   meets neither `E[P_{i..e}]` nor `E[W]`), its south tail is clear (the route never crosses an
   open tail of `c` horizontally: such a step has two `c`-left flanks, G1.8), its north tail is
   clear (the same, and `c`'s end clearance).
2. `c.CurveInClosedRight s`: every `s`-cut edge is a `c`-cut edge or a `RightEdge` of the route.
3. G1.11 (nesting, far-west cell from G1.7): `4·P_d`, on `c` and off `s`, is `s`-strictly left.
4. G1.14 on the micro walk of `W_{0..a}` (from `4·P_{i+1}` on `s` to `4·P_d`): the last `s`
   vertex `x` is on the common arc of `c` and `s` (J, `E[P_{i+1..e}]` before `P_e`, the south
   tail), where G1.12 transfers the `s`-left flanks of the departing step to `c`, contradicting
   `RightEdge`.  Every other part of `s` is excluded by simplicity of `W` or by the terminal
   facts.

No visibility beyond the shield's cut, no priority and no maximality are used.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## Micro paths from point functions, micro walks -/

section Micro

/-- A micro path given by its point function on `0..M` (unit steps, injective). -/
def ofPoints (f : ℕ → Point) (M : ℕ) (hstep : ∀ t < M, UnitStep (f t) (f (t + 1)))
    (hinj : ∀ s t, s ≤ M → t ≤ M → f s = f t → s = t) : MicroPath where
  vertices := (List.range (M + 1)).map fun t => Point.toPosition (f t)
  ne_nil := by simp
  chain := by
    rw [List.isChain_map, List.isChain_range_succ]
    intro m hm
    exact adjacent_toPosition (hstep m hm)
  nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy hxy
    exact hinj x y (by have := List.mem_range.mp hx; omega) (by have := List.mem_range.mp hy; omega)
      (toPosition_injective hxy)

theorem ofPoints_len (f : ℕ → Point) (M : ℕ) (hs : ∀ t < M, UnitStep (f t) (f (t + 1)))
    (hi : ∀ s t, s ≤ M → t ≤ M → f s = f t → s = t) :
    MicroPath.len (ofPoints f M hs hi) = M := by
  simp [MicroPath.len, ofPoints]

theorem ofPoints_pt (f : ℕ → Point) (M : ℕ) (hs : ∀ t < M, UnitStep (f t) (f (t + 1)))
    (hi : ∀ s t, s ≤ M → t ≤ M → f s = f t → s = t) {t : ℕ} (ht : t ≤ M) :
    MicroPath.pt (ofPoints f M hs hi) t = f t := by
  unfold MicroPath.pt
  rw [LatticePath.vertexAt_eq (ofPoints f M hs hi) (s := t) (by simp [ofPoints]; omega)]
  simp only [ofPoints, List.getElem_map, List.getElem_range]
  exact ofPosition_toPosition _

variable (L : LatticePath 2)

theorem mw_len : MicroPath.len (microWalk L) = 4 * (L.vertices.length - 1) := by
  unfold MicroPath.len; rw [microWalk_length]; omega

theorem mw_pt {t : ℕ} (ht : t ≤ 4 * (L.vertices.length - 1)) :
    MicroPath.pt (microWalk L) t = segPt (L.vertexAt (t / 4)) (L.vertexAt (t / 4 + 1)) (t % 4) := by
  rw [microWalk_pt L ht]; unfold walkPt; simp only [zero_add]

theorem mw_vertex {n : ℕ} (hn : n < L.vertices.length) :
    MicroPath.pt (microWalk L) (4 * n) = scale4Position (L.vertexAt n) := by
  rw [mw_pt L (t := 4 * n) (by omega), show 4 * n / 4 = n by omega, show 4 * n % 4 = 0 by omega,
    segPt_zero]

theorem mw_inj {t t' : ℕ} (ht : t ≤ 4 * (L.vertices.length - 1))
    (ht' : t' ≤ 4 * (L.vertices.length - 1))
    (e : MicroPath.pt (microWalk L) t = MicroPath.pt (microWalk L) t') : t = t' :=
  MicroPath.pt_inj _ (by rw [mw_len]; exact ht) (by rw [mw_len]; exact ht') e

theorem mw_step {t : ℕ} (ht : t < 4 * (L.vertices.length - 1)) :
    UnitStep (MicroPath.pt (microWalk L) t) (MicroPath.pt (microWalk L) (t + 1)) :=
  MicroPath.pt_unitStep _ (by rw [mw_len]; exact ht)

/-- Every micro-walk point is point `σ ≤ 4` of some bond `g`. -/
theorem mw_bond (h2 : 2 ≤ L.vertices.length) {t : ℕ} (ht : t ≤ 4 * (L.vertices.length - 1)) :
    ∃ g σ, g + 1 < L.vertices.length ∧ σ ≤ 4 ∧ t = 4 * g + σ ∧
      MicroPath.pt (microWalk L) t = segPt (L.vertexAt g) (L.vertexAt (g + 1)) σ := by
  by_cases hlt : t < 4 * (L.vertices.length - 1)
  · refine ⟨t / 4, t % 4, by omega, by omega, by omega, ?_⟩
    rw [← microWalk_glue L (c := t / 4) (by omega) (k := t % 4) (by omega)]
    congr 1; omega
  · refine ⟨L.vertices.length - 2, 4, by omega, le_rfl, by omega, ?_⟩
    rw [← microWalk_glue L (c := L.vertices.length - 2) (by omega) le_rfl]
    congr 1; omega

/-- A micro step `t → t + 1` of the micro walk is micro step `t % 4` of bond `t / 4`. -/
theorem mw_step_seg {t : ℕ} (ht : t < 4 * (L.vertices.length - 1)) :
    MicroPath.pt (microWalk L) t = segPt (L.vertexAt (t / 4)) (L.vertexAt (t / 4 + 1)) (t % 4) ∧
      MicroPath.pt (microWalk L) (t + 1) =
        segPt (L.vertexAt (t / 4)) (L.vertexAt (t / 4 + 1)) (t % 4 + 1) := by
  have e1 := microWalk_glue L (c := t / 4) (by omega) (k := t % 4) (by omega)
  have e2 := microWalk_glue L (c := t / 4) (by omega) (k := t % 4 + 1) (by omega)
  rw [show 4 * (t / 4) + t % 4 = t by omega] at e1
  rw [show 4 * (t / 4) + (t % 4 + 1) = t + 1 by omega] at e2
  exact ⟨e1, e2⟩

end Micro

/-! ## Bond geometry -/

section Bonds

theorem pt_eq {a b c d : ℤ} (h1 : a = c) (h2 : b = d) : ((a, b) : Point) = (c, d) := by
  subst h1; subst h2; rfl

theorem scale4_inj {A C : Position 2} (h : scale4Position A = scale4Position C) : A = C := by
  simp only [scale4Position, Prod.mk.injEq] at h
  exact position2_ext (by omega) (by omega)

/-- A micro point strictly inside a bond lies on no other bond: the bonds are equal. -/
theorem sym2_of_segPt {A B C D : Position 2} (hAB : Adjacent A B) (hCD : Adjacent C D)
    {σ τ : ℕ} (hσ0 : 0 < σ) (hσ : σ < 4) (hτ : τ ≤ 4) (e : segPt A B σ = segPt C D τ) :
    s(A, B) = s(C, D) := by
  have key : (A 0 = C 0 ∧ A 1 = C 1 ∧ B 0 = D 0 ∧ B 1 = D 1) ∨
      (A 0 = D 0 ∧ A 1 = D 1 ∧ B 0 = C 0 ∧ B 1 = C 1) := by
    rcases segPt_cases hAB with ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ | ⟨a0, a1, ea⟩ <;>
      rcases segPt_cases hCD with ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ | ⟨c0, c1, ec⟩ <;>
      rw [ea, ec] at e <;> simp only [Prod.mk.injEq] at e <;> omega
  rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [position2_ext h1 h2, position2_ext h3 h4]
  · rw [position2_ext h1 h2, position2_ext h3 h4]; exact Sym2.eq_swap

theorem segPt_two_of_sym2 {A B C D : Position 2} (h : s(A, B) = s(C, D)) :
    segPt A B 2 = segPt C D 2 := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp only [segPt, Nat.cast_ofNat]
    exact pt_eq (by ring) (by ring)

/-- Two micro points `σ, σ' < 4` of two bonds: both lattice points of the same position, or both
interior and the start of each bond is an endpoint of the other. -/
theorem seg_meet {A B C D : Position 2} {σ σ' : ℕ} (hσ : σ < 4) (hσ' : σ' < 4)
    (hAB : σ ≠ 0 → Adjacent A B) (hCD : σ' ≠ 0 → Adjacent C D)
    (e : segPt A B σ = segPt C D σ') :
    (σ = 0 ∧ σ' = 0 ∧ A = C) ∨ (σ ≠ 0 ∧ σ' ≠ 0 ∧ (A = C ∨ A = D) ∧ (C = A ∨ C = B)) := by
  by_cases h0 : σ = 0 <;> by_cases h0' : σ' = 0
  · subst h0; subst h0'
    rw [segPt_zero, segPt_zero] at e
    exact Or.inl ⟨rfl, rfl, scale4_inj e⟩
  · subst h0
    rw [segPt_zero] at e
    exact absurd (segPt_tile (hCD h0') hσ' (c := A 0) (r := A 1) e.symm).1 h0'
  · subst h0'
    rw [segPt_zero] at e
    exact absurd (segPt_tile (hAB h0) hσ (c := C 0) (r := C 1) e).1 h0
  · exact Or.inr ⟨h0, h0', segPt_meet (hAB h0) (hCD h0') hσ hσ' e,
      segPt_meet (hCD h0') (hAB h0) hσ' hσ e.symm⟩

end Bonds


/-! ## Facts about the cut `c` -/

section CutFacts

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The micro walk point `t` of `E[P]`. -/
def Ppt (P : TypedPath 2 law) (t : ℕ) : Point := MicroPath.pt (microWalk (positionPath P)) t

theorem Ppt_seg (P : TypedPath 2 law) {n σ : ℕ} (hn : n + 1 < P.nodes.length) (hσ : σ ≤ 4) :
    Ppt P (4 * n + σ) = segPt (pathPos P n) (pathPos P (n + 1)) σ := by
  have hc : n + 1 < (positionPath P).vertices.length := by rw [positionPath_length]; exact hn
  unfold Ppt
  rw [microWalk_glue _ hc hσ, positionPath_vertexAt P (n := n) (by omega),
    positionPath_vertexAt P hn]

theorem Ppt_vertex (P : TypedPath 2 law) {n : ℕ} (hn : n < P.nodes.length) :
    Ppt P (4 * n) = scale4Position (pathPos P n) := by
  have hc : n < (positionPath P).vertices.length := by rw [positionPath_length]; exact hn
  unfold Ppt
  rw [mw_vertex _ hc, positionPath_vertexAt P hn]

theorem Ppt_pt (P : TypedPath 2 law) {t : ℕ} (ht : t ≤ 4 * (P.nodes.length - 1)) :
    Ppt P t = segPt (pathPos P (t / 4)) (pathPos P (t / 4 + 1)) (t % 4) ∧
      (t % 4 ≠ 0 → t / 4 + 1 < P.nodes.length) := by
  have hl := positionPath_length P
  have hpos := P.nodes_length_pos
  refine ⟨?_, fun h => by omega⟩
  unfold Ppt
  rw [mw_pt _ (t := t) (by rw [hl]; exact ht)]
  by_cases h4 : t % 4 = 0
  · rw [h4, segPt_zero, segPt_zero, positionPath_vertexAt P (n := t / 4) (by omega)]
  · rw [positionPath_vertexAt P (n := t / 4) (by omega),
      positionPath_vertexAt P (n := t / 4 + 1) (by omega)]

theorem Ppt_inj (P : TypedPath 2 law) {t t' : ℕ} (ht : t ≤ 4 * (P.nodes.length - 1))
    (ht' : t' ≤ 4 * (P.nodes.length - 1)) (e : Ppt P t = Ppt P t') : t = t' :=
  mw_inj _ (by rw [positionPath_length]; exact ht) (by rw [positionPath_length]; exact ht') e

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem cut_m (h : IsShield S P i j k) : h.cut.m = 4 * (k - i) :=
  glueCore_len (positionPath P) h.lt_ik.le h.len_pos

theorem cut_d0 (h : IsShield S P i j k) : h.cut.d0 = .negative := rfl
theorem cut_d1 (h : IsShield S P i j k) : h.cut.d1 = .positive := rfl
theorem cut_d0_coeff (h : IsShield S P i j k) : h.cut.d0.coefficient = -1 := rfl
theorem cut_d1_coeff (h : IsShield S P i j k) : h.cut.d1.coefficient = 1 := rfl

theorem cut_core_pt (h : IsShield S P i j k) {u : ℕ} (hu : u ≤ 4 * (k - i)) :
    h.cut.core.pt u = Ppt P (4 * i + 2 + u) := by
  have e := h.cutPt_walk (t := 4 * i + 2 + u) (by omega) (by have := h.lt_ik; omega)
  rw [show 4 * i + 2 + u - (4 * i + 2) = u by omega,
    TwoEndedCut.cutPt_nat (κ := h.cut) (x := u) (by rw [cut_m h]; exact hu)] at e
  exact e

theorem cut_cutPt_nat (h : IsShield S P i j k) {u : ℕ} (hu : u ≤ 4 * (k - i)) :
    h.cut.cutPt (u : ℤ) = Ppt P (4 * i + 2 + u) := by
  rw [TwoEndedCut.cutPt_nat (κ := h.cut) (x := u) (by rw [cut_m h]; exact hu), cut_core_pt h hu]

theorem east_i_coords (h : IsShield S P i j k) :
    pathPos P (i + 1) 0 = pathPos P i 0 + 1 ∧ pathPos P (i + 1) 1 = pathPos P i 1 :=
  ((gluePoints_east_iff P i).mp h.east_i).2

theorem cut_pt0 (h : IsShield S P i j k) :
    h.cut.core.pt 0 = (4 * pathPos P i 0 + 2, 4 * pathPos P i 1) := by
  obtain ⟨e0, e1⟩ := east_i_coords h
  rw [cut_core_pt h (u := 0) (by omega), Nat.add_zero,
    Ppt_seg P (n := i) (σ := 2) h.east_i.1 (by norm_num)]
  simp only [segPt, e0, e1, Nat.cast_ofNat]
  exact pt_eq (by ring) (by ring)

theorem cut_end (h : IsShield S P i j k) : h.cut.core.pt h.cut.m = glueMid P k := by
  have hik := h.lt_ik
  rw [cut_m h, cut_core_pt h le_rfl, show 4 * i + 2 + 4 * (k - i) = 4 * k + 2 by omega,
    Ppt_seg P (n := k) (σ := 2) h.lt_len (by norm_num), segPt_two]
  rfl

/-- Glue `k` is horizontal: its midpoint is two micro units from `4·P_k`. -/
theorem glueMid_k (h : IsShield S P i j k) :
    ((glueMid P k).1 = 4 * pathPos P k 0 + 2 ∧ pathPos P (k + 1) 0 = pathPos P k 0 + 1 ∨
      (glueMid P k).1 = 4 * pathPos P k 0 - 2 ∧ pathPos P (k + 1) 0 = pathPos P k 0 - 1) ∧
    (glueMid P k).2 = 4 * pathPos P k 1 ∧ pathPos P (k + 1) 1 = pathPos P k 1 := by
  have hk1 := h.glue_k_horizontal
  simp only [glueMid, scale4Midpoint]
  rcases adjacent_coords (pathPos_adjacent P h.lt_len) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
    ⟨h0, h1⟩ <;> omega

theorem cut_X0 (h : IsShield S P i j k) : h.cut.X0 = 4 * pathPos P i 0 + 2 := by
  show (h.cut.core.pt 0).1 = _; rw [cut_pt0 h]
theorem cut_y0 (h : IsShield S P i j k) : h.cut.y0 = 4 * pathPos P i 1 := by
  show (h.cut.core.pt 0).2 = _; rw [cut_pt0 h]
theorem cut_X1 (h : IsShield S P i j k) : h.cut.X1 = (glueMid P k).1 := by
  show (h.cut.core.pt h.cut.m).1 = _; rw [cut_end h]
theorem cut_y1 (h : IsShield S P i j k) : h.cut.y1 = (glueMid P k).2 := by
  show (h.cut.core.pt h.cut.m).2 = _; rw [cut_end h]

theorem cut_low (h : IsShield S P i j k) {K : ℤ} (hK : K ≤ 0) :
    h.cut.cutPt K = (h.cut.X0, h.cut.y0 + K) :=
  (TwoEndedCut.cutPt_ray0 h.cut hK).trans (pt_eq rfl (by rw [cut_d0_coeff h]; ring))

theorem cut_high (h : IsShield S P i j k) {K : ℤ} (hK : (h.cut.m : ℤ) ≤ K) :
    h.cut.cutPt K = (h.cut.X1, h.cut.y1 + (K - h.cut.m)) :=
  (TwoEndedCut.cutPt_ray1 h.cut hK).trans (pt_eq rfl (by rw [cut_d1_coeff h]; ring))

theorem onRay0_iff (h : IsShield S P i j k) (p : Point) :
    h.cut.OnRay0 p ↔ p.1 = h.cut.X0 ∧ p.2 < h.cut.y0 := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨rfl, ?_⟩
    show h.cut.y0 + h.cut.d0.coefficient * n < h.cut.y0
    rw [cut_d0_coeff h]; omega
  · rintro ⟨h1, h2⟩
    refine ⟨(h.cut.y0 - p.2).toNat, by omega, Prod.ext h1.symm ?_⟩
    show h.cut.y0 + h.cut.d0.coefficient * ((h.cut.y0 - p.2).toNat : ℤ) = p.2
    rw [cut_d0_coeff h]; omega

theorem onRay1_iff (h : IsShield S P i j k) (p : Point) :
    h.cut.OnRay1 p ↔ p.1 = h.cut.X1 ∧ h.cut.y1 < p.2 := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨rfl, ?_⟩
    show h.cut.y1 < h.cut.y1 + h.cut.d1.coefficient * n
    rw [cut_d1_coeff h]; omega
  · rintro ⟨h1, h2⟩
    refine ⟨(p.2 - h.cut.y1).toNat, by omega, Prod.ext h1.symm ?_⟩
    show h.cut.y1 + h.cut.d1.coefficient * ((p.2 - h.cut.y1).toNat : ℤ) = p.2
    rw [cut_d1_coeff h]; omega

/-- Core points of `c` on the column of `l^k` are not above glue `k` (end clearance). -/
theorem cut_col_X1 (h : IsShield S P i j k) {u : ℕ} (hu : u ≤ h.cut.m)
    (hx : (h.cut.core.pt u).1 = (glueMid P k).1) : (h.cut.core.pt u).2 ≤ (glueMid P k).2 := by
  have := h.cut.end_clear' u hu (by rw [cut_X1 h]; exact hx)
  rw [cut_d1_coeff h, cut_y1 h] at this; omega

/-- The only core point of `c` at glue `k`'s height on its column is the last one. -/
theorem cut_col_X1_eq (h : IsShield S P i j k) {u : ℕ} (hu : u ≤ h.cut.m)
    (hx : (h.cut.core.pt u).1 = (glueMid P k).1) (hy : (glueMid P k).2 ≤ (h.cut.core.pt u).2) :
    u = h.cut.m := by
  have h2 := cut_col_X1 h hu hx
  apply h.cut.core.pt_inj hu le_rfl
  show h.cut.core.pt u = h.cut.core.pt h.cut.m
  rw [cut_end h]
  exact Prod.ext hx (by omega)

/-- Core points of `c` on the column of `l^i` are not below glue `i` (start clearance). -/
theorem cut_col_X0 (h : IsShield S P i j k) {u : ℕ} (hu : u ≤ h.cut.m)
    (hx : (h.cut.core.pt u).1 = h.cut.X0) : h.cut.y0 ≤ (h.cut.core.pt u).2 := by
  have := h.cut.start_clear' u hu hx
  rw [cut_d0_coeff h] at this; omega

/-! ### No route step crosses an open tail of `c` -/

/-- At a point where the cut runs straight north, the horizontal edge to the west has both
flanks left (G1.8) and is not a cut edge: it is not a `RightEdge`. -/
theorem not_rightEdge_north (κ : TwoEndedCut) {K x y : ℤ} (h0 : κ.cutPt (K - 1) = (x, y - 1))
    (h1 : κ.cutPt K = (x, y)) (h2 : κ.cutPt (K + 1) = (x, y + 1)) :
    ¬κ.RightEdge (.horizontal (x - 1, y)) := by
  have hs0 := (κ.step_cells (K - 1)).1
  rw [show K - 1 + 1 = K by ring, h0, h1] at hs0
  have hl0 : leftCell (x, y - 1) (x, y) = (x - 1, y - 1) := leftCell_from_south x y
  rw [hl0] at hs0
  rintro (hc | ⟨hr0, -⟩)
  · rcases κ.cutEdge_at (k := K) (Or.inr (by rw [h1]; simp [UnitEdge.tip])) hc with ht | ht
    · rw [h0, h1] at ht
      simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq] at ht
      omega
    · rw [h1, h2] at ht
      simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq] at ht
      omega
  · simp only [UnitEdge.flankLo] at hr0
    exact TwoEndedCut.zmod2_not_self_add_one _ (hs0.symm.trans hr0)

theorem not_rightEdge_ray0 (h : IsShield S P i j k) {p : Point} (hp : h.cut.OnRay0 p) :
    ¬h.cut.RightEdge (.horizontal (p.1 - 1, p.2)) := by
  obtain ⟨hx, hy⟩ := (onRay0_iff h p).mp hp
  obtain ⟨x, y⟩ := p
  simp only at hx hy ⊢
  subst hx
  exact not_rightEdge_north h.cut (K := y - h.cut.y0)
    ((cut_low h (by omega)).trans (pt_eq rfl (by ring)))
    ((cut_low h (by omega)).trans (pt_eq rfl (by ring)))
    ((cut_low h (by omega)).trans (pt_eq rfl (by ring)))

theorem not_rightEdge_ray1 (h : IsShield S P i j k) {p : Point} (hp : h.cut.OnRay1 p) :
    ¬h.cut.RightEdge (.horizontal (p.1 - 1, p.2)) := by
  obtain ⟨hx, hy⟩ := (onRay1_iff h p).mp hp
  obtain ⟨x, y⟩ := p
  simp only at hx hy ⊢
  subst hx
  exact not_rightEdge_north h.cut (K := (h.cut.m : ℤ) + (y - h.cut.y1))
    ((cut_high h (by omega)).trans (pt_eq rfl (by ring)))
    ((cut_high h (by omega)).trans (pt_eq rfl (by ring)))
    ((cut_high h (by omega)).trans (pt_eq rfl (by ring)))

/-- A bond whose micro steps are all `RightEdge`s, through a micro point on a glue column
(`x ≡ 2 mod 4`), has a `RightEdge` west of that point. -/
theorem bond_cross (h : IsShield S P i j k) {A B : Position 2} (hAB : Adjacent A B)
    (hR : ∀ σ < 4, ∀ E : UnitEdge, E.Traverses (segPt A B σ) (segPt A B (σ + 1)) →
      h.cut.RightEdge E)
    {σ : ℕ} (hσ : σ ≤ 4) {z : ℤ} (hx : (segPt A B σ).1 = 4 * z + 2) :
    h.cut.RightEdge (.horizontal ((segPt A B σ).1 - 1, (segPt A B σ).2)) := by
  rcases segPt_cases hAB with ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩ | ⟨-, -, ea⟩
  · have h2 : σ = 2 := by rw [ea] at hx; simp only at hx; omega
    subst h2
    apply hR 1 (by norm_num)
    left
    simp [ea, UnitEdge.base, UnitEdge.tip]; omega
  · have h2 : σ = 2 := by rw [ea] at hx; simp only at hx; omega
    subst h2
    apply hR 2 (by norm_num)
    right
    simp [ea, UnitEdge.base, UnitEdge.tip]; omega
  · exfalso; rw [ea] at hx; simp only at hx; omega
  · exfalso; rw [ea] at hx; simp only at hx; omega

/-- **The route never meets an open tail of `c`.**  A bond whose micro steps are `RightEdge`s
of `c` has no micro point on the open south tail `l^i` or on the open north tail `l^k`
(the step across the tail would have two `c`-left flanks). -/
theorem bond_avoids_rays (h : IsShield S P i j k) {A B : Position 2} (hAB : Adjacent A B)
    (hR : ∀ σ < 4, ∀ E : UnitEdge, E.Traverses (segPt A B σ) (segPt A B (σ + 1)) →
      h.cut.RightEdge E)
    {σ : ℕ} (hσ : σ ≤ 4) :
    ¬h.cut.OnRay0 (segPt A B σ) ∧ ¬h.cut.OnRay1 (segPt A B σ) := by
  constructor
  · intro hr
    have hx : (segPt A B σ).1 = 4 * pathPos P i 0 + 2 := by
      rw [((onRay0_iff h _).mp hr).1, cut_X0 h]
    exact not_rightEdge_ray0 h hr (bond_cross h hAB hR hσ hx)
  · intro hr
    have hx : (segPt A B σ).1 = (glueMid P k).1 := by
      rw [((onRay1_iff h _).mp hr).1, cut_X1 h]
    rcases (glueMid_k h).1 with ⟨hk, -⟩ | ⟨hk, -⟩
    · exact not_rightEdge_ray1 h hr (bond_cross h hAB hR hσ (z := pathPos P k 0) (by omega))
    · exact not_rightEdge_ray1 h hr (bond_cross h hAB hR hσ (z := pathPos P k 0 - 1) (by omega))

end CutFacts

/-! ## The route as a walk: `ContactWalk` -/

section Walk

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The last vertex `W_N` of a lattice path. -/
def lastV (W : LatticePath 2) : Position 2 := W.vertexAt (W.vertices.length - 1)

/-- `±1`: the side of `W_N` on which the column of `l^k` lies. -/
def tδ (P : TypedPath 2 law) (k : ℕ) (W : LatticePath 2) : ℤ :=
  ((glueMid P k).1 - 4 * lastV W 0) / 2

/-- The lattice neighbour of `W_N` across the column of `l^k`; the terminal half segment
`[W_N, l^k(z)]` is the first half of the unit segment `W_N → tstar`. -/
def tstar (P : TypedPath 2 law) (k : ℕ) (W : LatticePath 2) : Position 2 :=
  pos2 (lastV W 0 + tδ P k W) (lastV W 1)

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **The route facts used by Claim 3.10** (for `W = r̂`, derived from `Admissible` in
`Route/Contacts`): first vertex `P_{i+1}`, `P_i` not visited, every micro step of every bond and
of the terminal half segment `[W_N, l^k(z)]` is a `RightEdge` of `c` (the edge-aware reading of
"the curve lies in `C`", mrw. 1136–1137), the terminal contact of mrw. 1133–1135, and the
actual-last-edge rule of row 28a: the final bond is not `{P_k, P_{k+1}}`. -/
structure ContactWalk (h : IsShield S P i j k) (W : LatticePath 2) : Prop where
  head : W.vertexAt 0 = pathPos P (i + 1)
  not_i : ∀ g < W.vertices.length, W.vertexAt g ≠ pathPos P i
  bond_right : ∀ g, g + 1 < W.vertices.length → ∀ σ < 4, ∀ E : UnitEdge,
    E.Traverses (segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ)
      (segPt (W.vertexAt g) (W.vertexAt (g + 1)) (σ + 1)) → h.cut.RightEdge E
  term_x : (glueMid P k).1 = 4 * lastV W 0 + 2 ∨ (glueMid P k).1 = 4 * lastV W 0 - 2
  term_y : (glueMid P k).2 ≤ 4 * lastV W 1
  term_right : ∀ u < 2, ∀ E : UnitEdge, E.Traverses (segPt (lastV W) (tstar P k W) u)
    (segPt (lastV W) (tstar P k W) (u + 1)) → h.cut.RightEdge E
  last_ne : ∀ g, g + 2 = W.vertices.length →
    s(W.vertexAt g, W.vertexAt (g + 1)) ≠ s(pathPos P k, pathPos P (k + 1))

/-- **An inversion of Claim 3.10 with `e` minimal** (mrw. 1167–1171): `W_a = P_d`, `W_b = P_e`,
`a < b`, `i + 1 ≤ e < d ≤ k`, and no later vertex `W_g`, `g > a`, is a `P_f` with
`i + 1 ≤ f < e`. -/
structure Inversion (P : TypedPath 2 law) (i k : ℕ) (W : LatticePath 2) (a b d e : ℕ) : Prop where
  lt_ab : a < b
  lt_b : b < W.vertices.length
  lt_ed : e < d
  le_dk : d ≤ k
  le_e : i + 1 ≤ e
  at_a : W.vertexAt a = pathPos P d
  at_b : W.vertexAt b = pathPos P e
  min : ∀ g, a < g → g < W.vertices.length → ∀ f, i + 1 ≤ f → f < e → W.vertexAt g ≠ pathPos P f

/-- The micro walk point `t` of `E[W]`. -/
def Wpt (W : LatticePath 2) (t : ℕ) : Point := MicroPath.pt (microWalk W) t

variable {h : IsShield S P i j k} {W : LatticePath 2}

theorem tδ_cases (hW : ContactWalk h W) :
    (tδ P k W = 1 ∧ (glueMid P k).1 = 4 * lastV W 0 + 2) ∨
      (tδ P k W = -1 ∧ (glueMid P k).1 = 4 * lastV W 0 - 2) := by
  unfold tδ
  rcases hW.term_x with hx | hx <;> rw [hx] <;> omega

theorem tstar_coords : tstar P k W 0 = lastV W 0 + tδ P k W ∧ tstar P k W 1 = lastV W 1 := by
  simp [tstar, pos2]

theorem segPt_tstar (u : ℕ) :
    segPt (lastV W) (tstar P k W) u = (4 * lastV W 0 + u * tδ P k W, 4 * lastV W 1) := by
  obtain ⟨h0, h1⟩ := tstar_coords (P := P) (k := k) (W := W)
  simp only [segPt, h0, h1]
  exact pt_eq (by ring) (by ring)

theorem adj_tstar (hW : ContactWalk h W) : Adjacent (lastV W) (tstar P k W) := by
  apply unitStep_ofPosition_iff.mp
  obtain ⟨h0, h1⟩ := tstar_coords (P := P) (k := k) (W := W)
  unfold UnitStep
  rcases tδ_cases hW with ⟨hd, -⟩ | ⟨hd, -⟩
  · left; constructor
    · show tstar P k W 0 = lastV W 0 + 1; rw [h0, hd]
    · show tstar P k W 1 = lastV W 1; rw [h1]
  · right; left; constructor
    · show tstar P k W 0 = lastV W 0 - 1; rw [h0, hd, ← sub_eq_add_neg]
    · show tstar P k W 1 = lastV W 1; rw [h1]

/-- The terminal point `l^k(z)` is micro point `2` of `W_N → tstar`. -/
theorem segPt_tstar_two (hW : ContactWalk h W) :
    segPt (lastV W) (tstar P k W) 2 = ((glueMid P k).1, 4 * lastV W 1) := by
  rw [segPt_tstar]
  rcases tδ_cases hW with ⟨hd, hx⟩ | ⟨hd, hx⟩ <;> rw [hd, hx] <;>
    exact pt_eq (by simp only [Nat.cast_ofNat]; ring) rfl

end Walk

/-! ## The auxiliary cut `s` -/

section Aux

variable {law : Model.InteractionLaw (GluePort Label)}

/-- `m₁ = 4(e − i) − 2`: the core index of `4·P_e` in `s` (end of `J ∪ E[P_{i+1..e}]`). -/
def auxM1 (i e : ℕ) : ℕ := 4 * (e - i) - 2

/-- `m₂ = m₁ + 4(N − b)`: the core index of `4·W_N` in `s` (end of `E[W_{b..N}]`). -/
def auxM2 (i e b : ℕ) (W : LatticePath 2) : ℕ := auxM1 i e + 4 * (W.vertices.length - 1 - b)

/-- **The core of the auxiliary cut `s`** (mrw. 1189–1191), as a point function on
`0..m₂ + 2`: `E[P]` from the midpoint of glue `i` to `4·P_e`, then `E[W]` from `4·W_b` to
`4·W_N`, then the terminal half segment to the column of `l^k`. -/
def auxF (P : TypedPath 2 law) (i k e b : ℕ) (W : LatticePath 2) (u : ℕ) : Point :=
  if u ≤ auxM1 i e then Ppt P (4 * i + 2 + u)
  else if u ≤ auxM2 i e b W then Wpt W (4 * b + (u - auxM1 i e))
  else segPt (lastV W) (tstar P k W) (u - auxM2 i e b W)

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
  {h : IsShield S P i j k} {W : LatticePath 2} {a b d e : ℕ}

section Basic

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)
include hW hI

theorem inv_two_le : i + 2 ≤ e := by
  by_contra hc
  have he : e = i + 1 := by have := hI.le_e; omega
  have h0 := hW.head
  rw [← he, ← hI.at_b] at h0
  have := W.vertexAt_inj (List.length_pos_iff.mpr W.ne_nil) hI.lt_b h0
  have := hI.lt_ab
  omega

theorem inv_e_lt_k : e < k := lt_of_lt_of_le hI.lt_ed hI.le_dk

theorem inv_len : 2 ≤ W.vertices.length := by
  have := hI.lt_ab; have := hI.lt_b; omega

theorem m1_eq : 4 * i + 2 + auxM1 i e = 4 * e := by
  have := inv_two_le hW hI; unfold auxM1; omega

theorem m1_ge : 6 ≤ auxM1 i e := by
  have := inv_two_le hW hI; unfold auxM1; omega

theorem m1_le : auxM1 i e + 6 ≤ 4 * (k - i) := by
  have := inv_two_le hW hI; have := inv_e_lt_k hW hI; unfold auxM1; omega

theorem m12 : auxM1 i e ≤ auxM2 i e b W := by unfold auxM2; omega

theorem Ppt_e : Ppt P (4 * e) = scale4Position (pathPos P e) :=
  Ppt_vertex P (by have := inv_e_lt_k hW hI; have := h.lt_len; omega)

theorem Wpt_b : Wpt W (4 * b) = scale4Position (pathPos P e) := by
  unfold Wpt; rw [mw_vertex W hI.lt_b, hI.at_b]

theorem Wpt_N : Wpt W (4 * (W.vertices.length - 1)) = scale4Position (lastV W) := by
  unfold Wpt
  rw [mw_vertex W (n := W.vertices.length - 1) (by have := inv_len hW hI; omega)]
  rfl

theorem auxF_A {u : ℕ} (hu : u ≤ auxM1 i e) : auxF P i k e b W u = Ppt P (4 * i + 2 + u) := by
  unfold auxF; rw [if_pos hu]

theorem auxF_B {u : ℕ} (h1 : auxM1 i e ≤ u) (h2 : u ≤ auxM2 i e b W) :
    auxF P i k e b W u = Wpt W (4 * b + (u - auxM1 i e)) := by
  unfold auxF
  by_cases hu : u ≤ auxM1 i e
  · rw [if_pos hu]
    obtain rfl : u = auxM1 i e := by omega
    simp only [Nat.sub_self, Nat.add_zero]
    rw [m1_eq hW hI, Ppt_e hW hI, Wpt_b hW hI]
  · rw [if_neg hu, if_pos h2]

theorem auxF_T {u : ℕ} (h2 : auxM2 i e b W ≤ u) :
    auxF P i k e b W u = segPt (lastV W) (tstar P k W) (u - auxM2 i e b W) := by
  have hb := hI.lt_b
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hle := m12 hW hI
  by_cases hu : u ≤ auxM2 i e b W
  · obtain rfl : u = auxM2 i e b W := by omega
    rw [Nat.sub_self, segPt_zero]
    by_cases hb' : b = W.vertices.length - 1
    · have e2 : auxM2 i e b W = auxM1 i e := by rw [hm2]; omega
      rw [auxF_A hW hI (u := auxM2 i e b W) (by omega), e2, m1_eq hW hI, Ppt_e hW hI,
        ← hI.at_b, hb']
      rfl
    · rw [auxF_B hW hI (u := auxM2 i e b W) hle le_rfl, hm2,
        show 4 * b + (auxM1 i e + 4 * (W.vertices.length - 1 - b) - auxM1 i e) =
          4 * (W.vertices.length - 1) by omega, Wpt_N hW hI]
  · unfold auxF
    rw [if_neg (by omega), if_neg hu]

end Basic

/-! ### The three pieces of the core meet only at the junctions -/

section Cross

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)
include hW hI

/-- An interior point of the terminal half segment is on no bond `P_f P_{f+1}`, `f < e`. -/
theorem T_not_A {f : ℕ} (hf : i ≤ f) (hfe : f + 1 ≤ e) {σ v : ℕ} (hσ : σ ≤ 4) (hv0 : 0 < v)
    (hv : v < 4) :
    segPt (lastV W) (tstar P k W) v ≠ segPt (pathPos P f) (pathPos P (f + 1)) σ := by
  intro hc
  have hek := inv_e_lt_k hW hI
  have hlen := h.lt_len
  have hs := sym2_of_segPt (adj_tstar hW) (pathPos_adjacent P (by omega)) hv0 hv hσ hc
  have hmid := segPt_two_of_sym2 hs
  rw [segPt_tstar_two hW] at hmid
  have hcp : h.cut.core.pt (4 * (f - i)) = ((glueMid P k).1, 4 * lastV W 1) := by
    rw [cut_core_pt h (u := 4 * (f - i)) (by omega),
      show 4 * i + 2 + 4 * (f - i) = 4 * f + 2 by omega,
      Ppt_seg P (n := f) (σ := 2) (by omega) (by norm_num), ← hmid]
  have hu : 4 * (f - i) ≤ h.cut.m := by rw [cut_m h]; omega
  have := cut_col_X1_eq h hu (by rw [hcp]) (by rw [hcp]; exact hW.term_y)
  rw [cut_m h] at this
  omega

/-- An interior point of the terminal half segment is on no bond of `W`. -/
theorem T_not_W {g : ℕ} (hg : g + 1 < W.vertices.length) {σ v : ℕ} (hσ : σ ≤ 4) (hv0 : 0 < v)
    (hv : v < 4) :
    segPt (lastV W) (tstar P k W) v ≠ segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ := by
  intro hc
  have hs := sym2_of_segPt (adj_tstar hW) (W.adjacent_vertexAt hg) hv0 hv hσ hc
  have hN : g + 2 = W.vertices.length := by
    rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := W.vertexAt_inj (by omega) (by omega) h1
      omega
    · have := W.vertexAt_inj (by omega) hg h1
      omega
  have hmid := segPt_two_of_sym2 hs
  rw [segPt_tstar_two hW] at hmid
  rcases lt_or_eq_of_le hW.term_y with hlt | heq
  · -- above glue `k`: the final bond crosses the open north tail of `c`
    apply (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) (σ := 2)
      (by norm_num)).2
    rw [← hmid]
    exact (onRay1_iff h _).mpr ⟨by rw [cut_X1 h], by rw [cut_y1 h]; exact hlt⟩
  · -- at glue `k`: the final bond is `{P_k, P_{k+1}}`
    have hk : segPt (W.vertexAt g) (W.vertexAt (g + 1)) 2 =
        segPt (pathPos P k) (pathPos P (k + 1)) 2 := by
      rw [← hmid, segPt_two, ← heq]
      rfl
    exact hW.last_ne g hN (sym2_of_segPt (W.adjacent_vertexAt hg)
      (pathPos_adjacent P h.lt_len) (by norm_num) (by norm_num) (by norm_num) hk)

theorem cross_AB {u v : ℕ} (hu : u ≤ auxM1 i e) (hv : v ≤ 4 * (W.vertices.length - 1 - b))
    (hc : Ppt P (4 * i + 2 + u) = Wpt W (4 * b + v)) : u = auxM1 i e ∧ v = 0 := by
  have hm1 := m1_eq hW hI
  have hek := inv_e_lt_k hW hI
  have hlen := h.lt_len
  have hb := hI.lt_b
  have hab := hI.lt_ab
  obtain ⟨eP, hP⟩ := Ppt_pt P (t := 4 * i + 2 + u) (by omega)
  have eW := mw_pt W (t := 4 * b + v) (by omega)
  unfold Wpt at hc
  rw [eP, eW] at hc
  rcases seg_meet (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (fun h0 => pathPos_adjacent P (hP h0)) (fun h0 => W.adjacent_vertexAt (by omega)) hc with
    ⟨h0, h0', hfg⟩ | ⟨h0, h0', hfg, -⟩
  · -- two lattice points: `P_f = W_g`
    have hf1 : i + 1 ≤ (4 * i + 2 + u) / 4 := by omega
    by_cases hfe : (4 * i + 2 + u) / 4 < e
    · exact absurd hfg.symm (hI.min _ (by omega) (by omega) _ hf1 hfe)
    · have hfe' : (4 * i + 2 + u) / 4 = e := by omega
      rw [hfe', ← hI.at_b] at hfg
      have := W.vertexAt_inj (by omega) hb hfg.symm
      omega
  · -- two interior points: `P_f ∈ {W_g, W_{g+1}}` with `i ≤ f < e`
    exfalso
    have hf : (4 * i + 2 + u) / 4 < e := by omega
    by_cases hfi : (4 * i + 2 + u) / 4 = i
    · rw [hfi] at hfg
      rcases hfg with hfg | hfg
      · exact hW.not_i _ (by omega) hfg.symm
      · exact hW.not_i _ (by omega) hfg.symm
    · have hf1 : i + 1 ≤ (4 * i + 2 + u) / 4 := by omega
      rcases hfg with hfg | hfg
      · exact hI.min _ (by omega) (by omega) _ hf1 hf hfg.symm
      · exact hI.min _ (by omega) (by omega) _ hf1 hf hfg.symm

theorem cross_AT {u v : ℕ} (hu : u ≤ auxM1 i e) (hv : v ≤ 2)
    (hc : Ppt P (4 * i + 2 + u) = segPt (lastV W) (tstar P k W) v) :
    u = auxM1 i e ∧ v = 0 ∧ b = W.vertices.length - 1 := by
  have hm1 := m1_eq hW hI
  have hek := inv_e_lt_k hW hI
  have hlen := h.lt_len
  have hb := hI.lt_b
  have hab := hI.lt_ab
  obtain ⟨eP, hP⟩ := Ppt_pt P (t := 4 * i + 2 + u) (by omega)
  rw [eP] at hc
  rcases seg_meet (Nat.mod_lt _ (by norm_num)) (by omega : v < 4)
      (fun h0 => pathPos_adjacent P (hP h0)) (fun _ => adj_tstar hW) hc with
    ⟨h0, h0', hfg⟩ | ⟨h0, h0', -, -⟩
  · have hf1 : i + 1 ≤ (4 * i + 2 + u) / 4 := by omega
    have hN : W.vertexAt (W.vertices.length - 1) = pathPos P ((4 * i + 2 + u) / 4) := hfg.symm
    by_cases hfe : (4 * i + 2 + u) / 4 < e
    · exact absurd hN (hI.min _ (by omega) (by omega) _ hf1 hfe)
    · have hfe' : (4 * i + 2 + u) / 4 = e := by omega
      rw [hfe', ← hI.at_b] at hN
      have := W.vertexAt_inj (by omega) hb hN
      omega
  · exfalso
    exact T_not_A hW hI (f := (4 * i + 2 + u) / 4) (by omega) (by omega)
      (Nat.mod_lt _ (by norm_num)).le (Nat.pos_of_ne_zero h0') (by omega) hc.symm

theorem cross_BT {u v : ℕ} (hu : u ≤ 4 * (W.vertices.length - 1 - b)) (hv : v ≤ 2)
    (hc : Wpt W (4 * b + u) = segPt (lastV W) (tstar P k W) v) :
    v = 0 ∧ 4 * b + u = 4 * (W.vertices.length - 1) := by
  have hb := hI.lt_b
  have h2 := inv_len hW hI
  by_cases hv0 : v = 0
  · subst hv0
    rw [segPt_zero, ← Wpt_N hW hI] at hc
    exact ⟨rfl, mw_inj W (by omega) le_rfl hc⟩
  · exfalso
    obtain ⟨g, σ, hg, hσ, -, eg⟩ := mw_bond W h2 (t := 4 * b + u) (by omega)
    unfold Wpt at hc
    rw [eg] at hc
    exact T_not_W hW hI hg hσ (Nat.pos_of_ne_zero hv0) (by omega) hc.symm

end Cross

/-! ### `s` is a two-ended cut -/

section Build

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)
include hW hI

theorem auxF_step {u : ℕ} (hu : u < auxM2 i e b W + 2) :
    UnitStep (auxF P i k e b W u) (auxF P i k e b W (u + 1)) := by
  have hm1 := m1_eq hW hI
  have hek := inv_e_lt_k hW hI
  have hlen := h.lt_len
  have hb := hI.lt_b
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  by_cases h1 : u + 1 ≤ auxM1 i e
  · rw [auxF_A hW hI (u := u) (by omega), auxF_A hW hI (u := u + 1) h1,
      show 4 * i + 2 + (u + 1) = 4 * i + 2 + u + 1 by omega]
    exact mw_step _ (by rw [positionPath_length]; omega)
  · by_cases h2 : u + 1 ≤ auxM2 i e b W
    · rw [auxF_B hW hI (u := u) (by omega) (by omega), auxF_B hW hI (u := u + 1) (by omega) h2,
        show 4 * b + (u + 1 - auxM1 i e) = 4 * b + (u - auxM1 i e) + 1 by omega]
      exact mw_step _ (by omega)
    · rw [auxF_T hW hI (u := u) (by omega), auxF_T hW hI (u := u + 1) (by omega),
        show u + 1 - auxM2 i e b W = u - auxM2 i e b W + 1 by omega]
      exact segPt_unitStep (adj_tstar hW) _

theorem auxF_inj {u u' : ℕ} (hu : u ≤ auxM2 i e b W + 2) (hu' : u' ≤ auxM2 i e b W + 2)
    (hc : auxF P i k e b W u = auxF P i k e b W u') : u = u' := by
  have hm1 := m1_eq hW hI
  have hek := inv_e_lt_k hW hI
  have hlen := h.lt_len
  have hb := hI.lt_b
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have regions : ∀ x, x ≤ auxM2 i e b W + 2 →
      x ≤ auxM1 i e ∨ (auxM1 i e ≤ x ∧ x ≤ auxM2 i e b W) ∨ auxM2 i e b W ≤ x := by
    intro x _; omega
  have AA : ∀ x y, x ≤ auxM1 i e → y ≤ auxM1 i e →
      auxF P i k e b W x = auxF P i k e b W y → x = y := by
    intro x y hx hy hxy
    rw [auxF_A hW hI hx, auxF_A hW hI hy] at hxy
    have := Ppt_inj P (by omega) (by omega) hxy
    omega
  have BB : ∀ x y, auxM1 i e ≤ x → x ≤ auxM2 i e b W → auxM1 i e ≤ y → y ≤ auxM2 i e b W →
      auxF P i k e b W x = auxF P i k e b W y → x = y := by
    intro x y hx1 hx2 hy1 hy2 hxy
    rw [auxF_B hW hI hx1 hx2, auxF_B hW hI hy1 hy2] at hxy
    have := mw_inj W (by omega) (by omega) hxy
    omega
  have TT : ∀ x y, auxM2 i e b W ≤ x → x ≤ auxM2 i e b W + 2 → auxM2 i e b W ≤ y →
      y ≤ auxM2 i e b W + 2 → auxF P i k e b W x = auxF P i k e b W y → x = y := by
    intro x y hx1 hx2 hy1 hy2 hxy
    rw [auxF_T hW hI hx1, auxF_T hW hI hy1] at hxy
    have := segPt_index_inj (adj_tstar hW) hxy
    omega
  have AB : ∀ x y, x ≤ auxM1 i e → auxM1 i e ≤ y → y ≤ auxM2 i e b W →
      auxF P i k e b W x = auxF P i k e b W y → x = y := by
    intro x y hx hy1 hy2 hxy
    rw [auxF_A hW hI hx, auxF_B hW hI hy1 hy2] at hxy
    have := cross_AB hW hI hx (by omega) hxy
    omega
  have AT : ∀ x y, x ≤ auxM1 i e → auxM2 i e b W ≤ y → y ≤ auxM2 i e b W + 2 →
      auxF P i k e b W x = auxF P i k e b W y → x = y := by
    intro x y hx hy1 hy2 hxy
    rw [auxF_A hW hI hx, auxF_T hW hI hy1] at hxy
    have := cross_AT hW hI hx (by omega) hxy
    omega
  have BT : ∀ x y, auxM1 i e ≤ x → x ≤ auxM2 i e b W → auxM2 i e b W ≤ y →
      y ≤ auxM2 i e b W + 2 → auxF P i k e b W x = auxF P i k e b W y → x = y := by
    intro x y hx1 hx2 hy1 hy2 hxy
    rw [auxF_B hW hI hx1 hx2, auxF_T hW hI hy1] at hxy
    have := cross_BT hW hI (by omega) (by omega) hxy
    omega
  rcases regions u hu with r | r | r <;> rcases regions u' hu' with r' | r' | r'
  · exact AA _ _ r r' hc
  · exact AB _ _ r r'.1 r'.2 hc
  · exact AT _ _ r r' hu' hc
  · exact (AB _ _ r' r.1 r.2 hc.symm).symm
  · exact BB _ _ r.1 r.2 r'.1 r'.2 hc
  · exact BT _ _ r.1 r.2 r' hu' hc
  · exact (AT _ _ r' r hu hc.symm).symm
  · exact (BT _ _ r'.1 r'.2 r hu hc.symm).symm
  · exact TT _ _ r hu r' hu' hc

theorem auxF_zero : auxF P i k e b W 0 = h.cut.core.pt 0 := by
  rw [auxF_A hW hI (u := 0) (Nat.zero_le _), cut_core_pt h (u := 0) (Nat.zero_le _)]

/-- A point of `E[W_{b..N}]` is a micro point `σ ≤ 4` of a bond of `W`. -/
theorem auxF_B_bond {u : ℕ} (h1 : auxM1 i e ≤ u) (h2 : u ≤ auxM2 i e b W) :
    ∃ g σ, g + 1 < W.vertices.length ∧ σ ≤ 4 ∧
      auxF P i k e b W u = segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ := by
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  obtain ⟨g, σ, hg, hσ, -, eg⟩ := mw_bond W (inv_len hW hI) (t := 4 * b + (u - auxM1 i e))
    (by omega)
  exact ⟨g, σ, hg, hσ, by rw [auxF_B hW hI h1 h2]; exact eg⟩

theorem auxF_start_clear {u : ℕ} (hu : u ≤ auxM2 i e b W + 2)
    (hx : (auxF P i k e b W u).1 = (auxF P i k e b W 0).1) :
    (auxF P i k e b W 0).2 ≤ (auxF P i k e b W u).2 := by
  have hm1 := m1_le hW hI
  have hle := m12 hW hI (b := b)
  rw [auxF_zero hW hI] at hx ⊢
  rcases (show u ≤ auxM1 i e ∨ (auxM1 i e ≤ u ∧ u ≤ auxM2 i e b W) ∨ auxM2 i e b W ≤ u by omega)
    with r | r | r
  · rw [auxF_A hW hI r, ← cut_core_pt h (u := u) (by omega)] at hx ⊢
    exact cut_col_X0 h (by rw [cut_m h]; omega) hx
  · obtain ⟨g, σ, hg, hσ, eg⟩ := auxF_B_bond hW hI r.1 r.2
    rw [eg] at hx ⊢
    by_contra hlt
    exact (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) hσ).1
      ((onRay0_iff h _).mpr ⟨hx, not_le.mp hlt⟩)
  · rw [auxF_T hW hI r, segPt_tstar, cut_pt0 h] at hx ⊢
    simp only at hx ⊢
    have hY := hW.term_y
    have hc0 := cut_col_X1 h (u := 0) (Nat.zero_le _)
    rw [cut_pt0 h] at hc0
    simp only at hc0
    rcases tδ_cases hW with ⟨hd, hX⟩ | ⟨hd, hX⟩ <;> rw [hd] at hx <;>
      have := hc0 (by omega) <;> omega

theorem auxF_end_clear {u : ℕ} (hu : u ≤ auxM2 i e b W + 2)
    (hx : (auxF P i k e b W u).1 = (auxF P i k e b W (auxM2 i e b W + 2)).1) :
    (auxF P i k e b W u).2 ≤ (auxF P i k e b W (auxM2 i e b W + 2)).2 := by
  have hm1 := m1_le hW hI
  have hle := m12 hW hI (b := b)
  rw [auxF_T hW hI (u := auxM2 i e b W + 2) (by omega),
    show auxM2 i e b W + 2 - auxM2 i e b W = 2 by omega, segPt_tstar_two hW] at hx ⊢
  simp only at hx ⊢
  have hY := hW.term_y
  rcases (show u ≤ auxM1 i e ∨ (auxM1 i e ≤ u ∧ u ≤ auxM2 i e b W) ∨ auxM2 i e b W ≤ u by omega)
    with r | r | r
  · rw [auxF_A hW hI r, ← cut_core_pt h (u := u) (by omega)] at hx ⊢
    have := cut_col_X1 h (u := u) (by rw [cut_m h]; omega) hx
    omega
  · obtain ⟨g, σ, hg, hσ, eg⟩ := auxF_B_bond hW hI r.1 r.2
    rw [eg] at hx ⊢
    by_contra hlt
    exact (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) hσ).2
      ((onRay1_iff h _).mpr ⟨by rw [cut_X1 h]; exact hx, by rw [cut_y1 h]; omega⟩)
  · simp only [auxF_T hW hI r, segPt_tstar, le_refl]

/-- **Row 29 — the auxiliary cut `s`** (mrw. 1189–1191) as a `TwoEndedCut`: south start tail
`l^i`, core `J ∪ E[P_{i+1..e}] ∪ E[W_{b..N}] ∪ [W_N, l^k(z)]`, north end tail `l^k_z`. -/
def auxCut : TwoEndedCut where
  core := ofPoints (auxF P i k e b W) (auxM2 i e b W + 2) (fun _ hu => auxF_step hW hI hu)
    (fun _ _ hu hu' hc => auxF_inj hW hI hu hu' hc)
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro u hu hx
    rw [ofPoints_len] at hu
    rw [ofPoints_pt _ _ _ _ hu, ofPoints_pt _ _ _ _ (Nat.zero_le _)] at hx ⊢
    have := auxF_start_clear hW hI hu hx
    show -1 * _ ≤ (0 : ℤ)
    omega
  end_clear := by
    intro u hu hx
    rw [ofPoints_len] at hu hx ⊢
    rw [ofPoints_pt _ _ _ _ hu, ofPoints_pt _ _ _ _ le_rfl] at hx ⊢
    have := auxF_end_clear hW hI hu hx
    show 1 * _ ≤ (0 : ℤ)
    omega
  nondegenerate := fun _ => by decide

theorem auxCut_m : (auxCut hW hI).m = auxM2 i e b W + 2 :=
  ofPoints_len (auxF P i k e b W) (auxM2 i e b W + 2) (fun _ hu => auxF_step hW hI hu)
      (fun _ _ hu hu' hc => auxF_inj hW hI hu hu' hc)

theorem auxCut_d0_coeff : (auxCut hW hI).d0.coefficient = -1 := rfl
theorem auxCut_d1_coeff : (auxCut hW hI).d1.coefficient = 1 := rfl

theorem auxCut_pt {u : ℕ} (hu : u ≤ auxM2 i e b W + 2) :
    (auxCut hW hI).core.pt u = auxF P i k e b W u :=
  ofPoints_pt (auxF P i k e b W) (auxM2 i e b W + 2) (fun _ hu => auxF_step hW hI hu)
      (fun _ _ hu hu' hc => auxF_inj hW hI hu hu' hc) hu

theorem auxCut_cutPt_nat {u : ℕ} (hu : u ≤ auxM2 i e b W + 2) :
    (auxCut hW hI).cutPt (u : ℤ) = auxF P i k e b W u := by
  rw [TwoEndedCut.cutPt_nat (κ := auxCut hW hI) (x := u) (by rw [auxCut_m]; exact hu),
    auxCut_pt hW hI hu]

/-- On the common arc (`l^i`, `J`, `E[P_{i+1..e}]`) `s` and `c` have the same points. -/
theorem auxCut_low {K : ℤ} (hK : K ≤ auxM1 i e) : (auxCut hW hI).cutPt K = h.cut.cutPt K := by
  have hm1 := m1_le hW hI
  have hle := m12 hW hI (b := b)
  by_cases h0 : K ≤ 0
  · rw [TwoEndedCut.cutPt_ray0 (auxCut hW hI) h0, TwoEndedCut.cutPt_ray0 h.cut h0]
    have e0 : (auxCut hW hI).core.pt 0 = h.cut.core.pt 0 := by
      rw [auxCut_pt hW hI (Nat.zero_le _), auxF_zero hW hI]
    simp only [TwoEndedCut.X0, TwoEndedCut.y0, e0, cut_d0_coeff h, auxCut_d0_coeff hW hI]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_A hW hI (u := n) (by omega),
      cut_cutPt_nat h (u := n) (by omega)]

theorem auxCut_X1 : (auxCut hW hI).X1 = (glueMid P k).1 := by
  show ((auxCut hW hI).core.pt (auxCut hW hI).m).1 = _
  rw [auxCut_m, auxCut_pt hW hI le_rfl, auxF_T hW hI (u := auxM2 i e b W + 2) (by omega),
    show auxM2 i e b W + 2 - auxM2 i e b W = 2 by omega, segPt_tstar_two hW]

theorem auxCut_y1 : (auxCut hW hI).y1 = 4 * lastV W 1 := by
  show ((auxCut hW hI).core.pt (auxCut hW hI).m).2 = _
  rw [auxCut_m, auxCut_pt hW hI le_rfl, auxF_T hW hI (u := auxM2 i e b W + 2) (by omega),
    show auxM2 i e b W + 2 - auxM2 i e b W = 2 by omega, segPt_tstar_two hW]

theorem auxCut_X0 : (auxCut hW hI).X0 = h.cut.X0 := by
  show ((auxCut hW hI).core.pt 0).1 = (h.cut.core.pt 0).1
  rw [auxCut_pt hW hI (Nat.zero_le _), auxF_zero hW hI]

/-- The north tail of `s` runs along the north tail of `c`. -/
theorem auxCut_high {K : ℤ} (hK : ((auxM2 i e b W + 2 : ℕ) : ℤ) ≤ K) :
    (auxCut hW hI).cutPt K = h.cut.cutPt
      (h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (auxM2 i e b W + 2 : ℕ))) := by
  have hY := hW.term_y
  rw [TwoEndedCut.cutPt_ray1 (auxCut hW hI) (k := K) (by rw [auxCut_m]; exact hK),
    cut_high h (by omega), auxCut_X1 hW hI, auxCut_y1 hW hI, cut_X1 h, cut_y1 h, auxCut_m,
    auxCut_d1_coeff hW hI]
  exact pt_eq rfl (by ring)

/-! ### Nesting: `s` lies in the closed right side of `c` -/

theorem auxCut_inClosedRight : h.cut.CurveInClosedRight (auxCut hW hI) := by
  have hm1 := m1_le hW hI
  have hm1' := m1_ge hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  rintro E ⟨K, hK⟩
  by_cases r1 : K + 1 ≤ auxM1 i e
  · rw [auxCut_low hW hI (K := K) (by omega), auxCut_low hW hI (K := K + 1) r1] at hK
    exact Or.inl ⟨K, hK⟩
  by_cases r2 : K + 1 ≤ auxM2 i e b W
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      auxCut_cutPt_nat hW hI (u := n) (by omega), auxCut_cutPt_nat hW hI (u := n + 1) (by omega),
      auxF_B hW hI (u := n) (by omega) (by omega), auxF_B hW hI (u := n + 1) (by omega) (by omega),
      show 4 * b + (n + 1 - auxM1 i e) = 4 * b + (n - auxM1 i e) + 1 by omega] at hK
    obtain ⟨e1, e2⟩ := mw_step_seg W (t := 4 * b + (n - auxM1 i e)) (by omega)
    unfold Wpt at hK
    rw [e1, e2] at hK
    exact hW.bond_right _ (by omega) _ (Nat.mod_lt _ (by norm_num)) E hK
  by_cases r3 : K + 1 ≤ auxM2 i e b W + 2
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      auxCut_cutPt_nat hW hI (u := n) (by omega), auxCut_cutPt_nat hW hI (u := n + 1) (by omega),
      auxF_T hW hI (u := n) (by omega), auxF_T hW hI (u := n + 1) (by omega),
      show n + 1 - auxM2 i e b W = n - auxM2 i e b W + 1 by omega] at hK
    exact hW.term_right _ (by omega) E hK
  · rw [auxCut_high hW hI (K := K) (by omega), auxCut_high hW hI (K := K + 1) (by omega),
      show h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K + 1 - (auxM2 i e b W + 2 : ℕ)) =
        h.cut.m + (4 * lastV W 1 - (glueMid P k).2) + (K - (auxM2 i e b W + 2 : ℕ)) + 1 by
        ring] at hK
    exact Or.inl ⟨_, hK⟩

end Build

/-! ### The contradiction -/

section Final

/-- Some column lies strictly west of the first `n + 1` values of `F`. -/
theorem exists_west (F : ℕ → Point) : ∀ n : ℕ, ∃ x : ℤ, ∀ t ≤ n, x < (F t).1
  | 0 => ⟨(F 0).1 - 1, fun t ht => by rw [Nat.le_zero.mp ht]; omega⟩
  | n + 1 => by
    obtain ⟨x, hx⟩ := exists_west F n
    refine ⟨min x ((F (n + 1)).1 - 1), fun t ht => ?_⟩
    rcases Nat.lt_or_ge t (n + 1) with h | h
    · have := hx t (by omega); omega
    · obtain rfl : t = n + 1 := by omega
      omega

variable (hW : ContactWalk h W) (hI : Inversion P i k W a b d e)
include hW hI

/-- **P3 §5 (5.3)**: `4·P_d` (on `c`, off `s`) is strictly left of `s` (G1.11 with the
far-west cell, G1.7). -/
theorem Pd_strictLeft : (auxCut hW hI).StrictLeft (scale4Position (pathPos P d)) := by
  have hm1 := m1_eq hW hI
  have hm1' := m1_le hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  have hab := hI.lt_ab
  have hed := hI.lt_ed
  have hdk := hI.le_dk
  have hle := hI.le_e
  have hlen := h.lt_len
  -- the far-west cell, left for both cuts (G1.7)
  obtain ⟨x1, hx1⟩ := exists_west (MicroPath.pt h.cut.core) h.cut.m
  obtain ⟨x2, hx2⟩ := exists_west (MicroPath.pt (auxCut hW hI).core) (auxCut hW hI).m
  have hwk : h.cut.LeftCell (min x1 x2, 0) :=
    ((h.cut.g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_left _ _) (hx1 t ht)
  have hws : (auxCut hW hI).LeftCell (min x1 x2, 0) :=
    (((auxCut hW hI).g1_7).2.2.2.2.2.2.2 ⟨rfl, rfl⟩).1 _ fun t ht =>
      lt_of_le_of_lt (min_le_right _ _) (hx2 t ht)
  have nest := h.cut.g1_11 (auxCut hW hI)
    (fun hc => by rw [cut_d0 h, cut_d1 h] at hc; cases hc)
    (fun hc => by change AxisSign.negative = AxisSign.positive at hc; cases hc)
    (auxCut_inClosedRight hW hI) _ hwk hws
  apply nest.2.2.2.2
  · -- `4·P_d` is on `c`
    have := h.onCut_segPt (n := d) (t := 0) (by omega) hdk (by norm_num)
      (fun hd => by omega) (fun _ => by norm_num)
    rwa [segPt_zero] at this
  · -- `4·P_d` is not on `s`
    intro hon
    rcases ((auxCut hW hI).onCut_iff _).mp hon with ⟨u, hu, hpu⟩ | ⟨n, -, hn⟩ | ⟨n, -, hn⟩
    · rw [auxCut_m] at hu
      rw [auxCut_pt hW hI hu] at hpu
      rcases (show u ≤ auxM1 i e ∨ (auxM1 i e ≤ u ∧ u ≤ auxM2 i e b W) ∨ auxM2 i e b W ≤ u by
        omega) with r | r | r
      · rw [auxF_A hW hI r, ← Ppt_vertex P (n := d) (by omega)] at hpu
        have := Ppt_inj P (by omega) (by omega) hpu
        omega
      · rw [auxF_B hW hI r.1 r.2, ← hI.at_a] at hpu
        unfold Wpt at hpu
        rw [← mw_vertex W (n := a) (by omega)] at hpu
        have := mw_inj W (by omega) (by omega) hpu
        omega
      · rw [auxF_T hW hI r, segPt_tstar] at hpu
        simp only [scale4Position, Prod.mk.injEq] at hpu
        have hu0 : u - auxM2 i e b W = 0 := by
          rcases tδ_cases hW with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] at hpu <;> omega
        rw [hu0] at hpu
        simp only [Nat.cast_zero, zero_mul, add_zero] at hpu
        have heq : lastV W = W.vertexAt a := by
          rw [hI.at_a]; exact position2_ext (by omega) (by omega)
        have := W.vertexAt_inj (by omega) (by omega) heq
        omega
    · have h1 := congrArg Prod.fst hn
      simp only [TwoEndedCut.ray0Pt, scale4Position] at h1
      rw [auxCut_X0 hW hI, cut_X0 h] at h1
      omega
    · have h1 := congrArg Prod.fst hn
      simp only [TwoEndedCut.ray1Pt, scale4Position] at h1
      rw [auxCut_X1 hW hI] at h1
      rcases tδ_cases hW with ⟨-, hX⟩ | ⟨-, hX⟩ <;> omega

/-- **Row 29 core (P3 §6).**  An inversion with minimal `e` is impossible. -/
theorem inversion_false : False := by
  have hm1 := m1_eq hW hI
  have hm1' := m1_le hW hI
  have hm1g := m1_ge hW hI
  have hm2 : auxM2 i e b W = auxM1 i e + 4 * (W.vertices.length - 1 - b) := rfl
  have hb := hI.lt_b
  have hab := hI.lt_ab
  have hlen := h.lt_len
  have h2 := inv_len hW hI
  have hY := hW.term_y
  -- the micro walk of `W_{0..a}` runs from `4·P_{i+1}` (on `s`) to `4·P_d` (strictly left)
  have hstep : ∀ t < 4 * a, UnitStep (Wpt W t) (Wpt W (t + 1)) := fun t ht => mw_step W (by omega)
  have hβ0 : (auxCut hW hI).OnCut (Wpt W 0) := by
    refine ⟨((2 : ℕ) : ℤ), ?_⟩
    rw [auxCut_cutPt_nat hW hI (u := 2) (by omega), auxF_A hW hI (u := 2) (by omega)]
    have e0 := mw_vertex W (n := 0) (by omega)
    rw [Nat.mul_zero] at e0
    unfold Wpt
    rw [e0, show 4 * i + 2 + 2 = 4 * (i + 1) by ring, Ppt_vertex P (n := i + 1) (by omega),
      hW.head]
  have hβa : (auxCut hW hI).StrictLeft (Wpt W (4 * a)) := by
    unfold Wpt
    rw [mw_vertex W (n := a) (by omega), hI.at_a]
    exact Pd_strictLeft hW hI
  obtain ⟨τ, hτ, hτon, -, hafter, hnotcut⟩ := (auxCut hW hI).g1_14 (Wpt W) (4 * a) hstep hβ0 hβa
  -- the departing step is a route step: a `RightEdge` of `c`
  obtain ⟨E, hE⟩ := UnitEdge.exists_traverses (hstep τ hτ)
  obtain ⟨e1, e2⟩ := mw_step_seg W (t := τ) (by omega)
  have hER : h.cut.RightEdge E := by
    have hE' : E.Traverses (segPt (W.vertexAt (τ / 4)) (W.vertexAt (τ / 4 + 1)) (τ % 4))
        (segPt (W.vertexAt (τ / 4)) (W.vertexAt (τ / 4 + 1)) (τ % 4 + 1)) := by
      unfold Wpt at hE; rw [e1, e2] at hE; exact hE
    exact hW.bond_right _ (by omega) _ (Nat.mod_lt _ (by norm_num)) E hE'
  have hEs : ¬(auxCut hW hI).isCutEdge E := hnotcut E hE
  -- its flanks are `s`-left
  have hq := hafter (τ + 1) (by omega) (by omega)
  have hfl := (auxCut hW hI).flank_parity_of_offcut hE hq.1
  have hsLo : (auxCut hW hI).LeftCell E.flankLo := by
    unfold TwoEndedCut.LeftCell; rw [hfl.1]; exact hq.2
  -- where is the last contact `x = W(τ)` on `s`?
  obtain ⟨K, hK⟩ := hτon
  by_cases r1 : K + 1 ≤ auxM1 i e
  · -- common arc of `c` and `s` (G1.12): the departing step would have `c`-left flanks
    have l0 := auxCut_low hW hI (K := K - 1) (by omega)
    have l1 := auxCut_low hW hI (K := K) (by omega)
    have l2 := auxCut_low hW hI (K := K + 1) r1
    have st1 : (auxCut hW hI).IsCutStep ((auxCut hW hI).cutPt (K - 1)) ((auxCut hW hI).cutPt K) :=
      ⟨K - 1, rfl, by rw [sub_add_cancel]⟩
    have st2 : (auxCut hW hI).IsCutStep ((auxCut hW hI).cutPt K) ((auxCut hW hI).cutPt (K + 1)) :=
      ⟨K, rfl, rfl⟩
    have ct1 : h.cut.IsCutStep ((auxCut hW hI).cutPt (K - 1)) ((auxCut hW hI).cutPt K) := by
      rw [l0, l1]; exact ⟨K - 1, rfl, by rw [sub_add_cancel]⟩
    have ct2 : h.cut.IsCutStep ((auxCut hW hI).cutPt K) ((auxCut hW hI).cutPt (K + 1)) := by
      rw [l1, l2]; exact ⟨K, rfl, rfl⟩
    have hEx : E.base = (auxCut hW hI).cutPt K ∨ E.tip = (auxCut hW hI).cutPt K := by
      rw [hK]
      rcases hE with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    have hEc : ¬h.cut.isCutEdge E := by
      intro hc
      have hEx' := hEx
      rw [l1] at hEx'
      rcases h.cut.cutEdge_at hEx' hc with ht | ht
      · rw [← l0, ← l1] at ht
        exact hEs ⟨K - 1, by rw [sub_add_cancel]; exact ht⟩
      · rw [← l1, ← l2] at ht
        exact hEs ⟨K, ht⟩
    have g12 := (h.cut.g1_12 (auxCut hW hI) ct1 ct2 st1 st2).2.2 E hEx hEc hEs
    have hcLo : h.cut.LeftCell E.flankLo := g12.1.1.mpr hsLo
    rcases hER with hc | ⟨hr, -⟩
    · exact hEc hc
    · exact TwoEndedCut.zmod2_not_self_add_one _ (hcLo.symm.trans hr)
  · by_cases r2 : K ≤ auxM2 i e b W
    · -- `x ∈ E[W_{b..N}]`: excluded by simplicity of `W`
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
      rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_B hW hI (u := n) (by omega) (by omega)]
        at hK
      unfold Wpt at hK
      have := mw_inj W (by omega) (by omega) hK
      omega
    · by_cases r3 : K ≤ auxM2 i e b W + 2
      · -- `x` in the open terminal half segment: its bond would contain `W_N`
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, K = n := ⟨K.toNat, by omega⟩
        rw [auxCut_cutPt_nat hW hI (u := n) (by omega), auxF_T hW hI (u := n) (by omega)] at hK
        unfold Wpt at hK
        rw [e1] at hK
        rcases seg_meet (by omega : n - auxM2 i e b W < 4) (Nat.mod_lt τ (by norm_num))
            (fun _ => adj_tstar hW) (fun _ => W.adjacent_vertexAt (by omega)) hK with
          ⟨h0, -, -⟩ | ⟨-, -, ht, -⟩
        · omega
        · rcases ht with ht | ht
          · have := W.vertexAt_inj (by omega) (by omega) ht
            omega
          · have := W.vertexAt_inj (by omega) (by omega) ht
            omega
      · -- `x` on the north tail of `s`, i.e. on the open north tail of `c`
        rw [auxCut_high hW hI (K := K) (by omega)] at hK
        obtain ⟨g, σ, hg, hσ, -, eg⟩ := mw_bond W h2 (t := τ) (by omega)
        unfold Wpt at hK
        rw [eg] at hK
        apply (bond_avoids_rays h (W.adjacent_vertexAt hg) (hW.bond_right g hg) hσ).2
        rw [← hK, cut_high h (by omega)]
        exact (onRay1_iff h _).mpr ⟨rfl, by show h.cut.y1 < h.cut.y1 + _; omega⟩

end Final

end Aux

end Route
end MRW20
end Tile
