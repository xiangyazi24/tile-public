/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RouteRegionReturn
import Tile.MRW20.Workspace

/-!
# Row 33 (Claim 3.13): an excursion right of the route cut is impossible

`excursion_false`: if the moved-back curve `d − P_iP_j` leaves the route vertex `r_b = bv_c`
(`j+1 ≤ c ≤ k`) to the strict right of the route cut `ρ`, then `q*` is not `≻_H`-maximal.

Follow the moved-back curve `Bpt (4c + t)` until its first contact with `ρ` (G1.13).  Its end
`Bpt (4k+2) = l^k(0) + P_jP_i` is never strictly right of `ρ` (Claim 3.4 and G1.11), so the
contact happens at some `s ≤ 4k+2`.  Classified on `ρ`:
* the south ray `l^i`: excluded by the visibility of glue `j`;
* a relative-interior point of a bond of `ρ`: the previous micro point is on the same bond,
  hence on `ρ`, unless it is the far side of the terminal half segment;
* a route vertex `r_g = bv_{c'}`: a return to a later or earlier route point
  (`fwd_return_false`, `bwd_return_false`);
* the north tail above the terminal height: a strictly higher stop (`stop_false`);
* the terminal point `l^k_z(0)` from the far side: the moved-back bond is the terminal bond
  `tstar → r̂_last`, a return to `r̂_last` (or to the DEG vertex `tstar`).
A moved-back vertex strictly right of `ρ` that lies on `q*` is the DEG vertex `tstar`, which is
handled as a return too.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

section Excursion

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem bv_j (h : IsShield S P i j k) : bv P i j j = pathPos P i := by
  funext c; simp only [bv, Position.translate, backShift, Pi.add_apply, Pi.sub_apply]; ring

theorem Bpt_shieldBase (h : IsShield S P i j k) : Bpt P i j (4 * k + 2) = shieldBase P i j k := by
  unfold Bpt bsh shieldBase
  rw [Ppt_seg P h.lt_len (by norm_num), segPt_two]
  simp only [glueMid, scale4Position, backShift, Pi.sub_apply, Prod.mk_add_mk]

/-- `l^k(0) + P_jP_i` is not strictly right of the route cut (Claim 3.4, G1.11). -/
theorem not_rcStrictRight_shieldBase (h : IsShield S P i j k) :
    ¬(rho h).StrictRight (Bpt P i j (4 * k + 2)) := by
  intro hr
  have hc := (rcCut_nest (qStar_contact h)).2.2.2.1 _ hr
  rw [Bpt_shieldBase h] at hc
  have h34 := (h.claim34 0).1
  have e : shieldRayPt P i j k 0 = shieldBase P i j k := by
    unfold shieldRayPt; simp
  rw [e] at h34
  exact hc.1 (h34.mp (Or.inr hc))

/-- No micro point of `E[P] + P_jP_i` is on the open south tail of `ρ` (visibility of glue
`j`). -/
theorem not_rcOnRay0_Bpt (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1)) :
    ¬(rho h).OnRay0 (Bpt P i j s) := by
  rintro ⟨n, hn, he⟩
  have hW := qStar_contact h
  have hX : (rho h).X0 = 4 * pathPos P i 0 + 2 := by
    show (rcCut hW).X0 = _; rw [rcCut_X0 hW, cut_X0 h]
  have hY : (rho h).y0 = 4 * pathPos P i 1 := by
    show ((rcCut hW).core.pt 0).2 = _
    rw [rcCut_pt hW (Nat.zero_le _), rcF_zero hW]; exact cut_y0 h
  have hd : (rho h).d0.coefficient = -1 := rfl
  simp only [TwoEndedCut.ray0Pt, hX, hY, hd] at he
  have hlen := h.lt_len
  have hjk := h.le_jk
  obtain ⟨-, hxj, hyj⟩ := (gluePoints_east_iff P j).mp h.east_j
  obtain ⟨sb, hsb, hhit⟩ := microWalk_hits (positionPath P) (by rw [positionPath_length]; omega)
    (t := s) (by rw [positionPath_length]; exact hs)
  have e2 : MicroPath.pt (microWalk (positionPath P)) s = Bpt P i j s - bsh P i j := by
    unfold Bpt; rw [add_sub_cancel_right]; rfl
  rw [e2, ← he] at hhit
  refine h.vis_j.2 sb (pathObstacles_subset S P hsb) _ ((onOpenRay_south_iff _ _).mpr ⟨?_, ?_⟩) hhit
  · simp only [bsh, scale4Position, backShift, Pi.sub_apply, Prod.fst_sub, scale4Midpoint,
      positionPath_vertexAt P (n := j) (by omega), positionPath_vertexAt P (n := j + 1) (by omega)]
    omega
  · simp only [bsh, scale4Position, backShift, Pi.sub_apply, Prod.snd_sub, scale4Midpoint,
      positionPath_vertexAt P (n := j) (by omega), positionPath_vertexAt P (n := j + 1) (by omega)]
    omega

/-- A lattice micro point `Bpt s` has `s ≡ 0 (mod 4)`. -/
theorem Bpt_lattice (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1))
    {X : Position 2} (e : Bpt P i j s = scale4Position X) : s % 4 = 0 := by
  by_contra hne
  obtain ⟨eP, hP⟩ := Ppt_pt P hs
  have e' : segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4) = scale4Position X := by
    unfold Bpt at e; rw [eP] at e
    unfold bv; rw [segPt_translate]; exact e
  exact hne (segPt_tile (bv_adj (hP hne)) (Nat.mod_lt _ (by norm_num))
    (c := X 0) (r := X 1) e').1

/-- **Interior contact.**  If the interior micro point `Bpt s` is a relative-interior point of a
unit bond `X Y`, the previous micro point `Bpt (s − 1)` is a micro point of the same bond. -/
theorem Bpt_interior (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * (P.nodes.length - 1))
    (hs4 : s % 4 ≠ 0) {X Y : Position 2} (hXY : Adjacent X Y) {w : ℕ} (hw0 : 0 < w) (hw : w < 4)
    (e : Bpt P i j s = segPt X Y w) :
    Bpt P i j (s - 1) = segPt X Y (w - 1) ∨ Bpt P i j (s - 1) = segPt X Y (w + 1) := by
  obtain ⟨eP, hP⟩ := Ppt_pt P hs
  have hn := hP hs4
  have hB : ∀ t, t ≤ 4 → Bpt P i j (4 * (s / 4) + t) =
      segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) t := fun t ht => Bpt_seg hn ht
  have es : Bpt P i j s = segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4) := by
    rw [← hB _ (by omega)]; congr 1; omega
  have es1 : Bpt P i j (s - 1) = segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4 - 1) := by
    rw [← hB _ (by omega)]; congr 1; omega
  rw [es] at e
  have hsym := sym2_of_segPt (bv_adj hn) hXY (Nat.pos_of_ne_zero hs4) (Nat.mod_lt _ (by norm_num))
    hw.le e
  rw [es1]
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h1, h2] at e ⊢
    rw [segPt_index_inj hXY e]
  · right
    rw [h1, h2] at e ⊢
    rw [segPt_symm Y X (by omega : s % 4 ≤ 4)] at e
    have := segPt_index_inj hXY e
    rw [segPt_symm Y X (by omega : s % 4 - 1 ≤ 4)]
    congr 1; omega

/-- A moved-back vertex `bv_m` (`m ≠ j`) strictly right of `ρ` that lies on `q*` is the DEG
vertex `tstar = r_{|r̂|}`. -/
theorem fresh_or_deg (h : IsShield S P i j k) {m : ℕ} (hm : m < P.nodes.length) (hmj : m ≠ j)
    (hr : (rho h).StrictRight (scale4Position (bv P i j m))) (hq : bv P i j m ∈ qStar h) :
    ∃ hlt : (cutRoute h).length < (route h).length, bv P i j m =
        (route h)[(cutRoute h).length] := by
  have hlen := h.lt_len
  have hij := h.lt_ij
  have hjk := h.le_jk
  rw [qStar_eq_cons h] at hq
  rcases List.mem_cons.mp hq with hq | hq
  · rw [← bv_j h] at hq
    exact absurd (bv_inj hm (by omega) hq) hmj
  · obtain ⟨g, hg, hgx⟩ := List.getElem_of_mem hq
    rw [← hgx] at hr ⊢
    by_cases hgc : g < (cutRoute h).length
    · exfalso
      apply hr.1
      have := rcCut_onCut_vertex (qStar_contact h) (g := g) hgc
      rwa [show (rW h).vertexAt g = (route h)[g] from rW_vertexAt_route h hgc] at this
    · have hlt : (cutRoute h).length < (route h).length := by omega
      obtain ⟨hl, -⟩ := deg_tail h hlt
      refine ⟨hlt, ?_⟩
      have e : ∀ g' (hg' : g' < (route h).length), g' = (cutRoute h).length →
          (route h)[g'] = (route h)[(cutRoute h).length] := by
        intro g' hg' e; subst e; rfl
      exact e g hg (by omega)

/-! ### Inserted bonds of a block and the returns -/

/-- The bonds `bv_n bv_{n+1}`, `c ≤ n < c'`, of a block whose interior micro points are strictly
right of `ρ` and whose ends are on or strictly right of `ρ`, are inserted bonds. -/
theorem insBond_range (h : IsShield S P i j k) {c c' : ℕ} (hc1 : j + 1 ≤ c) (hck : c' ≤ k)
    (hR : ∀ t, 4 * c < t → t < 4 * c' → (rho h).StrictRight (Bpt P i j t))
    (hstart : (rho h).OnCut (Bpt P i j (4 * c)))
    (hend : (rho h).StrictRight (Bpt P i j (4 * c')) ∨ (rho h).OnCut (Bpt P i j (4 * c'))) :
    ∀ n, c ≤ n → n < c' → InsBond h (bv P i j n) (bv P i j (n + 1)) := by
  intro n h1 h2
  refine insBond_bv (qStar_contact h) (by omega) (by omega) ?_ ?_ ?_
  · rcases Nat.lt_or_ge c n with hlt | hge
    · exact Or.inl (hR _ (by omega) (by omega))
    · obtain rfl : n = c := by omega
      exact Or.inr hstart
  · rcases Nat.lt_or_ge (n + 1) c' with hlt | hge
    · exact Or.inl (hR _ (by omega) (by omega))
    · obtain rfl : c' = n + 1 := by omega
      rw [show 4 * n + 4 = 4 * (n + 1) by ring]; exact hend
  · intro σ hσ1 hσ3
    exact hR _ (by omega) (by omega)

theorem Bpt_route (h : IsShield S P i j k) {b c : ℕ} (hb : b < (cutRoute h).length)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hc : c < P.nodes.length) : (rho h).OnCut (Bpt P i j (4 * c)) := by
  rw [Bpt_vertex hc, ← hrb, ← rW_vertexAt_route h hb]
  exact rcCut_onCut_vertex (qStar_contact h) hb

/-- **A return of the block** at a route vertex `r_{a'} = bv_{c'}` (or at the DEG vertex). -/
theorem ret_false (h : IsShield S P i j k) {b a' c c' : ℕ} (hb : b < (cutRoute h).length)
    (ha' : a' < (route h).length) (hab : a' ≠ b) (ha'c : a' < (cutRoute h).length ∨ b < a')
    (hc1 : j + 1 ≤ c) (hcc : c < c') (hck : c' ≤ k)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hra : (route h)[a'] = bv P i j c')
    (hR : ∀ t, 4 * c < t → t < 4 * c' → (rho h).StrictRight (Bpt P i j t))
    (hend : (rho h).StrictRight (Bpt P i j (4 * c')) ∨ (rho h).OnCut (Bpt P i j (4 * c'))) :
    False := by
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  have hstart := Bpt_route h hb hrb (by omega)
  have hvR : ∀ n, c < n → n < c' → (rho h).StrictRight (scale4Position (bv P i j n)) :=
    fun n h1 h2 => by rw [← Bpt_vertex (by omega)]; exact hR _ (by omega) (by omega)
  have hz : (rho h).StrictRight (Bpt P i j (4 * c + 1)) := hR _ (by omega) (by omega)
  by_cases hall : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h
  · have hins := insBond_range h hc1 hck hR hstart hend
    have hfr : ∀ n, c < n → n < c' → bv P i j n ∉ qStar h ∧
        (rho h).StrictRight (scale4Position (bv P i j n)) := fun n h1 h2 =>
            ⟨hall n h1 h2, hvR n h1 h2⟩
    rcases Nat.lt_or_ge b a' with hba | hba
    · exact fwd_return_false h hba hb ha' hc1 hcc hck hrb hra hfr hins hz
    · have ha'r : a' < (cutRoute h).length := by
        rcases ha'c with h' | h'
        · exact h'
        · omega
      exact bwd_return_false h (by omega) hb hc1 hcc hck hrb hra hfr hins
        (hR _ (by omega) (by omega))
  · push Not at hall
    obtain ⟨m, hm1, hm2, hmq⟩ := hall
    obtain ⟨hlt, hmt⟩ := fresh_or_deg h (by omega) (by omega) (hvR m hm1 hm2) hmq
    have hfr : ∀ n, c < n → n < m → bv P i j n ∉ qStar h ∧
        (rho h).StrictRight (scale4Position (bv P i j n)) := by
      intro n h1 h2
      refine ⟨fun hq => ?_, hvR n h1 (by omega)⟩
      obtain ⟨hlt', hnt⟩ := fresh_or_deg h (by omega) (by omega) (hvR n h1 (by omega)) hq
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (hnt.trans hmt.symm)
      omega
    have hins := insBond_range h hc1 (c' := m) (by omega)
      (fun t h1 h2 => hR t h1 (by omega)) hstart (Or.inl (hR _ (by omega) (by omega)))
    exact fwd_return_false h hb hb hlt hc1 hm1 (by omega) hrb hmt.symm hfr hins hz

/-! ### Points of the route cut `ρ` -/

theorem rc_cutPt_T {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {v : ℕ}
    (hv : v ≤ 2) : (rcCut hW).cutPt ((rcM W + v : ℕ) : ℤ) = segPt (lastV W) (tstar P k W) v := by
  rw [rcCut_cutPt_nat hW (Nat.add_le_add_left hv _), rcF_T hW (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem rho_cutPt_T (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    (rho h).cutPt ((rcM (rW h) + v : ℕ) : ℤ) = segPt (lastV (rW h)) (tstar P k (rW h)) v :=
  rc_cutPt_T (qStar_contact h) hv

theorem rho_onCut_T (h : IsShield S P i j k) {v : ℕ} (hv : v ≤ 2) :
    (rho h).OnCut (segPt (lastV (rW h)) (tstar P k (rW h)) v) := ⟨_, rho_cutPt_T h hv⟩

theorem rc_point_cases {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W)
    {Z : Point} (hZ : (rcCut hW).OnCut Z) :
    (rcCut hW).OnRay0 Z ∨ (rcCut hW).OnRay1 Z ∨
    (∃ w, 2 ≤ w ∧ w ≤ 3 ∧ Z = segPt (pathPos P i) (pathPos P (i + 1)) w) ∨
    (∃ g, g < W.vertices.length ∧ Z = scale4Position (W.vertexAt g)) ∨
    (∃ g σ, g + 1 < W.vertices.length ∧ 0 < σ ∧ σ < 4 ∧
      Z = segPt (W.vertexAt g) (W.vertexAt (g + 1)) σ) ∨
    (∃ v, 0 < v ∧ v ≤ 2 ∧ Z = segPt (lastV W) (tstar P k W) v) := by
  rcases ((rcCut hW).onCut_iff Z).mp hZ with ⟨u, hu, rfl⟩ | h0 | h1
  · rw [rcCut_m hW] at hu
    rw [rcCut_pt hW hu]
    have hM : rcM W = 2 + 4 * (W.vertices.length - 1) := rfl
    have hpos := rc_len_pos hW
    rcases (show u ≤ 1 ∨ (2 ≤ u ∧ u ≤ rcM W) ∨ rcM W < u by omega) with r | r | r
    · right; right; left
      refine ⟨2 + u, by omega, by omega, ?_⟩
      rw [rcF_A hW (by omega), rc_Ppt_entry hW (by omega)]
    · rw [rcF_B hW r.1 r.2]
      rcases rc_W_point hW (u := u - 2) (by omega) with ⟨g, σ, hg, hσ, e⟩ | ⟨h1, e⟩
      · rw [e]
        rcases (show σ = 0 ∨ σ = 4 ∨ (0 < σ ∧ σ < 4) by omega) with rfl | rfl | hσ'
        · right; right; right; left; exact ⟨g, by omega, segPt_zero _ _⟩
        · right; right; right; left; exact ⟨g + 1, by omega, segPt_four _ _⟩
        · right; right; right; right; left; exact ⟨g, σ, by omega, hσ'.1, hσ'.2, rfl⟩
      · rw [e]; right; right; right; left
        exact ⟨0, by omega, by rw [hW.head]⟩
    · rw [rcF_T hW r.le]
      right; right; right; right; right
      exact ⟨u - rcM W, by omega, by omega, rfl⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)

/-- **The points of `ρ`**: the south ray, the north ray, the entry half bond, a vertex of `r̂`,
a relative-interior point of a bond of `r̂`, or a point of the terminal half segment. -/
theorem rho_point_cases (h : IsShield S P i j k) {Z : Point} (hZ : (rho h).OnCut Z) :
    (rho h).OnRay0 Z ∨ (rho h).OnRay1 Z ∨
    (∃ w, 2 ≤ w ∧ w ≤ 3 ∧ Z = segPt (pathPos P i) (pathPos P (i + 1)) w) ∨
    (∃ g, g < (cutRoute h).length ∧ Z = scale4Position ((rW h).vertexAt g)) ∨
    (∃ g σ, g + 1 < (cutRoute h).length ∧ 0 < σ ∧ σ < 4 ∧
      Z = segPt ((rW h).vertexAt g) ((rW h).vertexAt (g + 1)) σ) ∨
    (∃ v, 0 < v ∧ v ≤ 2 ∧ Z = segPt (lastV (rW h)) (tstar P k (rW h)) v) :=
  rc_point_cases (qStar_contact h) hZ

theorem rc_ray1 {h : IsShield S P i j k} {W : LatticePath 2} (hW : ContactWalk h W) {Z : Point}
    (hZ : (rcCut hW).OnRay1 Z) : Z.1 = (glueMid P k).1 ∧ 4 * lastV W 1 < Z.2 := by
  obtain ⟨n, hn, rfl⟩ := hZ
  have hX := rcCut_X1 hW
  have hY := rcCut_y1 hW
  have hd := rcCut_d1_coeff hW
  simp only [TwoEndedCut.ray1Pt]
  refine ⟨hX, ?_⟩
  rw [hY, hd]; omega

/-- A point of the north ray of `ρ` lies on the column of `l^k`, strictly above `r̂_last`. -/
theorem rho_ray1 (h : IsShield S P i j k) {Z : Point} (hZ : (rho h).OnRay1 Z) :
    Z.1 = (glueMid P k).1 ∧ 4 * lastV (rW h) 1 < Z.2 :=
  rc_ray1 (qStar_contact h) hZ

/-- `l^k(0) + P_jP_i` is not on the column of `l^k` (`x(P_iP_j) > 0`). -/
theorem Bpt_shieldBase_x (h : IsShield S P i j k) : (Bpt P i j (4 * k + 2)).1 ≠
    (glueMid P k).1 := by
  rw [Bpt_shieldBase h]
  have hv := h.vector_east
  simp only [shieldBase, Prod.fst_add]
  omega

/-- The glue `k` column has abscissa `2 mod 4`. -/
theorem glueMid_k_mod (h : IsShield S P i j k) : (glueMid P k).1 % 4 = 2 := by
  rcases (glueMid_k h).1 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega

/-! ### The terminal contact from the far side -/

theorem Bpt_mod (h : IsShield S P i j k) {s : ℕ} (hs : s ≤ 4 * k + 2) :
    Bpt P i j s = segPt (bv P i j (s / 4)) (bv P i j (s / 4 + 1)) (s % 4) := by
  have hlen := h.lt_len
  rw [← Bpt_seg (by omega) (by omega)]; congr 1; omega

/-- **T-special.**  The moved-back curve first meets `ρ` at the end `l^k_z(0)` of the terminal
half segment, coming from its far side: the moved-back bond is `tstar → r̂_last`.  Under DEG this
is a return to `r_{|r̂|} = tstar`; otherwise a return to `r̂_last` whose last bond runs along the
terminal half segment. -/
theorem tspecial_false (h : IsShield S P i j k) {b c s : ℕ} (hb : b < (cutRoute h).length)
    (hc1 : j + 1 ≤ c)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hcs : 4 * c + 2 ≤ s) (hsk : s ≤ 4 * k + 2)
    (hSR : ∀ t, 4 * c < t → t < s → (rho h).StrictRight (Bpt P i j t)) (hs4 : s % 4 ≠ 0)
    (hZ : Bpt P i j s = segPt (lastV (rW h)) (tstar P k (rW h)) 2)
    (hprev : Bpt P i j (s - 1) = segPt (lastV (rW h)) (tstar P k (rW h)) 3) : False := by
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  have hadj := adj_tstar hW
  obtain ⟨n, hn⟩ : ∃ n, n = s / 4 := ⟨_, rfl⟩
  have es := Bpt_mod h hsk
  have es1 := Bpt_mod h (s := s - 1) (by omega)
  rw [← hn] at es
  rw [show (s - 1) / 4 = n by omega, show (s - 1) % 4 = s % 4 - 1 by omega] at es1
  have hsym := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := n) (by omega)) hadj
    (Nat.pos_of_ne_zero hs4) (Nat.mod_lt _ (by norm_num)) (by norm_num : 2 ≤ 4) (es.symm.trans hZ)
  rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2] at es es1
    have h2 := segPt_index_inj hadj (es.symm.trans hZ)
    have h3 := segPt_index_inj hadj (es1.symm.trans hprev)
    omega
  · rw [e1, e2] at es
    have h2 : s % 4 = 2 := by
      have := es.symm.trans hZ
      rw [segPt_symm (lastV (rW h)) _ (by norm_num : 2 ≤ 4)] at this
      exact segPt_index_inj hadj.symm this
    have hs : s = 4 * n + 2 := by omega
    have hnk : n < k := by
      by_contra hnk
      have hsk' : s = 4 * k + 2 := by omega
      apply Bpt_shieldBase_x h
      rw [← hsk', hZ, segPt_tstar_two hW]
    have hpt : ∀ σ ≤ 4, Bpt P i j (4 * n + σ) =
        segPt (lastV (rW h)) (tstar P k (rW h)) (4 - σ) := by
      intro σ hσ
      rw [Bpt_seg (by omega) hσ, e1, e2, segPt_symm _ _ hσ]
    have hstart := Bpt_route h hb hrb (by omega)
    by_cases hlt : (cutRoute h).length < (route h).length
    · obtain ⟨-, ht⟩ := deg_tail h hlt
      have hnc : c < n := by
        by_contra hnc
        obtain rfl : n = c := by omega
        have e : (route h)[b]'(by omega) = (route h)[(cutRoute h).length] := by
          rw [hrb, ht, e1]
        have := (List.Nodup.getElem_inj_iff (route_nodup h)).mp e
        omega
      exact ret_false h hb hlt (by omega) (Or.inr hb) hc1 hnc hnk.le hrb (by rw [ht, e1])
        (fun t h1 h2 => hSR t h1 (by omega)) (Or.inl (hSR _ (by omega) (by omega)))
    · have heq : (cutRoute h).length = (route h).length := le_antisymm hl (not_lt.mp hlt)
      have hpos : 0 < (cutRoute h).length := rc_len_pos hW
      have hlt1 : (cutRoute h).length - 1 < (cutRoute h).length := Nat.sub_lt hpos Nat.one_pos
      have hlv : lastV (rW h) = (route h)[(cutRoute h).length - 1]'(lt_of_lt_of_le hlt1 hl) :=
        rW_vertexAt_route h hlt1
      have hra : (route h)[(cutRoute h).length - 1]'(by omega) = bv P i j (n + 1) := by
        rw [← hlv, e2]
      have hba : b < (cutRoute h).length - 1 := by
        by_contra hba
        obtain rfl : b = (cutRoute h).length - 1 := by omega
        have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (hrb.symm.trans hra)
        omega
      have hSRv : ∀ m, c < m → m ≤ n → (rho h).StrictRight (scale4Position (bv P i j m)) := by
        intro m h1 h2
        rw [← Bpt_vertex (by omega)]; exact hSR _ (by omega) (by omega)
      refine fwd_return_false h hba hb (by omega) hc1 (Nat.lt_succ_of_le (by omega)) hnk hrb hra
        (fun m h1 h2 => ⟨fun hq => hlt (fresh_or_deg h (by omega) (by omega)
          (hSRv m h1 (by omega)) hq).1, hSRv m h1 (by omega)⟩) ?_ (hSR _ (by omega) (by omega))
      intro m h1 h2
      rcases Nat.lt_or_ge m n with hmn | hmn
      · exact insBond_range h hc1 (c' := n) hnk.le (fun t t1 t2 => hSR t t1 (by omega)) hstart
          (Or.inl (hSR _ (by omega) (by omega))) m h1 hmn
      obtain rfl : m = n := by omega
      refine insBond_of hW (by omega) hnk (fun σ hσ => ?_) (fun σ hσ => ?_)
      · rcases (show σ = 0 ∨ σ = 1 ∨ 2 ≤ σ by omega) with rfl | rfl | h2
        · rcases Nat.lt_or_ge c m with hcm | hcm
          · exact Or.inl (hSR _ (by omega) (by omega))
          · obtain rfl : m = c := by omega
            exact Or.inr hstart
        · exact Or.inl (hSR _ (by omega) (by omega))
        · right; rw [hpt σ hσ]; exact rho_onCut_T h (by omega)
      · rcases (show σ ≤ 1 ∨ 2 ≤ σ by omega) with h1 | h2
        · rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl
          · exact Or.inr (Or.inl (hSR _ (by omega) (by omega)))
          · exact Or.inl (hSR _ (by omega) (by omega))
        · right; right
          intro E hE
          rw [show 4 * m + σ + 1 = 4 * m + (σ + 1) by ring, hpt σ hσ.le, hpt (σ + 1) hσ] at hE
          refine ⟨((rcM (rW h) + (4 - (σ + 1)) : ℕ) : ℤ), ?_⟩
          have e3 : ((rcM (rW h) + (4 - (σ + 1)) : ℕ) : ℤ) + 1 =
              ((rcM (rW h) + (4 - σ) : ℕ) : ℤ) := by
            omega
          rw [e3]
          show E.Traverses ((rho h).cutPt _) ((rho h).cutPt _)
          rw [rho_cutPt_T h (by omega), rho_cutPt_T h (by omega)]
          exact (UnitEdge.traverses_comm _ _ _).mp hE

/-! ### The north tail: a strictly higher stop -/

theorem blk_snoc {c c' : ℕ} (hcc : c < c') :
    blk P i j c (c' + 1) = blk P i j c c' ++ [bv P i j c'] := by
  unfold blk
  rw [show c' + 1 - c - 1 = (c' - c - 1) + 1 by omega, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  congr 3; omega

theorem chainS_pairs {c c' : ℕ} {e : Position 2 × Position 2}
    (he : e ∈ (bv P i j c :: blk P i j c c').zip (bv P i j c :: blk P i j c c').tail) :
    ∃ m, c ≤ m ∧ m + 1 < c' ∧ e = (bv P i j m, bv P i j (m + 1)) := by
  by_cases hcc : c + 1 < c'
  · have eb : blk P i j c c' = blk P i j c (c' - 1) ++ [bv P i j (c' - 1)] := by
      rw [← blk_snoc (by omega)]; congr 1; omega
    rw [eb] at he
    obtain ⟨m, h1, h2, rfl⟩ := chain_pairs (by omega) he
    exact ⟨m, h1, by omega, rfl⟩
  · have e0 : blk P i j c c' = [] := List.eq_nil_of_length_eq_zero (by rw [blk_length]; omega)
    rw [e0] at he
    simp at he

theorem take_succ_eq {α : Type*} {l : List α} {b : ℕ} (hb : b < l.length) :
    l.take (b + 1) = l.take b ++ [l[b]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hb]; rfl

/-- **The north tail.**  The moved-back curve first meets `ρ` on its north ray, above the
terminal height: the moved-back bond crosses the column of `l^k` there, and `q*` followed by the
moved-back block up to that bond is a strictly higher stop. -/
theorem ray1_false (h : IsShield S P i j k) {b c s : ℕ} (hb : b < (cutRoute h).length)
    (hc1 : j + 1 ≤ c)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (hcs : 4 * c + 2 ≤ s) (hsk : s ≤ 4 * k + 2)
    (hSR : ∀ t, 4 * c < t → t < s → (rho h).StrictRight (Bpt P i j t))
    (hZ : (rho h).OnRay1 (Bpt P i j s)) : False := by
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  obtain ⟨hx, hy⟩ := rho_ray1 h hZ
  have hG := glueMid_k_mod h
  have hTy : (glueMid P k).2 ≤ 4 * lastV (rW h) 1 := hW.term_y
  obtain ⟨n, hn⟩ : ∃ n, n = s / 4 := ⟨_, rfl⟩
  have es := Bpt_mod h hsk
  rw [← hn] at es
  have hadj := bv_adj (P := P) (i := i) (j := j) (n := n) (by omega)
  obtain ⟨d, hd, hcoord, hGd⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (∀ w : ℕ, w ≤ 4 → Bpt P i j (4 * n + w) = (4 * bv P i j n 0 + d * w, 4 * bv P i j n 1)) ∧
      (glueMid P k).1 = 4 * bv P i j n 0 + 2 * d := by
    have hx' : (segPt (bv P i j n) (bv P i j (n + 1)) (s % 4)).1 = (glueMid P k).1 := es ▸ hx
    rcases segPt_cases hadj with ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ | ⟨h0, h1, e'⟩ <;>
      rw [e'] at hx' <;> simp only at hx'
    · refine ⟨1, Or.inl rfl, fun w hw => ?_, by omega⟩
      rw [Bpt_seg (by omega) hw, e']; exact pt_eq (by ring) rfl
    · refine ⟨-1, Or.inr rfl, fun w hw => ?_, by omega⟩
      rw [Bpt_seg (by omega) hw, e']; exact pt_eq (by ring) rfl
    · omega
    · omega
  have hs2 : s % 4 = 2 := by
    have := hcoord (s % 4) (by omega)
    rw [show 4 * n + s % 4 = s by omega] at this
    rw [this] at hx
    simp only at hx
    rcases hd with rfl | rfl <;> omega
  have hs : s = 4 * n + 2 := by omega
  have hY : 4 * lastV (rW h) 1 < 4 * bv P i j n 1 := by
    have := hcoord 2 (by norm_num)
    rw [← hs] at this
    rw [this] at hy
    exact hy
  have hnk : n < k := by
    by_contra hnk
    exact Bpt_shieldBase_x h (by rw [show 4 * k + 2 = s by omega]; exact hx)
  have hstart := Bpt_route h hb hrb (by omega)
  have hSRv : ∀ m, c < m → m ≤ n → (rho h).StrictRight (scale4Position (bv P i j m)) := by
    intro m h1 h2
    rw [← Bpt_vertex (by omega)]; exact hSR _ (by omega) (by omega)
  have hend : (rho h).StrictRight (Bpt P i j (4 * n)) ∨ (rho h).OnCut (Bpt P i j (4 * n)) := by
    rcases Nat.lt_or_ge c n with hcn | hcn
    · exact Or.inl (hSR _ (by omega) (by omega))
    · obtain rfl : n = c := by omega
      exact Or.inr hstart
  by_cases hall : ∀ m, c < m → m ≤ n → bv P i j m ∉ qStar h
  swap
  · push Not at hall
    obtain ⟨m, hm1, hm2, hmq⟩ := hall
    obtain ⟨hlt, hmt⟩ := fresh_or_deg h (by omega) (by omega) (hSRv m hm1 hm2) hmq
    exact ret_false h hb hlt (by omega) (Or.inr hb) hc1 hm1 (by omega) hrb hmt.symm
      (fun t h1 h2 => hSR t h1 (by omega)) (Or.inl (hSR _ (by omega) (by omega)))
  have hlast : lastPos (pathPos P i :: ((route h).take (b + 1) ++ blk P i j c (n + 1))) =
      bv P i j n := by
    rcases Nat.lt_or_ge c n with hcn | hcn
    · rw [blk_snoc hcn, show pathPos P i :: ((route h).take (b + 1) ++ (blk P i j c n ++
        [bv P i j n])) = (pathPos P i :: ((route h).take (b + 1) ++ blk P i j c n)) ++
        [bv P i j n] by simp, lastPos_concat]
    · obtain rfl : n = c := by omega
      have e0 : blk P i j n (n + 1) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [blk_length]; omega)
      rw [e0, List.append_nil, take_succ_eq (by omega),
        show pathPos P i :: ((route h).take b ++ [(route h)[b]]) =
          (pathPos P i :: (route h).take b) ++ [(route h)[b]] by simp, lastPos_concat]
      exact hrb
  have hqh : height (qStar h) = lastV (rW h) 1 := by
    have e := lastV_routePath (qStar_admissible h)
    rw [← height_cutRoute h, height_eq_lastPos]
    exact (congrFun e 1).symm
  -- the three micro points of the terminal half segment of the stop
  have hthree : ∀ x : Point, x.2 = 4 * bv P i j n 1 →
      min (4 * bv P i j n 0) (glueMid P k).1 ≤ x.1 → x.1 ≤ max (4 * bv P i j n 0) (glueMid P k).1 →
      x = Bpt P i j (4 * n) ∨ x = Bpt P i j (4 * n + 1) ∨ x = Bpt P i j (4 * n + 2) := by
    intro x hx2 hxa hxb
    rw [show 4 * n = 4 * n + 0 by rfl, hcoord 0 (by norm_num), hcoord 1 (by norm_num),
      hcoord 2 (by norm_num)]
    obtain ⟨x1, x2⟩ := x
    simp only [Prod.mk.injEq] at hx2 hxa hxb ⊢
    rw [hGd] at hxa hxb
    simp only [min_def, max_def] at hxa hxb
    push_cast
    rcases hd with rfl | rfl <;> split_ifs at hxa hxb <;> omega
  have hcl : ∀ x : Point, (x = Bpt P i j (4 * n) ∨ x = Bpt P i j (4 * n + 1) ∨
      x = Bpt P i j (4 * n + 2)) → h.cut.ClosedRight x := by
    rintro x (rfl | rfl | rfl)
    · rcases hend with hp | hp
      · exact Or.inr ((rcCut_nest hW).2.2.2.1 _ hp)
      · exact closedRight_of_rcOnCut hW hp
    · exact Or.inr ((rcCut_nest hW).2.2.2.1 _ (hSR _ (by omega) (by omega)))
    · rw [← hs]
      exact closedRight_of_rcOnCut hW (((rho h).onCut_iff _).mpr (Or.inr (Or.inr hZ)))
  apply stop_false h (a := b) (by omega) (blk P i j c (n + 1)) (blk_nodup (by omega))
  · intro x hx
    obtain ⟨m, h1, h2, rfl⟩ := mem_blk hx
    exact hall m h1 (by omega)
  · intro x hx
    obtain ⟨m, h1, h2, rfl⟩ := mem_blk hx
    exact ⟨graphVertex_bv (by omega) (by omega),
      Or.inr ((rcCut_nest hW).2.2.2.1 _ (hSRv m h1 (by omega)))⟩
  · intro e he
    rw [hrb] at he
    obtain ⟨m, h1, h2, rfl⟩ := chainS_pairs he
    exact insBond_range h hc1 (c' := n) hnk.le (fun t t1 t2 => hSR t t1 (by omega)) hstart hend
      m h1 (by omega)
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hlast]; rcases hd with rfl | rfl <;> omega
    · rw [hlast]; omega
    · rintro x ⟨hx2, hxa, hxb⟩
      rw [hlast] at hx2 hxa hxb
      exact hcl x (hthree x hx2 hxa hxb)
    · rintro x y hxy ⟨hx2, hxa, hxb⟩ ⟨hy2, hya, hyb⟩ E hE
      rw [hlast] at hx2 hxa hxb hy2 hya hyb
      have h1 := (rcCut_nest hW).2.2.2.1 _ (hSR (4 * n + 1) (by omega) (by omega))
      rcases hthree x hx2 hxa hxb with rfl | rfl | rfl
      · rcases hthree y hy2 hya hyb with rfl | rfl | rfl
        · exfalso; unfold UnitStep at hxy; omega
        · exact rightEdge_of_rcStrictRight hW hE (hSR _ (by omega) (by omega))
        · exfalso; unfold UnitStep at hxy
          rw [show 4 * n = 4 * n + 0 by rfl, hcoord 0 (by norm_num), hcoord 2 (by norm_num)] at hxy
          simp only at hxy; push_cast at hxy
          rcases hd with rfl | rfl <;> omega
      · exact rightEdge_of_rcStrictRight' hW hE (hSR _ (by omega) (by omega))
      · rcases hthree y hy2 hya hyb with rfl | rfl | rfl
        · exfalso; unfold UnitStep at hxy
          rw [show 4 * n = 4 * n + 0 by rfl, hcoord 0 (by norm_num), hcoord 2 (by norm_num)] at hxy
          simp only at hxy; push_cast at hxy
          rcases hd with rfl | rfl <;> omega
        · exact rightEdge_of_rcStrictRight hW hE (hSR _ (by omega) (by omega))
        · exfalso; unfold UnitStep at hxy; omega
  · rw [hqh, height_eq_lastPos, hlast]; omega

/-! ### The excursion -/

/-- **An excursion right of `ρ` is impossible.**  If the moved-back curve leaves the route vertex
`r_b = bv_c` (`b < |r̂|`, `j+1 ≤ c ≤ k`) to the strict right of the route cut `ρ`, then `q*` is not
`≻_H`-maximal. -/
theorem excursion_false (h : IsShield S P i j k) {b c : ℕ} (hb : b < (cutRoute h).length)
    (hc1 : j + 1 ≤ c) (hck : c ≤ k)
    (hrb : (route h)[b]'(lt_of_lt_of_le hb (cutRoute_prefix h).length_le) = bv P i j c)
    (h1 : (rho h).StrictRight (Bpt P i j (4 * c + 1))) : False := by
  have hW := qStar_contact h
  have hlen := h.lt_len
  have hl := (cutRoute_prefix h).length_le
  have hstart := Bpt_route h hb hrb (by omega)
  obtain ⟨t, ht1, htn, htc, -, hR⟩ := TwoEndedCut.g1_13 (rho h)
    (fun t => Bpt P i j (4 * c + t)) (4 * k + 2 - 4 * c) (by omega)
    (fun t ht => by
      show UnitStep (Bpt P i j (4 * c + t)) (Bpt P i j (4 * c + (t + 1)))
      rw [show 4 * c + (t + 1) = (4 * c + t) + 1 by ring]; exact Bpt_step (by omega))
    hstart
    (by
      intro e he hc
      obtain ⟨K, hK⟩ := hc
      apply h1.1
      rcases he with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rcases hK with ⟨f1, f2⟩ | ⟨f1, f2⟩
      · exact ⟨K + 1, f2.trans e2.symm⟩
      · exact ⟨K, f1.trans e2.symm⟩
      · exact ⟨K, f1.trans e2.symm⟩
      · exact ⟨K + 1, f2.trans e2.symm⟩)
    h1
    (by
      show ¬(rho h).StrictRight (Bpt P i j (4 * c + (4 * k + 2 - 4 * c)))
      rw [show 4 * c + (4 * k + 2 - 4 * c) = 4 * k + 2 by omega]
      exact not_rcStrictRight_shieldBase h)
  have ht2 : 2 ≤ t := by
    by_contra ht2
    obtain rfl : t = 1 := by omega
    exact h1.1 htc
  obtain ⟨s, hs⟩ : ∃ s, s = 4 * c + t := ⟨_, rfl⟩
  have hZ : (rho h).OnCut (Bpt P i j s) := by rw [hs]; exact htc
  have hSR : ∀ t', 4 * c < t' → t' < s → (rho h).StrictRight (Bpt P i j t') := by
    intro t' a1 a2
    have := hR (t' - 4 * c) (by omega) (by omega)
    rwa [show 4 * c + (t' - 4 * c) = t' by omega] at this
  have hsk : s ≤ 4 * k + 2 := by omega
  have hsP : s ≤ 4 * (P.nodes.length - 1) := by omega
  have hprev := hSR (s - 1) (by omega) (by omega)
  have hlat : s % 4 = 0 → ∃ X : Position 2, Bpt P i j s = scale4Position X := fun h0 =>
    ⟨bv P i j (s / 4), by rw [← Bpt_vertex (by omega)]; congr 1; omega⟩
  rcases rho_point_cases h hZ with h0 | h1' | ⟨w, w1, w2, ew⟩ | ⟨g, hg, eg⟩ |
      ⟨g, σ, hg, σ0, σ4, eg⟩ | ⟨v, v0, v2, ev⟩
  · exact not_rcOnRay0_Bpt h hsP h0
  · exact ray1_false h hb hc1 hrb (by omega) hsk hSR h1'
  · -- the entry half bond: the moved-back bond would be the glue `i` bond
    have hadj := pathPos_adjacent P (a := i) (by have := h.lt_ik; omega)
    by_cases hs4 : s % 4 = 0
    · obtain ⟨X, eX⟩ := hlat hs4
      have := segPt_tile hadj (k := w) (by omega) (c := X 0) (r := X 1) (ew.symm.trans eX)
      omega
    have es := Bpt_mod h hsk
    have hsym := sym2_of_segPt (bv_adj (P := P) (i := i) (j := j) (n := s / 4) (by omega)) hadj
      (Nat.pos_of_ne_zero hs4) (Nat.mod_lt _ (by norm_num)) (by omega : w ≤ 4) (es.symm.trans ew)
    rw [← bv_j h] at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨e1, -⟩ | ⟨-, e2⟩
    · have := bv_inj (by omega) (by omega) e1; omega
    · have := bv_inj (by omega) (by omega) e2; omega
  · -- a vertex of `r̂`: a return
    have h4 := Bpt_lattice h hsP eg
    have eB : Bpt P i j s = scale4Position (bv P i j (s / 4)) := by
      rw [← Bpt_vertex (by omega)]; congr 1; omega
    have hv : bv P i j (s / 4) = (route h)[g]'(by omega) := by
      rw [← rW_vertexAt_route h hg]; exact scale4_inj (eB.symm.trans eg)
    have hgb : g ≠ b := by
      intro hgb; subst hgb
      have := bv_inj (P := P) (i := i) (j := j) (by omega) (by omega) (hv.trans hrb)
      omega
    exact ret_false h hb (by omega) hgb (Or.inl hg) hc1 (c' := s / 4) (by omega) (by omega) hrb
      hv.symm (fun t' a1 a2 => hSR t' a1 (by omega))
      (Or.inr (by rw [show 4 * (s / 4) = s by omega]; exact hZ))
  · -- a relative-interior point of a bond of `r̂`: the previous point is on `ρ`
    have hadj := (rW h).adjacent_vertexAt hg
    by_cases hs4 : s % 4 = 0
    · obtain ⟨X, eX⟩ := hlat hs4
      have := segPt_tile hadj (k := σ) σ4 (c := X 0) (r := X 1) (eg.symm.trans eX)
      omega
    rcases Bpt_interior h hsP hs4 hadj σ0 σ4 eg with e | e
    · exact hprev.1 (by rw [e]; exact rcCut_onCut_bond hW hg (by omega))
    · exact hprev.1 (by rw [e]; exact rcCut_onCut_bond hW hg (by omega))
  · -- the terminal half segment
    have hadj := adj_tstar hW
    by_cases hs4 : s % 4 = 0
    · obtain ⟨X, eX⟩ := hlat hs4
      have := segPt_tile hadj (k := v) (by omega) (c := X 0) (r := X 1) (ev.symm.trans eX)
      omega
    rcases Bpt_interior h hsP hs4 hadj v0 (by omega) ev with e | e
    · exact hprev.1 (by rw [e]; exact rho_onCut_T h (by omega))
    · by_cases hv1 : v = 1
      · subst hv1; exact hprev.1 (by rw [e]; exact rho_onCut_T h (by omega))
      obtain rfl : v = 2 := by omega
      exact tspecial_false h hb hc1 hrb (by omega) hsk hSR hs4 ev e

end Excursion






end Route
end MRW20
end Tile
