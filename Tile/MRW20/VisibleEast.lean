/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Sides

/-!
# MRW20 Lemma 4.1: north- or south-visible glues all point east (row 38)

MRW20 PLAN v10 §2 row **38** (Lemma 4.1, mrw. 2462–2485), X13 (closed at paper level):
finite parity on the existing `TwoEndedCut` carrier, no Jordan curve theorem; the three
temporal cases of P8-1 / D8-1 (`i < j`, `j < i`, `i = j`) are two cut shapes here.

Suppose glue `i` is south-visible and glue `j` is north-visible, both pointing west, and the
last tile is the unique easternmost tile.  Put `a = min i j`, `b = max i j` and let `κ` be the
glue cut of the path from glue `a` to glue `b`, with the visibility tail of glue `a` and of
glue `b` (south/north for `i ≤ j`, north/south for `j < i`; for `i = j` the cut is the full
vertical line through the glue).  Then

* every cut point lies strictly west of the last tile (`cut_west_of_end`): the core is made of
  bonds of `P_0 … P_{b+1}` with `b + 1 < |P| - 1` (glue `b` points west, the last glue points
  east), the tails sit on glue columns of such bonds;
* hence the last micro point has the far-east parity `1` (`pointParity_far_east`);
* the micro point just after glue `b` (west of its midpoint) lies on the left of the end tail
  for a north tail and on the right of a south tail; in both cases its parity is `0`;
* the micro walk after glue `b` avoids the cut (simplicity, and visibility of glues `a`, `b`
  against the bonds of `P`), so the two parities agree — a contradiction (mrw. 2477–2484).

* `pointParity_far_east`: on any two-ended cut, a point strictly east of every cut point
  has parity `ind (d0 = +) + ind (d1 = +)`.
* `west_glue_cut_absurd` (lattice core).
* `lemma_4_1` (row 38).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths TwoEndedCut

/-- On a two-ended cut, a point strictly east of every cut point has the far-east parity
`ind (d0 = +) + ind (d1 = +)` (walk north to above the core, then G1.7). -/
theorem pointParity_far_east (κ : TwoEndedCut) (e : Point)
    (hx : ∀ p, κ.OnCut p → p.1 < e.1) :
    κ.pointParity e = ind (κ.d0 = .positive) + ind (κ.d1 = .positive) := by
  have hcore : ∀ i ≤ κ.m, κ.OnCut (κ.core.pt i) := fun i hi =>
    ⟨(i : ℤ), κ.cutPt_nat hi⟩
  obtain ⟨B, hBy⟩ : ∃ B : ℤ, ∀ i ≤ κ.m, (κ.core.pt i).2 ≤ B := by
    refine ⟨∑ i ∈ Finset.range (κ.m + 1), |(κ.core.pt i).2|, fun i hi => ?_⟩
    calc (κ.core.pt i).2 ≤ |(κ.core.pt i).2| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun i => |(κ.core.pt i).2|)
            (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  obtain ⟨R, hR⟩ : ∃ R : ℕ, B ≤ e.2 + R :=
    ⟨(B - e.2).toNat, by have := Int.self_le_toNat (B - e.2); omega⟩
  have hwalk := κ.pointParity_walk (fun n => (e.1, e.2 + n)) R
    (fun i _ => by unfold UnitStep; dsimp only; push_cast; omega)
    (fun i _ h => by have := hx _ h; dsimp only at this; omega) R le_rfl
  simp only [Nat.cast_zero, add_zero] at hwalk
  have hfar : κ.pointParity (e.1, e.2 + R) =
      ind (κ.d0 = .positive) + ind (κ.d1 = .positive) :=
    κ.g1_7.2.2.1 (e.1, e.2 + R)
      (fun i hi => (hx _ (hcore i hi)).le)
      (fun i hi => by have := hBy i hi; dsimp only; omega)
  calc κ.pointParity e = κ.pointParity (e.1, e.2) := rfl
    _ = κ.pointParity (e.1, e.2 + R) := hwalk.symm
    _ = _ := hfar

/-- Exactly one of two opposite vertical tails points north. -/
theorem ind_opposite_tails : ∀ d0 d1 : AxisSign, d0 ≠ d1 →
    ind (d0 = .positive) + ind (d1 = .positive) = 1 := by
  intro d0 d1 h
  cases d0 <;> cases d1
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

/-- **Row 38, lattice core.**  On a simple lattice path whose last vertex is strictly east of
every other vertex, there are no glues `a ≤ b` with opposite vertical visibility tails
(`d0 ≠ d1`, visibility against the bonds of the path) such that glue `b` points west. -/
theorem west_glue_cut_absurd (L : LatticePath 2) {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < L.vertices.length) (d0 d1 : AxisSign) (hd : d0 ≠ d1)
    (hv0 : VisibleFrom (pathObstacles L) ⟨1, d0⟩ (L.vertexAt a) (L.vertexAt (a + 1)))
    (hv1 : VisibleFrom (pathObstacles L) ⟨1, d1⟩ (L.vertexAt b) (L.vertexAt (b + 1)))
    (hwest : (L.vertexAt (b + 1)) 0 = (L.vertexAt b) 0 - 1)
    (heast : ∀ c, c + 1 < L.vertices.length →
      (L.vertexAt c) 0 < (L.vertexAt (L.vertices.length - 1)) 0) : False := by
  obtain ⟨M, hM⟩ : ∃ M, L.vertices.length = M + 1 := ⟨L.vertices.length - 1, by omega⟩
  have hlast1 : L.vertices.length - 1 = M := by omega
  rw [hlast1] at heast
  have hL2 : 2 ≤ L.vertices.length := by omega
  -- glue `b` is not the last glue
  have hbM : b + 2 ≤ M := by
    by_contra hcon
    have h1 := heast b (by omega)
    rw [show M = b + 1 by omega] at h1
    omega
  set W := microWalk L with hW
  set κ := glueCut L hab hb d0 d1 hv0 hv1 (fun _ => hd) with hκ
  have Wbond : ∀ t ≤ 4 * M, ∃ s ∈ L.bonds, SegmentHits s (W.pt t) :=
    fun t ht => microWalk_hits L hL2 (by omega)
  have Winj : ∀ t t', t ≤ 4 * M → t' ≤ 4 * M → W.pt t = W.pt t' → t = t' :=
    fun t t' ht ht' h => (e4_micro L).2.2.2 t t' (by omega) (by omega) h
  have hbondB : Adjacent (L.vertexAt b) (L.vertexAt (b + 1)) := L.adjacent_vertexAt hb
  have hyb : (L.vertexAt (b + 1)) 1 = (L.vertexAt b) 1 := by
    rcases adjacent_coords hbondB with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  -- (1) micro points after glue `b` are off the cut
  have off1 : ∀ t, 4 * b + 2 < t → t ≤ 4 * M → ¬κ.OnCut (W.pt t) := by
    intro t ht1 ht2 hon
    rcases glueCut_onCut hon with ⟨t', h1, h2, he⟩ | hr | hr
    · have := Winj t' t (by omega) ht2 he; omega
    · obtain ⟨s, hs, hhit⟩ := Wbond t ht2
      exact hv0 s hs _ hr hhit
    · obtain ⟨s, hs, hhit⟩ := Wbond t ht2
      exact hv1 s hs _ hr hhit
  -- (2) every cut point is strictly west of the last micro point
  have hxle : ∀ c, c ≤ b + 1 → (L.vertexAt c) 0 ≤ (L.vertexAt M) 0 - 1 := by
    intro c hc
    have := heast c (by omega)
    omega
  have hend : W.pt (4 * M) = (4 * (L.vertexAt M) 0, 4 * (L.vertexAt M) 1) := by
    have e := microWalk_glue L (c := M - 1) (by omega) (k := 4) le_rfl
    rw [show 4 * (M - 1) + 4 = 4 * M by omega, show M - 1 + 1 = M by omega] at e
    rw [e]; simp only [segPt]; push_cast; ext <;> simp only <;> ring
  have hcutx : ∀ p, κ.OnCut p → p.1 < (W.pt (4 * M)).1 := by
    intro p hon
    rw [hend]; dsimp only
    rcases glueCut_onCut hon with ⟨t, h1, h2, rfl⟩ | hr | hr
    · obtain ⟨c, k, hk, rfl⟩ : ∃ c k, k < 4 ∧ t = 4 * c + k := ⟨t / 4, t % 4, by omega, by omega⟩
      have hc : c ≤ b := by omega
      rw [microWalk_glue L (c := c) (by omega) (by omega)]
      simp only [segPt]
      have hA := hxle c (by omega)
      have hB := hxle (c + 1) (by omega)
      have hadj := L.adjacent_vertexAt (s := c) (by omega)
      rcases adjacent_coords hadj with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;>
        rw [h0] <;> nlinarith
    · rw [onOpenRay_vert_iff] at hr
      rw [hr.1]; simp only [scale4Midpoint]
      have := hxle a (by omega); have := hxle (a + 1) (by omega); omega
    · rw [onOpenRay_vert_iff] at hr
      rw [hr.1]; simp only [scale4Midpoint]
      have := hxle b (by omega); have := hxle (b + 1) (by omega); omega
  have hfarE := pointParity_far_east κ _ hcutx
  -- (3) the parity of the micro point just after glue `b` is `0`
  obtain ⟨gb, hgb⟩ : ∃ g, g = scale4Midpoint (L.vertexAt b) (L.vertexAt (b + 1)) := ⟨_, rfl⟩
  have hgb1 : gb.1 = 4 * (L.vertexAt b) 0 - 2 := by rw [hgb]; simp only [scale4Midpoint]; omega
  have hgb2 : gb.2 = 4 * (L.vertexAt b) 1 := by rw [hgb]; simp only [scale4Midpoint]; omega
  have hq : W.pt (4 * b + 3) = (gb.1 - 1, gb.2) := by
    rw [microWalk_glue L hb (by norm_num)]
    simp only [segPt]
    rw [hgb1, hgb2, hwest, hyb]; push_cast; ext <;> simp only <;> ring
  have hoffq := off1 (4 * b + 3) (by omega) (by omega)
  have hstep := κ.g1_8.1 _ _ (glueCut_endStep (hv0 := hv0) (hv1 := hv1) (hnd := fun _ => hd))
  rw [← hgb] at hstep
  have hd0 : κ.d0 = d0 := rfl
  have hd1 : κ.d1 = d1 := rfl
  have hq0 : κ.pointParity (W.pt (4 * b + 3)) = 0 := by
    rcases (show d1 = .positive ∨ d1 = .negative by cases d1 <;> simp) with hd1p | hd1n
    · have hd0' : d0 = .negative := by
        rw [hd1p] at hd
        cases d0
        · rfl
        · exact absurd rfl hd
      have hlv : κ.leftValue = 0 := κ.g1_7.2.2.2.1 ⟨hd0.trans hd0', hd1.trans hd1p⟩
      rw [hd1p] at hstep
      have hlc : leftCell gb (gb.1, gb.2 + AxisSign.positive.coefficient) = (gb.1 - 1, gb.2) := by
        unfold leftCell
        rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
          if_pos (by dsimp only; exact ⟨rfl, rfl⟩)]
      have hinc : CellIncident (W.pt (4 * b + 3)) (gb.1 - 1, gb.2) := by
        rw [hq]; exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [← κ.g1_5.2.1 _ hoffq _ hinc, ← hlc, hstep.1, hlv]
    · have hd0' : d0 = .positive := by
        rw [hd1n] at hd
        cases d0
        · exact absurd rfl hd
        · rfl
      have hlv : κ.leftValue = 1 := κ.g1_7.2.2.2.2.1 ⟨hd0.trans hd0', hd1.trans hd1n⟩
      rw [hd1n] at hstep
      have hrc : rightCell gb (gb.1, gb.2 + AxisSign.negative.coefficient) =
          (gb.1 - 1, gb.2 - 1) := by
        unfold rightCell
        have hc : AxisSign.negative.coefficient = -1 := rfl
        rw [hc, if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
          if_neg (by dsimp only; omega)]
      have hinc : CellIncident (W.pt (4 * b + 3)) (gb.1 - 1, gb.2 - 1) := by
        rw [hq]; exact ⟨Or.inl rfl, Or.inr rfl⟩
      rw [← κ.g1_5.2.1 _ hoffq _ hinc, ← hrc, hstep.2, hlv]
      decide
  -- (4) the walk after glue `b` keeps its parity up to the end
  have hchain : κ.pointParity (W.pt (4 * M)) = κ.pointParity (W.pt (4 * b + 3)) := by
    have := κ.pointParity_walk (fun n => W.pt (4 * b + 3 + n)) (4 * M - (4 * b + 3))
      (fun i hi => W.pt_unitStep (by unfold MicroPath.len; rw [hW, microWalk_length]; omega))
      (fun i hi => off1 _ (by omega) (by omega)) _ le_rfl
    simp only [add_zero] at this
    rwa [show 4 * b + 3 + (4 * M - (4 * b + 3)) = 4 * M by omega] at this
  rw [hchain, hq0, hd0, hd1, ind_opposite_tails d0 d1 hd] at hfarE
  exact absurd hfarE (by decide)

section Lemma41

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {P : TypedPath 2 S.glue.interactionLaw}

/-- A vertically visible glue points east or west. -/
theorem GlueVisible.east_or_west {a : ℕ} {d : AxisSign} (h : GlueVisible S P a ⟨1, d⟩) :
    GluePoints P a east ∨ GluePoints P a west := by
  have hy : pathPos P (a + 1) 1 = pathPos P a 1 :=
    horizontal_of_visible (pathPos_adjacent P h.1)
      (pathObstacles_subset S P (bond_mem P h.1)) h.2
  have hadj := pathPos_adjacent P h.1
  rw [gluePoints_east_iff, gluePoints_west_iff]
  rcases adjacent_coords hadj with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Or.inl ⟨h.1, h0, hy⟩
  · exact Or.inr ⟨h.1, h0, hy⟩
  · omega
  · omega

/-- **Row 38 — Lemma 4.1** (mrw. 2462–2485).  If the last tile of `P` is the unique
easternmost tile of `σ ∪ asm(P)`, then either all glues visible from the north point east
or all glues visible from the south point east.  (Producibility of `P` is not used.) -/
theorem lemma_4_1 (hlast : LastUniqueEast S P) :
    (∀ a, GlueVisible S P a north → GluePoints P a east) ∨
      (∀ a, GlueVisible S P a south → GluePoints P a east) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hn, hs⟩ := hcon
  simp only [not_forall] at hn hs
  obtain ⟨j, hvj, hej⟩ := hn
  obtain ⟨i, hvi, hei⟩ := hs
  have wj := (hvj.east_or_west).resolve_left hej
  have wi := (hvi.east_or_west).resolve_left hei
  have hlen := positionPath_length P
  have heast : ∀ c, c + 1 < (positionPath P).vertices.length →
      ((positionPath P).vertexAt c) 0 <
        ((positionPath P).vertexAt ((positionPath P).vertices.length - 1)) 0 := by
    intro c hc
    rw [hlen] at hc
    rw [positionPath_vertexAt P (by omega), positionPath_vertexAt P (by rw [hlen]; omega), hlen,
      ← last_fst_eq]
    exact hlast.2 c hc
  rcases Nat.lt_or_ge j i with hji | hij
  · refine west_glue_cut_absurd (positionPath P) hji.le (by rw [hlen]; exact hvi.1)
      .positive .negative (by decide) hvj.lattice hvi.lattice ?_ heast
    have := ((gluePoints_west_iff P i).1 wi).2.1
    rw [positionPath_vertexAt P hvi.1, positionPath_vertexAt P (by have := hvi.1; omega)]
    exact this
  · refine west_glue_cut_absurd (positionPath P) hij (by rw [hlen]; exact hvj.1)
      .negative .positive (by decide) hvi.lattice hvj.lattice ?_ heast
    have := ((gluePoints_west_iff P j).1 wj).2.1
    rw [positionPath_vertexAt P hvj.1, positionPath_vertexAt P (by have := hvj.1; omega)]
    exact this

end Lemma41

end MRW20
end Tile
