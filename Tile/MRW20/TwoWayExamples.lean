/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Init
import Tile.MRW20.WorkspaceExamples

/-!
# Non-vacuity for rows 33 (statement), 34, 35a

On the instance `pathF = (0,0),(1,0),(2,0),(3,0)` of `WorkspaceExamples` (one all-glue tile type
`U`, seed `U@(−1,0)`, temperature one) with the shield `(0,1,2)` (`j < k`) and dominant index
`m₀ = 2` (`domF`):

* the only admissible route is `P_0 P_1 P_2`, so `q* = [(0,0),(1,0),(2,0)]` and
  `r̂ = r = [(1,0),(2,0)]` (no DEG);
* row 33 holds on this instance (`translatedRouteInD_F`): `E[r̂] + P_iP_j` is the bond
  `(2,0)–(3,0)`, whose micro points `(8,0)…(10,0)` are on `d` and `(11,0)`, `(12,0)` strictly
  right of `d`; every micro step is a cut edge of `d` or has both flanking cells right of `d`;
* row 34 applies with all hypotheses discharged and lands in the clean branch
  (`cleanPrefix shieldF = cutRoute shieldF`: one tile type, no conflict);
* row 35a applies (`pos(P_2) ∈ r̂`) and gives `b = 1`, `a = 0`, `v₀ = 2`.

The D5-3 fixture named in the readings has no `IsShield` instance in Lean yet (its visibility
facts are not proved); this `j < k` instance is the one the compiled examples provide.
-/

namespace Tile
namespace MRW20
namespace RouteExampleF

open Geometry Geometry.Planar ATAM ATAM.Paths Route TwoWay Init ShieldExample

theorem lenF : pathF.nodes.length = 4 := rfl

theorem posF (c : ℕ) (hc : c ≤ 3) : pathPos pathF c = pos2 c 0 := by
  interval_cases c <;> rfl

theorem typeF (c : ℕ) (hc : c ≤ 3) : (pathNode pathF c).2 = uTile := by
  interval_cases c <;> rfl

theorem embPtF (t : ℕ) (ht : t ≤ 12) : embPt pathF t = ((t : ℤ), 0) := by
  obtain ⟨c, l, hc, hl, rfl⟩ : ∃ c l, c ≤ 2 ∧ l ≤ 4 ∧ t = 4 * c + l :=
    ⟨min (t / 4) 2, t - 4 * min (t / 4) 2, by omega, by omega, by omega⟩
  rw [embPt_bond pathF (by rw [lenF]; omega) hl, posF c (by omega), posF (c + 1) (by omega)]
  simp only [segPt, pos2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine Prod.ext ?_ ?_
  · push_cast; ring
  · simp

/-! ## Rows 27a–28a on `shieldF` -/

theorem admissibleF {q : List (Position 2)} (hq : Admissible shieldF q) :
    q = [pos2 0 0, pos2 1 0, pos2 2 0] := by
  obtain ⟨rest, rfl⟩ := eq_cons_cons_of_take hq.firstTwo
  have p0 : pathPos pathF 0 = pos2 0 0 := rfl
  have p1 : pathPos pathF (0 + 1) = pos2 1 0 := rfl
  have p1' : pathPos pathF 1 = pos2 1 0 := rfl
  have p2 : pathPos pathF (1 + 1) = pos2 2 0 := rfl
  have p2' : pathPos pathF 2 = pos2 2 0 := rfl
  cases rest with
  | nil =>
    exfalso
    obtain ⟨h1, -⟩ := hq.terminal
    have hg : (glueMid pathF 2).1 = 10 := rfl
    have hl : lastPos [pathPos pathF 0, pathPos pathF (0 + 1)] 0 = 1 := rfl
    rw [hg, hl] at h1
    omega
  | cons x rest =>
    have hxy : GraphEdge pathF 0 1 2 (pathPos pathF (0 + 1)) x :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hq.edges).2).1
    have hx : x = pos2 2 0 := by
      rcases hxy with h | ⟨n, h1, h2, h⟩ | ⟨n, h1, h2, -⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [p1, p0] at h1; exact absurd h1 (pos2_ne (by decide))
        · have hnd := hq.nodup
          rw [h2] at hnd
          simp at hnd
      · have hn : n = 1 := by omega
        subst hn
        rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
        · rw [h2]; rfl
        · rw [p1, p2] at h1; exact absurd h1 (pos2_ne (by decide))
      · omega
    subst hx
    cases rest with
    | nil => rfl
    | cons y rest =>
      exfalso
      have hyz : GraphEdge pathF 0 1 2 (pos2 2 0) y :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp
          (List.isChain_cons_cons.mp hq.edges).2).2).1
      rcases hyz with h | ⟨n, h1, h2, h⟩ | ⟨n, h1, h2, -⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [p0] at h1; exact pos2_ne (by decide) h1
        · rw [p1] at h1; exact pos2_ne (by decide) h1
      · have hn : n = 1 := by omega
        subst hn
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [p1'] at h1; exact pos2_ne (by decide) h1
        · have hnd := hq.nodup
          rw [h2, p1'] at hnd
          simp at hnd
      · omega

theorem qStar_shieldF : qStar shieldF = [pos2 0 0, pos2 1 0, pos2 2 0] :=
  admissibleF (qStar_admissible shieldF)

theorem route_shieldF : route shieldF = [pos2 1 0, pos2 2 0] := by
  unfold route; rw [qStar_shieldF]; rfl

theorem cutRoute_shieldF : cutRoute shieldF = [pos2 1 0, pos2 2 0] := by
  unfold cutRoute
  rw [normalize_of_not, route_shieldF]
  rintro ⟨pre, a, b, he, -, n, hn1, hn2, -⟩
  omega

/-! ## Row 33 on `shieldF` -/

theorem cutD_cutPtF (s : ℕ) (hs : s ≤ 4) : shieldF.cutD.cutPt s = ((6 + s : ℤ), 0) := by
  rw [shieldF.cutD_cutPt (by positivity)]
  have e : (s : ℤ) + 4 * (((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = ((6 + s - (4 * 0 + 2) : ℕ) : ℤ) := by
    omega
  rw [e, shieldF.cutPt_walk (t := 6 + s) (by omega) (by omega)]
  show embPt pathF (6 + s) = _
  rw [embPtF _ (by omega)]
  push_cast; rfl

theorem cutD_X0F : shieldF.cutD.X0 = 6 := by
  have := cutD_cutPtF 0 (by norm_num)
  rw [shieldF.cutD.cutPt_nat (by rw [shieldF.cutD_m]; omega)] at this
  unfold TwoEndedCut.X0
  rw [this]; rfl

theorem offF (x y : ℤ) (hx : 10 < x) : ¬shieldF.cutD.OnCut (x, y) := by
  intro hon
  rcases glueCut_onCut hon with ⟨s, h1, h2, he⟩ | hr | hr
  · change embPt pathF s = (x, y) at he
    rw [embPtF s (by omega)] at he
    have := congrArg Prod.fst he
    simp only at this
    omega
  · rw [onOpenRay_vert_iff, positionPath_vertexAt pathF (by rw [lenF]; omega),
      positionPath_vertexAt pathF (by rw [lenF]; omega), posF 1 (by omega),
      posF (1 + 1) (by omega)] at hr
    have := hr.1
    simp [scale4Midpoint, pos2] at this
    omega
  · rw [onOpenRay_vert_iff, positionPath_vertexAt pathF (by rw [lenF]; omega),
      positionPath_vertexAt pathF (by rw [lenF]; omega), posF 2 (by omega),
      posF (2 + 1) (by omega)] at hr
    have := hr.1
    simp [scale4Midpoint, pos2] at this
    omega

theorem rightF (x : ℤ) (hx : 10 < x) : shieldF.cutD.StrictRight (x, 0) :=
  south_strictRight shieldF.cutD rfl rfl (by rw [cutD_X0F]; dsimp only; omega)
    (fun r => offF _ _ (by dsimp only; omega))

theorem closedRightF (t : ℕ) (ht : t ≤ 4) : shieldF.cutD.ClosedRight (((8 : ℤ) + t), 0) := by
  by_cases h2 : t ≤ 2
  · left
    refine ⟨((2 + t : ℕ) : ℤ), ?_⟩
    rw [cutD_cutPtF _ (by omega)]
    push_cast; ring_nf
  · right
    exact rightF _ (by omega)

theorem rightEdgeF (t : ℕ) (ht : t < 4) {e : UnitEdge}
    (he : e.Traverses (((8 : ℤ) + t), 0) (((8 : ℤ) + (t + 1 : ℕ)), 0)) :
    shieldF.cutD.RightEdge e := by
  by_cases h2 : t ≤ 1
  · left
    refine ⟨((2 + t : ℕ) : ℤ), ?_⟩
    rw [cutD_cutPtF _ (by omega), show ((2 + t : ℕ) : ℤ) + 1 =
        ((2 + t + 1 : ℕ) : ℤ) by push_cast; ring,
      cutD_cutPtF _ (by omega)]
    convert he using 2 <;> push_cast <;> ring_nf
  · right
    have hR := rightF (8 + (t + 1 : ℕ)) (by push_cast; omega)
    obtain ⟨f1, f2, -⟩ := shieldF.cutD.flank_parity_of_offcut he hR.1
    exact ⟨by unfold TwoEndedCut.RightCell; rw [f1]; exact hR.2,
      by unfold TwoEndedCut.RightCell; rw [f2]; exact hR.2⟩

theorem translatedRoute_F :
    translatedRoute pathF 0 1 (cutRoute shieldF) = [pos2 2 0, pos2 3 0] := by
  rw [cutRoute_shieldF]; decide

/-- **Row 33 (non-vacuity of the statement).**  Claim 3.13 holds on `shieldF`. -/
theorem translatedRouteInD_F : TranslatedRouteInD shieldF := by
  unfold TranslatedRouteInD
  rw [translatedRoute_F]
  have seg : ∀ t : ℕ, t ≤ 4 → segPt (pos2 2 0) (pos2 3 0) t = (((8 : ℤ) + t), 0) := by
    intro t _
    simp only [segPt, pos2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    refine Prod.ext ?_ ?_
    · ring
    · simp
  refine ⟨?_, ?_⟩
  · rintro x (⟨y, hy, rfl⟩ | ⟨e, he, t, ht, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · have := closedRightF 0 (by norm_num)
        simpa [scale4Position, pos2] using this
      · have := closedRightF 4 (by norm_num)
        convert this using 2 <;> simp [scale4Position, pos2] <;> norm_num
    · simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at he
      subst he
      rw [seg t ht]
      exact closedRightF t ht
  · rintro x y ⟨e, he, t, ht, rfl, rfl⟩ u hu
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at he
    subst he
    rw [seg t ht.le, seg (t + 1) ht] at hu
    exact rightEdgeF t ht hu

/-! ## Row 34 on `shieldF` -/

theorem noConflictF (x : Position 2) : ¬ConflictAt pathF 0 1 2 x := by
  rintro ⟨a, b, -, ha, -, hb, -, -, hne⟩
  exact hne (by rw [typeF a (by omega), typeF b (by omega)])

theorem cleanF : cleanPrefix shieldF = cutRoute shieldF := by
  classical
  unfold cleanPrefix
  rw [cutRoute_shieldF]
  simp [List.takeWhile_cons, noConflictF]

/-- **Row 34 (non-vacuity).**  Claim 3.14 on `shieldF`, all hypotheses discharged; the clean
branch holds. -/
example : ∃ R : TypedWord 2 (GluePort Unit),
    TypedWord.positions R <+: cutRoute shieldF ∧ (∀ n ∈ R, AgreesBoth pathF 0 1 2 n) ∧
    (∃ W : TypedPath 2 sysE.glue.interactionLaw, SeedAnchored sysE (pos2 (-1) 0, uTile) W ∧
      W.nodes = pathF.nodes.take (0 + 1) ++ R) ∧
    (∃ W : TypedPath 2 sysE.glue.interactionLaw, SeedAnchored sysE (pos2 (-1) 0, uTile) W ∧
      W.nodes = pathF.nodes.take (1 + 1) ++ TypedWord.translate (fwdShift pathF 0 1) R) ∧
    (TypedWord.positions R = cutRoute shieldF ∨
      (TypedWord.positions R ≠ cutRoute shieldF ∧
        RouteConflict shieldF (pos2 (-1) 0, uTile) R ∧ FragilePath sysE pathF)) :=
  common_route_or_conflict (show sysE.TemperatureOne from rfl) pathF_anchored shieldF
    translatedRouteInD_F

/-- **Row 34, the clean branch on `shieldF`**: `pos(R) = r̂ = [(1,0),(2,0)]`. -/
example : TypedWord.positions (commonWord shieldF) = [pos2 1 0, pos2 2 0] := by
  rw [positions_commonWord, cleanF, cutRoute_shieldF]

/-! ## Row 35a on `shieldF` -/

theorem m0_mem_F : pathPos pathF 2 ∈ cutRoute shieldF := by
  rw [cutRoute_shieldF]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- **Row 35a (non-vacuity).**  The initial contact on `shieldF` (`b = 1`, `a = 0`, `v₀ = 2`). -/
example := initial_contact_upto_b shieldF (by decide) domF m0_mem_F

/-- **Row 35a, unconditional form (non-vacuity)**: from the shield alone (prefix normal form,
`|P| = k + 2`), including the planar crossing `pos(P_{m₀}) ∈ r` (`m0_mem_route`). -/
example := initial_contact_of_shield shieldF pathF_producible rfl (by decide) domF

/-- The planar crossing on `shieldF`: `pos(P_2) ∈ r`. -/
example : pathPos pathF 2 ∈ route shieldF := m0_mem_route shieldF pathF_producible rfl (by decide)
    domF

/-- **Row 35, `v₀ ≥ j + 1`, on `shieldF`** (the contact `r̂_0 + (1,0) = (2,0) = pos(P_2)`). -/
example : 1 + 1 ≤ 2 :=
  contact_ge_succ_j shieldF pathF_anchored translatedRouteInD_F (a := 0)
    (by rw [cutRoute_shieldF]; decide) ⟨by decide, le_rfl, by rw [rv_zero shieldF]; decide⟩

/-- **Row 35, typed seam on `shieldF`**: `P_1 = P_2 + P_1P_0`. -/
example : pathNode pathF 1 = Node.translate (backShift pathF 0 1) (pathNode pathF 2) :=
  seam_typed shieldF cleanF (a := 0) (by rw [cutRoute_shieldF]; decide)
    ⟨by decide, le_rfl, by rw [rv_zero shieldF]; decide⟩ le_rfl le_rfl (by decide)
    (rv_zero shieldF)

/-- **Row 35, assembled partial Claim 3.15 on `shieldF` (non-vacuity)**: indices
`(u₀, m₀, v₀) = (1, 2, 2)` with the typed seam and the run `R_{0..1} = P_{1..2}`. -/
example := claim315_partial shieldF pathF_anchored rfl (by decide) domF translatedRouteInD_F cleanF

/-- **Row 35, Claim 3.15 (non-vacuity)** on `shieldF`. -/
example := claim315 shieldF pathF_anchored rfl (by decide) domF translatedRouteInD_F cleanF

end RouteExampleF
end MRW20
end Tile
