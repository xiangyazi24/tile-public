/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.WorkspaceExamples
import Tile.MRW20.ShieldLemmaProof

/-!
# Non-vacuity for MRW20 row 36 on the fixture D5-3 (variant W)

The system of `ShieldExample` (one tile type `U` with glue on every face, seed `U@(−1,0)`,
temperature one) and the twelve-tile path
`(0,0),(1,0),(2,0),(2,1),(3,1),(3,2),(3,3),(4,3),(5,3),(6,3),(6,4),(5,4)` (D5-3, variant W,
r05-dot:173–184, reading the source analysis §0–§2, §5.1).

* `shieldG`: `(0, 3, 10)` is a shield, pumping vector `w = (2,1)`;
* `domG`: the dominant index is `m₀ = 2` (eligible set `{1, 2, 4}`, `H₄ = −2, −6, −2`);
* `stateG`: `(u, m, v) = (1, 2, 4)` with `f₀ = L_2^←` is an ordinary state (H1–H4);
* `extG`: its extremal contact is `(a, t, m') = (1, 1, 4)` (Case B).

Every theorem of rows 36b–36i that takes an ordinary state is applied below with all
hypotheses discharged.  Case A (`caseA_pumps`, hypothesis `m' = m`) has no witness on D5-3
(the source analysis §5.3).
-/

namespace Tile
namespace MRW20
namespace ShieldExample

open Geometry Geometry.Planar ATAM ATAM.Paths

theorem step_north (r : Position 2) (x y : ℤ) :
    PositiveRouteStep (rootSystem r).glue.interactionLaw (pos2 x y, uTile)
      (pos2 x (y + 1), uTile) := by
  refine ⟨south, ?_, ?_⟩
  · funext k; fin_cases k <;> simp [pos2, Position.translate, south, Direction.step,
      AxisSign.coefficient]
  · simp [bondStrength, rootSystem, uTile, GluePhysics.interactionLaw, GluePhysics.bond]

/-- D5-3, variant W. -/
def pathG : TypedPath 2 sysE.glue.interactionLaw where
  nodes := [(pos2 0 0, uTile), (pos2 1 0, uTile), (pos2 2 0, uTile), (pos2 2 1, uTile),
    (pos2 3 1, uTile), (pos2 3 2, uTile), (pos2 3 3, uTile), (pos2 4 3, uTile),
    (pos2 5 3, uTile), (pos2 6 3, uTile), (pos2 6 4, uTile), (pos2 5 4, uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _)))))))))))
    · simpa using step_east (pos2 (-1) 0) 0 0
    · simpa using step_east (pos2 (-1) 0) 1 0
    · simpa using step_north (pos2 (-1) 0) 2 0
    · simpa using step_east (pos2 (-1) 0) 2 1
    · simpa using step_north (pos2 (-1) 0) 3 1
    · simpa using step_north (pos2 (-1) 0) 3 2
    · simpa using step_east (pos2 (-1) 0) 3 3
    · simpa using step_east (pos2 (-1) 0) 4 3
    · simpa using step_east (pos2 (-1) 0) 5 3
    · simpa using step_north (pos2 (-1) 0) 6 3
    · simpa using step_west (pos2 (-1) 0) 6 4

theorem vacantG (a b : ℤ) (ha : a ≠ -1) :
    Configuration.Vacant sysE.seedState.1 (pos2 a b) :=
  System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 a b) uTile (pos2_ne ha)

theorem pathG_anchored : SeedAnchored sysE (pos2 (-1) 0, uTile) pathG := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 (-1) 0) uTile (pos2 (-1) 0) = some uTile
    exact System.SingletonRoot.raw_root _ uTile
  · simpa [pathG, TypedPath.head] using step_east (pos2 (-1) 0) (-1) 0
  · intro n hn
    simp only [pathG, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_singleton_self _
  · intro n hn
    simp only [pathG, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; refine vacantG _ _ ?_; decide)

theorem pathG_producible : ProduciblePath sysE pathG := ⟨_, pathG_anchored⟩

theorem tempG : sysE.TemperatureOne := rfl

theorem pG0 : pathPos pathG 0 = pos2 0 0 := rfl
theorem pG1 : pathPos pathG 1 = pos2 1 0 := rfl
theorem pG2 : pathPos pathG 2 = pos2 2 0 := rfl
theorem pG3 : pathPos pathG 3 = pos2 2 1 := rfl
theorem pG4 : pathPos pathG 4 = pos2 3 1 := rfl
theorem pG5 : pathPos pathG 5 = pos2 3 2 := rfl
theorem pG6 : pathPos pathG 6 = pos2 3 3 := rfl
theorem pG7 : pathPos pathG 7 = pos2 4 3 := rfl
theorem pG8 : pathPos pathG 8 = pos2 5 3 := rfl
theorem pG9 : pathPos pathG 9 = pos2 6 3 := rfl
theorem pG10 : pathPos pathG 10 = pos2 6 4 := rfl
theorem pG11 : pathPos pathG 11 = pos2 5 4 := rfl

/-! ### Micro geometry: every obstacle and every micro point of `E[P]` lies on seven runs -/

/-- The seven straight runs of `E[P] ∪ {anchor}` at scale four. -/
def RunsG (x : Point) : Prop :=
  (x.2 = 0 ∧ -4 ≤ x.1 ∧ x.1 ≤ 8) ∨ (x.1 = 8 ∧ 0 ≤ x.2 ∧ x.2 ≤ 4) ∨
    (x.2 = 4 ∧ 8 ≤ x.1 ∧ x.1 ≤ 12) ∨ (x.1 = 12 ∧ 4 ≤ x.2 ∧ x.2 ≤ 12) ∨
    (x.2 = 12 ∧ 12 ≤ x.1 ∧ x.1 ≤ 24) ∨ (x.1 = 24 ∧ 12 ≤ x.2 ∧ x.2 ≤ 16) ∨
    (x.2 = 16 ∧ 20 ≤ x.1 ∧ x.1 ≤ 24)

theorem bondG_runs {a : ℕ} (ha : a < 11) {x : Point}
    (hx : SegmentHits (pathPos pathG a, pathPos pathG (a + 1)) x) : RunsG x := by
  unfold RunsG
  interval_cases a <;>
    simp [SegmentHits, OnSegment, scale4Position, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9,
        pG10, pG11] at hx <;> omega

theorem obstaclesG_runs {s : Segment} (hs : s ∈ obstacles sysE pathG) {x : Point}
    (hx : SegmentHits s x) : RunsG x := by
  rcases hs with (hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩
  · change s ∈ [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0), (pos2 2 0, pos2 2 1),
      (pos2 2 1, pos2 3 1), (pos2 3 1, pos2 3 2), (pos2 3 2, pos2 3 3), (pos2 3 3, pos2 4 3),
      (pos2 4 3, pos2 5 3), (pos2 5 3, pos2 6 3), (pos2 6 3, pos2 6 4),
      (pos2 6 4, pos2 5 4)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    unfold RunsG
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SegmentHits, OnSegment, scale4Position] at hx <;> omega
  · rw [rootSystem_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [rootSystem_support, Set.mem_singleton_iff] at h2
    have hs : s = (pos2 0 0, pos2 (-1) 0) := Prod.ext h1 h2
    subst hs
    unfold RunsG
    simp [SegmentHits, OnSegment, scale4Position] at hx
    omega

/-- The micro point `t` of `E[P]` lies on its bond. -/
theorem embPt_box {law : Model.InteractionLaw (GluePort Unit)} (P : TypedPath 2 law) {t : ℕ}
    (ht : t / 4 + 1 < P.nodes.length) :
    SegmentHits (pathPos P (t / 4), pathPos P (t / 4 + 1)) (embPt P t) := by
  have e := embPt_bond P ht (l := t % 4) (by omega)
  rw [Nat.div_add_mod] at e
  rw [e]
  have hadj := pathPos_adjacent P ht
  have hl : ((t % 4 : ℕ) : ℤ) ≤ 4 := by omega
  have hl0 : (0 : ℤ) ≤ ((t % 4 : ℕ) : ℤ) := by positivity
  unfold SegmentHits OnSegment segPt scale4Position
  dsimp only
  rcases adjacent_coords hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rw [h0, h1] <;> ring_nf <;> omega

theorem embG_runs {t : ℕ} (ht : t ≤ 43) : RunsG (embPt pathG t) :=
  bondG_runs (a := t / 4) (by omega) (embPt_box pathG (by simp [pathG]; omega))

/-- `E[P_{1..2}]`: row `0` from `x = 4` to `8`, or the point `(8,0)` read on bond `2`. -/
theorem embG_low {t : ℕ} (h1 : 4 ≤ t) (h2 : t ≤ 8) :
    ((embPt pathG t).2 = 0 ∧ 4 ≤ (embPt pathG t).1 ∧ (embPt pathG t).1 ≤ 8) ∨
      ((embPt pathG t).1 = 8 ∧ 0 ≤ (embPt pathG t).2 ∧ (embPt pathG t).2 ≤ 4) := by
  have hb := embPt_box pathG (t := t) (by simp [pathG]; omega)
  obtain ⟨n, hn⟩ : ∃ n, t / 4 = n := ⟨_, rfl⟩
  rw [hn] at hb
  have hn1 : 1 ≤ n := by omega
  have hn2 : n ≤ 2 := by omega
  interval_cases n <;>
    simp [SegmentHits, OnSegment, scale4Position, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9,
        pG10, pG11] at hb <;> omega

/-! ### The shield `(0, 3, 10)` -/

theorem eastG (a : ℕ) (ha : a = 0 ∨ a = 3) : GluePoints pathG a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [pathG]; omega, ?_⟩
  rcases ha with rfl | rfl <;> decide

theorem shieldG : IsShield sysE pathG 0 3 10 where
  lt_ij := by decide
  le_jk := by decide
  lt_len := by simp [pathG]
  east_i := eastG 0 (Or.inl rfl)
  east_j := eastG 3 (Or.inr rfl)
  same_glue := rfl
  vis_i := by
    refine ⟨by simp [pathG], fun s hs x hx hhit => ?_⟩
    have hr := (onOpenRay_south_iff _ _).mp hx
    have hR := obstaclesG_runs hs hhit
    simp [scale4Midpoint, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11] at hr
    unfold RunsG at hR
    omega
  vis_j := by
    refine ⟨by simp [pathG], fun s hs x hx hhit => ?_⟩
    have hr := (onOpenRay_south_iff _ _).mp hx
    have hR := obstaclesG_runs hs hhit
    simp [scale4Midpoint, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11] at hr
    unfold RunsG at hR
    omega
  vis_k := by
    refine ⟨by simp [pathG], fun s hs x hx hhit => ?_⟩
    have hr := (onOpenRay_north_iff _ _).mp hx
    have hR := obstaclesG_runs hs hhit
    simp [scale4Midpoint, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11] at hr
    unfold RunsG at hR
    omega
  clear := by
    intro a _ hak x hx hhit
    have hr := (onOpenRay_north_iff _ _).mp hx
    have hR := bondG_runs (by omega) hhit
    simp [shieldBase, glueMid, scale4Midpoint, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9,
        pG10, pG11] at hr
    unfold RunsG at hR
    omega

/-- The dominant index is `m₀ = 2`. -/
theorem domG : IsDominant pathG 0 3 10 2 where
  eligible := ⟨by decide, by decide, by decide, by decide⟩
  lowest := by
    intro a ha
    have := ha.lo; have := ha.hi
    interval_cases a <;> decide
  eastmost := by
    intro a ha
    have := ha.lo; have := ha.hi
    interval_cases a <;> decide

/-! ### The ordinary state `(1, 2, 4)` with `f₀ = L_2^←` -/

theorem shiftG : shiftPt pathG 0 3 1 = (8, 4) := by
  simp [shiftPt, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11]

/-- The cut `c` of `(0, 3, 10)`: the micro points of `E[P]` (the seven runs), the south tail
on `x = 2` and the north tail on `x = 22`. -/
theorem cutG {x : Point} (hon : shieldG.cut.OnCut x) :
    RunsG x ∨ (x.1 = 2 ∧ x.2 < 0) ∨ (x.1 = 22 ∧ 16 < x.2) := by
  rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
  · left
    rw [← he]
    exact embG_runs (by omega)
  · right; left
    rw [onOpenRay_vert_iff, positionPath_vertexAt pathG (by simp [pathG]),
      positionPath_vertexAt pathG (by simp [pathG])] at hr
    simp [scale4Midpoint, pathPos, pathNode, pathG, AxisSign.coefficient] at hr
    omega
  · right; right
    rw [onOpenRay_vert_iff, positionPath_vertexAt pathG (by simp [pathG]),
      positionPath_vertexAt pathG (by simp [pathG])] at hr
    simp [scale4Midpoint, pathPos, pathNode, pathG, AxisSign.coefficient] at hr
    omega

/-- The only point of `E[P_{1..2}] + w` that lies on the runs is `(12, 4) = 4·P₄`. -/
theorem transG_meet {t : ℕ} (h1 : 4 ≤ t) (h2 : t ≤ 8)
    (hR : RunsG (embPt pathG t + (8, 4))) :
    embPt pathG t + (8, 4) = scale4Position (pathPos pathG 4) := by
  have hl := embG_low h1 h2
  unfold RunsG at hR
  simp only [Prod.fst_add, Prod.snd_add] at hR
  have e4 : scale4Position (pathPos pathG 4) = (12, 4) := by
    simp [scale4Position, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11]
  rw [e4]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem contactG : StateContact shieldG 1 2 4 (initialCurve pathG 2) where
  lo := le_rfl
  um := by decide
  mv := by decide
  hi := by decide
  shift := by decide
  typed := rfl
  cut_once := by
    rintro x ⟨t, h1, h2, rfl⟩ hon
    rw [shiftG] at hon ⊢
    rcases cutG hon with hR | hr | hr
    · exact transG_meet (by omega) (by omega) hR
    · have := embG_low (t := t) (by omega) (by omega)
      simp only [Prod.fst_add, Prod.snd_add] at hr
      omega
    · have := embG_low (t := t) (by omega) (by omega)
      simp only [Prod.fst_add, Prod.snd_add] at hr
      omega
  bdry_once := by
    rintro x ⟨t, h1, h2, rfl⟩ hb
    rw [shiftG] at hb ⊢
    have hl := embG_low (t := t) (by omega) (by omega)
    rcases hb with ⟨z, -, hz⟩ | ⟨t', h1', h2', he⟩ | hr
    · have := congrArg Prod.fst hz
      simp [initialCurve, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11] at this
      omega
    · have hR := embG_runs (t := t') (by omega)
      rw [he] at hR
      exact transG_meet (by omega) (by omega) hR
    · have := ((onOpenRay_north_iff _ _).mp hr).2
      simp [glueMid, scale4Midpoint, pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11]
          at this
      omega

/-- **Row 36 non-vacuity**: `(1, 2, 4, f₀)` is an ordinary state of D5-3 W (the source analysis
§2). -/
theorem stateG : OrdinaryState shieldG 2 1 2 4 0 0 (initialCurve pathG 2) :=
  ⟨shieldG.initial_partialState domG, contactG⟩

/-- **Row 36e on D5-3 W**: the extremal contact of `stateG` is `(1, 1, 4)`, `P₁ + w = P₄`
(the source analysis §5.1). -/
theorem extG : ExtremalContact pathG 0 3 10 1 2 1 1 4 where
  cand := ⟨le_rfl, by decide, le_rfl, by decide, by decide, by decide⟩
  max := by
    rintro a t q ⟨h1, h2, h3, h4, h5, e⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
    interval_cases a <;> interval_cases q <;>
      simp [pG0, pG1, pG2, pG3, pG4, pG5, pG6, pG7, pG8, pG9, pG10, pG11] at e0 e1 <;> omega

/-! ### The consumers -/

/-- Row 36b: the initial state from its row-35 contact. -/
example : PumpsWithVector sysE pathG 0 3 ∨
    ∃ u₀ v₀, OrdinaryState shieldG 2 u₀ 2 v₀ 0 0 (initialCurve pathG 2) :=
  shieldG.initial_state tempG pathG_anchored domG (Or.inl ⟨1, 4, contactG⟩)

/-- Rows 36d, 36f, 36g on `stateG`. -/
example := shieldG.side_facts domG stateG
example := shieldG.confinement domG stateG extG
example : 2 ≤ 4 ∧ 4 ≤ 4 := shieldG.next_index_monotone domG stateG extG

/-- Row 36i: Case B (`m = 2 < m' = 4`): H1′–H3′ of the translated curve at `m' = 4`. -/
example : PartialState shieldG 2 4 (0 + 1) (caseBCutoff 1 2 0) (caseBCurve pathG 0 3 1 2 1
    (initialCurve pathG 2)) :=
  shieldG.caseB_partialState domG stateG extG (by decide)

/-- Row 36, the macro step at `stateG`: every hypothesis except the row-36j reset is
discharged. -/
example (hreset : CaseBReset shieldG 2) : MacroTransition shieldG 2 2 :=
  shieldG.ordinary_state_macro_step tempG pathG_anchored domG hreset stateG

end ShieldExample
end MRW20
end Tile
