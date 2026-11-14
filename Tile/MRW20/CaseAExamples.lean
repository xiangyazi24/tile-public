/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.InductionExamples

/-!
# Non-vacuity for MRW20 row 36h (Case A): the five-node fixture

The system of `ShieldExample` (one tile type `U` with glue on every face, seed `U@(−1,0)`,
temperature one) and the five-node path `(0,0),(1,0),(2,0),(2,1),(3,1)`
(reading the source analysis, a prefix of the D5-3 path).

* `shieldA`: `(0, 1, 3)` is a shield, pumping vector `w = (1,0)`;
* `domA`: the dominant index is `m₀ = 2`;
* `stateA`: `(u, m, v) = (1, 2, 2)` with `f₀ = initialCurve P 2` is an ordinary state;
* `extA`: its extremal contact is `(b, t, m') = (1, 1, 2)`, so `m' = m` (Case A);
* `pumpsA`: `IsShield.caseA_pumps` with every hypothesis discharged.
-/

namespace Tile
namespace MRW20
namespace ShieldExample

open Geometry Geometry.Planar ATAM ATAM.Paths

/-- The five-node Case A path. -/
def pathA : TypedPath 2 sysE.glue.interactionLaw where
  nodes := [(pos2 0 0, uTile), (pos2 1 0, uTile), (pos2 2 0, uTile), (pos2 2 1, uTile),
    (pos2 3 1, uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.isChain_singleton _))))
    · simpa using step_east (pos2 (-1) 0) 0 0
    · simpa using step_east (pos2 (-1) 0) 1 0
    · simpa using step_north (pos2 (-1) 0) 2 0
    · simpa using step_east (pos2 (-1) 0) 2 1

theorem pathA_anchored : SeedAnchored sysE (pos2 (-1) 0, uTile) pathA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 (-1) 0) uTile (pos2 (-1) 0) = some uTile
    exact System.SingletonRoot.raw_root _ uTile
  · simpa [pathA, TypedPath.head] using step_east (pos2 (-1) 0) (-1) 0
  · intro n hn
    simp only [pathA, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_singleton_self _
  · intro n hn
    simp only [pathA, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; refine vacantG _ _ ?_; decide)

theorem pathA_producible : ProduciblePath sysE pathA := ⟨_, pathA_anchored⟩

theorem pA0 : pathPos pathA 0 = pos2 0 0 := rfl
theorem pA1 : pathPos pathA 1 = pos2 1 0 := rfl
theorem pA2 : pathPos pathA 2 = pos2 2 0 := rfl
theorem pA3 : pathPos pathA 3 = pos2 2 1 := rfl
theorem pA4 : pathPos pathA 4 = pos2 3 1 := rfl

/-! ### Micro geometry: every obstacle and every micro point of `E[P]` lies on three runs -/

/-- The three straight runs of `E[P] ∪ {anchor}` at scale four. -/
def RunsA (x : Point) : Prop :=
  (x.2 = 0 ∧ -4 ≤ x.1 ∧ x.1 ≤ 8) ∨ (x.1 = 8 ∧ 0 ≤ x.2 ∧ x.2 ≤ 4) ∨
    (x.2 = 4 ∧ 8 ≤ x.1 ∧ x.1 ≤ 12)

theorem bondA_runs {a : ℕ} (ha : a < 4) {x : Point}
    (hx : SegmentHits (pathPos pathA a, pathPos pathA (a + 1)) x) : RunsA x := by
  unfold RunsA
  interval_cases a <;>
    simp [SegmentHits, OnSegment, scale4Position, pA0, pA1, pA2, pA3, pA4] at hx <;> omega

theorem obstaclesA_runs {s : Segment} (hs : s ∈ obstacles sysE pathA) {x : Point}
    (hx : SegmentHits s x) : RunsA x := by
  rcases hs with (hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩
  · change s ∈ [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0), (pos2 2 0, pos2 2 1),
      (pos2 2 1, pos2 3 1)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    unfold RunsA
    rcases hs with rfl | rfl | rfl | rfl <;>
      simp [SegmentHits, OnSegment, scale4Position] at hx <;> omega
  · rw [rootSystem_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [rootSystem_support, Set.mem_singleton_iff] at h2
    have hs : s = (pos2 0 0, pos2 (-1) 0) := Prod.ext h1 h2
    subst hs
    unfold RunsA
    simp [SegmentHits, OnSegment, scale4Position] at hx
    omega

theorem embA_runs {t : ℕ} (ht : t ≤ 15) : RunsA (embPt pathA t) :=
  bondA_runs (a := t / 4) (by omega) (embPt_box pathA (by simp [pathA]; omega))

/-- `E[P_{1..2}]`: the micro points `t = 4, …, 8` are `(t, 0)`. -/
theorem embA_row0 {t : ℕ} (h1 : 4 ≤ t) (h2 : t ≤ 8) : embPt pathA t = ((t : ℤ), 0) := by
  interval_cases t <;> decide

/-! ### The shield `(0, 1, 3)` -/

theorem eastA (a : ℕ) (ha : a = 0 ∨ a = 1) : GluePoints pathA a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [pathA]; omega, ?_⟩
  rcases ha with rfl | rfl <;> decide

theorem shieldA : IsShield sysE pathA 0 1 3 where
  lt_ij := by decide
  le_jk := by decide
  lt_len := by simp [pathA]
  east_i := eastA 0 (Or.inl rfl)
  east_j := eastA 1 (Or.inr rfl)
  same_glue := rfl
  vis_i := by
    refine ⟨by simp [pathA], fun s hs x hx hhit => ?_⟩
    have hr := (onOpenRay_south_iff _ _).mp hx
    have hR := obstaclesA_runs hs hhit
    simp [scale4Midpoint, pA0, pA1, pA2, pA3, pA4] at hr
    unfold RunsA at hR
    omega
  vis_j := by
    refine ⟨by simp [pathA], fun s hs x hx hhit => ?_⟩
    have hr := (onOpenRay_south_iff _ _).mp hx
    have hR := obstaclesA_runs hs hhit
    simp [scale4Midpoint, pA0, pA1, pA2, pA3, pA4] at hr
    unfold RunsA at hR
    omega
  vis_k := by
    refine ⟨by simp [pathA], fun s hs x hx hhit => ?_⟩
    have hr := (onOpenRay_north_iff _ _).mp hx
    have hR := obstaclesA_runs hs hhit
    simp [scale4Midpoint, pA0, pA1, pA2, pA3, pA4] at hr
    unfold RunsA at hR
    omega
  clear := by
    intro a _ hak x hx hhit
    have hr := (onOpenRay_north_iff _ _).mp hx
    have hR := bondA_runs (by omega) hhit
    simp [shieldBase, glueMid, scale4Midpoint, pA0, pA1, pA2, pA3, pA4] at hr
    unfold RunsA at hR
    omega

/-- The dominant index is `m₀ = 2`. -/
theorem domA : IsDominant pathA 0 1 3 2 where
  eligible := ⟨by decide, by decide, by decide, by decide⟩
  lowest := by
    intro a ha
    have := ha.lo; have := ha.hi
    interval_cases a <;> decide
  eastmost := by
    intro a ha
    have := ha.lo; have := ha.hi
    interval_cases a <;> decide

/-! ### The ordinary state `(1, 2, 2)` with `f₀ = initialCurve P 2` -/

theorem shiftA : shiftPt pathA 0 1 1 = (4, 0) := by
  simp [shiftPt, pA0, pA1, pA2, pA3, pA4]

/-- The cut `c` of `(0, 1, 3)`: the micro points of `E[P]` (the three runs), the south tail
on `x = 2` and the north tail on `x = 10`. -/
theorem cutA {x : Point} (hon : shieldA.cut.OnCut x) :
    RunsA x ∨ (x.1 = 2 ∧ x.2 < 0) ∨ (x.1 = 10 ∧ 4 < x.2) := by
  rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
  · left
    rw [← he]
    exact embA_runs (by omega)
  · right; left
    rw [onOpenRay_vert_iff, positionPath_vertexAt pathA (by simp [pathA]),
      positionPath_vertexAt pathA (by simp [pathA])] at hr
    simp [scale4Midpoint, pathPos, pathNode, pathA, AxisSign.coefficient] at hr
    omega
  · right; right
    rw [onOpenRay_vert_iff, positionPath_vertexAt pathA (by simp [pathA]),
      positionPath_vertexAt pathA (by simp [pathA])] at hr
    simp [scale4Midpoint, pathPos, pathNode, pathA, AxisSign.coefficient] at hr
    omega

/-- A point of row zero on the runs lies at `x ≤ 8`. -/
theorem runsA_row0 {x : Point} (h : RunsA x) (h0 : x.2 = 0) : x.1 ≤ 8 := by
  unfold RunsA at h
  omega

theorem contactA : StateContact shieldA 1 2 2 (initialCurve pathA 2) where
  lo := le_rfl
  um := by decide
  mv := le_rfl
  hi := by decide
  shift := by decide
  typed := rfl
  cut_once := by
    rintro x ⟨t, h1, h2, rfl⟩ hon
    rw [shiftA] at hon ⊢
    rw [embA_row0 (by omega) (by omega)] at hon ⊢
    have ht : t = 4 := by
      rcases cutA hon with hR | hr | hr
      · have := runsA_row0 hR (by simp)
        simp only [Prod.fst_add, Prod.snd_add] at this
        omega
      · simp only [Prod.fst_add, Prod.snd_add] at hr
        omega
      · simp only [Prod.fst_add, Prod.snd_add] at hr
        omega
    subst ht
    simp [scale4Position, pA2]
  bdry_once := by
    rintro x ⟨t, h1, h2, rfl⟩ hb
    rw [shiftA] at hb ⊢
    rw [embA_row0 (by omega) (by omega)] at hb ⊢
    have ht : t = 4 := by
      rcases hb with ⟨z, -, hz⟩ | ⟨t', h1', h2', he⟩ | hr
      · have := congrArg Prod.fst hz
        simp [initialCurve, pA0, pA1, pA2, pA3, pA4] at this
        omega
      · have hR := embA_runs (t := t') (by omega)
        rw [he] at hR
        have := runsA_row0 hR (by simp)
        simp only [Prod.fst_add, Prod.snd_add] at this
        omega
      · have := ((onOpenRay_north_iff _ _).mp hr).2
        simp [glueMid, scale4Midpoint, pA0, pA1, pA2, pA3, pA4] at this
    subst ht
    simp [scale4Position, pA2]

/-- **Case A non-vacuity**: `(1, 2, 2, f₀)` is an ordinary state of the five-node fixture. -/
theorem stateA : OrdinaryState shieldA 2 1 2 2 0 0 (initialCurve pathA 2) :=
  ⟨shieldA.initial_partialState domA, contactA⟩

/-- The extremal contact of `stateA` is `(b, t, m') = (1, 1, 2)`: `P₁ + w = P₂`, so `m' = m`. -/
theorem extA : ExtremalContact pathA 0 1 3 1 2 1 1 2 where
  cand := ⟨le_rfl, by decide, le_rfl, by decide, by decide, by decide⟩
  max := by
    rintro a t q ⟨h1, h2, h3, h4, h5, e⟩
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0 e1
    interval_cases a <;> interval_cases q <;>
      simp [pA0, pA1, pA2, pA3, pA4] at e0 e1 <;> omega

theorem tempA : sysE.TemperatureOne := rfl

/-- **Row 36h on the five-node fixture**: `caseA_pumps` with every hypothesis discharged. -/
theorem pumpsA : PumpsWithVector sysE pathA 0 1 :=
  shieldA.caseA_pumps tempA pathA_anchored domA stateA extA rfl

end ShieldExample
end MRW20
end Tile
