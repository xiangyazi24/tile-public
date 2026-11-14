/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Errata.ProofSteps
import Mathlib.Tactic.Linarith

/-!
Kernel checks for MRW20-S02, MRW20-S05 and MRW20-S18. Checked 2026-11-11 (controller, realplane stage): 20 theorems,
standard axioms. controller fixes: explicit adjacency chain for `s05Path`, `pathNode` unfolding.
-/

namespace Tile.MRW20.ErrataProofSteps

open Geometry Geometry.Planar ATAM ATAM.Paths

/-! ## MRW20-S02: the literal obstacle set omits the anchor bond -/

/-- The compiled `ShieldExample` anchor segment lies in repaired `O(P,σ)`
but not in the paper's literal footnote-8 obstacle set. -/
theorem s02_anchor_obstacle_omitted :
    (pos2 0 0, pos2 (-1) 0) ∈
        obstacles ShieldExample.sysE ShieldExample.pathE ∧
      (pos2 0 0, pos2 (-1) 0) ∉
        literalObstacles ShieldExample.sysE ShieldExample.pathE :=
  ShieldExample.anchor_mem

/-- Hence the literal and repaired obstacle sets are not equal. -/
theorem s02_literal_obstacles_differ :
    literalObstacles ShieldExample.sysE ShieldExample.pathE ≠
      obstacles ShieldExample.sysE ShieldExample.pathE := by
  intro h
  exact ShieldExample.anchor_mem.2 (by
    rw [h]
    exact ShieldExample.anchor_mem.1)

/-! ## MRW20-S05: simplicity does not strictly order source abscissae -/

private theorem s05AdjacentPos
    {a b c d : ℤ} (h : UnitStep (a, b) (c, d)) :
    Adjacent (pos2 a b) (pos2 c d) :=
  unitStep_ofPosition_iff.mp (by
    simpa [Point.ofPosition, pos2] using h)

/-- A simple path with east bonds at indices `0` and `4`, whose source
vertices both have abscissa zero. -/
def s05Path : LatticePath 2 where
  vertices :=
    [pos2 0 0, pos2 1 0, pos2 1 1,
      pos2 0 1, pos2 0 2, pos2 1 2]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons (s05AdjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (s05AdjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (s05AdjacentPos (by decide)) ?_
    refine List.IsChain.cons_cons (s05AdjacentPos (by decide)) ?_
    exact List.IsChain.cons_cons (s05AdjacentPos (by decide)) (List.IsChain.singleton _)
  nodup := by decide

/-- The literal S05 inference from simplicity is false. -/
theorem s05_printed_simplicity_inference_false :
    0 < 4 ∧
      s05Path.vertexAt 1 0 = s05Path.vertexAt 0 0 + 1 ∧
      s05Path.vertexAt 5 0 = s05Path.vertexAt 4 0 + 1 ∧
      ¬ s05Path.vertexAt 0 0 < s05Path.vertexAt 4 0 := by
  norm_num [s05Path, LatticePath.vertexAt, pos2]

/-! ## MRW20-S18: the proposed `P_{i+1}` ray witness can start above `lᶦ(0)` -/

/-- The one-all-glue temperature-one system with seed at `(-1,0)`. -/
abbrev s18System : System 2 Unit :=
  ShieldExample.rootSystem (pos2 (-1) 0)

/-- The south step needed by the S18 path. -/
theorem s18_step_south (x y : ℤ) :
    PositiveRouteStep s18System.glue.interactionLaw
      (pos2 x y, ShieldExample.uTile)
      (pos2 x (y - 1), ShieldExample.uTile) := by
  refine ⟨north, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [s18System, pos2, Position.translate, north,
        Direction.step, AxisSign.coefficient]
  · simp [bondStrength, s18System, ShieldExample.rootSystem,
      ShieldExample.uTile, GluePhysics.interactionLaw,
      GluePhysics.bond]

/-- The ledger fixture
`(0,0),(1,0),(1,-1),(2,-1),(3,-1)`. -/
def s18Path : TypedPath 2 s18System.glue.interactionLaw where
  nodes :=
    [(pos2 0 0, ShieldExample.uTile),
      (pos2 1 0, ShieldExample.uTile),
      (pos2 1 (-1), ShieldExample.uTile),
      (pos2 2 (-1), ShieldExample.uTile),
      (pos2 3 (-1), ShieldExample.uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by decide, ?_⟩
    refine List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_
        (List.IsChain.cons_cons ?_
          (List.IsChain.cons_cons ?_ (List.isChain_singleton _))))
    · simpa [s18System] using
        ShieldExample.step_east (pos2 (-1) 0) 0 0
    · exact s18_step_south 1 0
    · simpa [s18System] using
        ShieldExample.step_east (pos2 (-1) 0) 1 (-1)
    · simpa [s18System] using
        ShieldExample.step_east (pos2 (-1) 0) 2 (-1)

/-- The concrete path is seed-anchored and therefore producible. -/
theorem s18_path_anchored :
    SeedAnchored s18System
      (pos2 (-1) 0, ShieldExample.uTile) s18Path := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw
      (pos2 (-1) 0) ShieldExample.uTile (pos2 (-1) 0) =
        some ShieldExample.uTile
    exact System.SingletonRoot.raw_root _ ShieldExample.uTile
  · simpa [s18Path, TypedPath.head, s18System] using
      ShieldExample.step_east (pos2 (-1) 0) (-1) 0
  · intro n hn
    simp only [s18Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_singleton_self _
  · intro n hn
    simp only [s18Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 0 0)
        ShieldExample.uTile (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 1 0)
        ShieldExample.uTile (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 1 (-1))
        ShieldExample.uTile (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 2 (-1))
        ShieldExample.uTile (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 3 (-1))
        ShieldExample.uTile (ShieldExample.pos2_ne (by decide))

theorem s18_producible : ProduciblePath s18System s18Path :=
  ⟨_, s18_path_anchored⟩

/-- Every repaired obstacle is one of the four path bonds or the anchor
bond. The singleton seed contributes no seed--seed unit segment. -/
theorem s18_obstacle_cases {s : Segment}
    (hs : s ∈ obstacles s18System s18Path) :
    s = (pos2 0 0, pos2 1 0) ∨
      s = (pos2 1 0, pos2 1 (-1)) ∨
      s = (pos2 1 (-1), pos2 2 (-1)) ∨
      s = (pos2 2 (-1), pos2 3 (-1)) ∨
      s = (pos2 0 0, pos2 (-1) 0) := by
  rcases hs with ((hs | hs) | hs)
  · change s ∈
      [(pos2 0 0, pos2 1 0),
        (pos2 1 0, pos2 1 (-1)),
        (pos2 1 (-1), pos2 2 (-1)),
        (pos2 2 (-1), pos2 3 (-1))] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · obtain ⟨hadj, hleft, hright⟩ := hs
    change s.1 ∈
      (ShieldExample.rootSystem (pos2 (-1) 0)).seed.support at hleft
    change s.2 ∈
      (ShieldExample.rootSystem (pos2 (-1) 0)).seed.support at hright
    rw [ShieldExample.rootSystem_support, Set.mem_singleton_iff] at hleft hright
    exact absurd (hleft.trans hright.symm) hadj.ne
  · obtain ⟨hhead, -, hseed⟩ := hs
    change s.2 ∈
      (ShieldExample.rootSystem (pos2 (-1) 0)).seed.support at hseed
    rw [ShieldExample.rootSystem_support, Set.mem_singleton_iff] at hseed
    rcases s with ⟨u, v⟩
    simp only [Prod.fst, Prod.snd] at hhead hseed ⊢
    have hu : u = pos2 0 0 := by
      simpa [s18Path, TypedPath.head] using hhead
    subst u
    subst v
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- The south ray of glue zero meets no repaired obstacle. -/
theorem s18_ray_zero_clear {s : Segment} {x : Point}
    (hs : s ∈ obstacles s18System s18Path)
    (hx : OnOpenRay (glueMid s18Path 0) south x) :
    ¬ SegmentHits s x := by
  intro hhit
  have hm : glueMid s18Path 0 = (2, 0) := rfl
  rw [hm, onOpenRay_south_iff] at hx
  rcases s18_obstacle_cases hs with rfl | rfl | rfl | rfl | rfl <;>
    unfold SegmentHits OnSegment scale4Position at hhit <;>
    norm_num [pos2] at hhit <;> omega

/-- The south ray of glue two meets no repaired obstacle. -/
theorem s18_ray_two_clear {s : Segment} {x : Point}
    (hs : s ∈ obstacles s18System s18Path)
    (hx : OnOpenRay (glueMid s18Path 2) south x) :
    ¬ SegmentHits s x := by
  intro hhit
  have hm : glueMid s18Path 2 = (6, -4) := rfl
  rw [hm, onOpenRay_south_iff] at hx
  rcases s18_obstacle_cases hs with rfl | rfl | rfl | rfl | rfl <;>
    unfold SegmentHits OnSegment scale4Position at hhit <;>
    norm_num [pos2] at hhit <;> omega

/-- The north ray of glue three meets no repaired obstacle. -/
theorem s18_ray_three_clear {s : Segment} {x : Point}
    (hs : s ∈ obstacles s18System s18Path)
    (hx : OnOpenRay (glueMid s18Path 3) north x) :
    ¬ SegmentHits s x := by
  intro hhit
  have hm : glueMid s18Path 3 = (10, -4) := rfl
  rw [hm, onOpenRay_north_iff] at hx
  rcases s18_obstacle_cases hs with rfl | rfl | rfl | rfl | rfl <;>
    unfold SegmentHits OnSegment scale4Position at hhit <;>
    norm_num [pos2] at hhit <;> omega

theorem s18_visible_zero_south :
    GlueVisible s18System s18Path 0 south := by
  refine ⟨by simp [s18Path], ?_⟩
  intro s hs x hx
  exact s18_ray_zero_clear hs hx

theorem s18_visible_two_south :
    GlueVisible s18System s18Path 2 south := by
  refine ⟨by simp [s18Path], ?_⟩
  intro s hs x hx
  exact s18_ray_two_clear hs hx

theorem s18_visible_three_north :
    GlueVisible s18System s18Path 3 north := by
  refine ⟨by simp [s18Path], ?_⟩
  intro s hs x hx
  exact s18_ray_three_clear hs hx

theorem s18_east_zero : GluePoints s18Path 0 east := by
  rw [gluePoints_east_iff]
  exact ⟨by simp [s18Path], rfl, rfl⟩

theorem s18_east_two : GluePoints s18Path 2 east := by
  rw [gluePoints_east_iff]
  exact ⟨by simp [s18Path], rfl, rfl⟩

/-- No bond `0 ≤ a < 3` meets the translated open north ray. -/
theorem s18_shield_clear :
    ∀ a, 0 ≤ a → a < 3 → ∀ x,
      OnOpenRay (shieldBase s18Path 0 2 3) north x →
        ¬ SegmentHits (pathPos s18Path a, pathPos s18Path (a + 1)) x := by
  intro a _ ha x hx hhit
  have hb : shieldBase s18Path 0 2 3 = (6, 0) := rfl
  rw [hb, onOpenRay_north_iff] at hx
  interval_cases a <;>
    unfold SegmentHits OnSegment scale4Position at hhit <;>
    norm_num [s18Path, pathPos, pathNode, pos2] at hhit <;> omega

/-- The ledger triple `(0,2,3)` is an actual repaired shield. -/
theorem s18_shield : IsShield s18System s18Path 0 2 3 where
  lt_ij := by decide
  le_jk := by decide
  lt_len := by simp [s18Path]
  east_i := s18_east_zero
  east_j := s18_east_two
  same_glue := rfl
  vis_i := s18_visible_zero_south
  vis_j := s18_visible_two_south
  vis_k := s18_visible_three_north
  clear := s18_shield_clear

/-- **MRW20-S18.** In this producible shield, the vector is
`P₂-P₀=(1,-1)`. A ray of that vector through `P₁=(1,0)`
would start at `(1/2,s)` with `s=1/2`, above the south ray
`l⁰` whose origin has height zero. -/
theorem s18_printed_ray_witness_false :
    ProduciblePath s18System s18Path ∧
      IsShield s18System s18Path 0 2 3 ∧
      ¬ ∃ s t : ℚ,
        s ≤ pathPos s18Path 0 1 ∧ 0 ≤ t ∧
        (pathPos s18Path 1 0 : ℚ) =
          pathPos s18Path 0 0 + 1 / 2 +
            t * (pathPos s18Path 2 0 - pathPos s18Path 0 0) ∧
        (pathPos s18Path 1 1 : ℚ) =
          s + t * (pathPos s18Path 2 1 - pathPos s18Path 0 1) := by
  refine ⟨s18_producible, s18_shield, ?_⟩
  rintro ⟨s, t, hs, ht, hx, hy⟩
  norm_num [s18Path, pathPos, pathNode, pos2] at hs hx hy
  linarith

end Tile.MRW20.ErrataProofSteps
