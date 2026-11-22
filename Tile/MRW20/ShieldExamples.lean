/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Shield

/-!
# Non-vacuity for MRW20 group C-a (rows 12–17)

PLAN v10 §5.11.7 (D10 §D.1 instance): one tile type `U` with glue `g` on every face, seed
`U@(−1,0)`, path `P = (0,0),(1,0),(2,0)`, shield `(0,1,1)`, `v = (1,0)`.  On this instance:

* row 12: every glue of `P` is visible from the north and from the south against the repaired
  obstacle set `O(P,σ)` (which contains the anchor segment `(0,0)–(−1,0)`);
* row 13: `lemma23_east` applies to glues `0, 1`; `lemma23_west` applies to the mirrored instance
  (seed `U@(1,0)`, path `(0,0),(−1,0),(−2,0)`);
* rows 14, 15: `(0,1,1)` is a shield (`j = k`), its cut has a south tail and a north tail, and
  the workspace contains the cut;
* row 14a: `x(P_0 P_1) > 0` follows from the shield;
* row 17: `shield_prefix_wlog` applies (the path is producible).
-/

namespace Tile
namespace MRW20
namespace ShieldExample

open Geometry Geometry.Planar ATAM ATAM.Paths

/-- The tile type `U`: glue `()` on every face. -/
def uTile : TileType 2 (GluePort Unit) := fun _ => some ()

/-- One tile type `U`, glue of strength one, seed `U@r`, temperature one. -/
def rootSystem (r : Position 2) : System 2 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := {uTile}
  seed := System.SingletonRoot.raw r uTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton r
  seed_isAssembly := System.SingletonRoot.raw_isAssembly r uTile
  seed_usesOnly := by
    intro p c hc
    by_cases hp : p = r
    · subst hp
      rw [System.SingletonRoot.raw_root] at hc
      cases hc
      exact Finset.mem_singleton_self _
    · rw [System.SingletonRoot.raw_of_ne uTile hp] at hc
      cases hc
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ r uTile)

theorem rootSystem_support (r : Position 2) : (rootSystem r).seed.support = {r} :=
  System.SingletonRoot.raw_support r uTile

/-- Every pair of horizontally adjacent `U` tiles binds, in both orientations. -/
theorem step_east (r : Position 2) (x y : ℤ) :
    PositiveRouteStep (rootSystem r).glue.interactionLaw (pos2 x y, uTile)
        (pos2 (x + 1) y, uTile) := by
  refine ⟨west, ?_, ?_⟩
  · funext k; fin_cases k <;> simp [pos2, Position.translate, west, Direction.step,
      AxisSign.coefficient]
  · simp [bondStrength, rootSystem, uTile, GluePhysics.interactionLaw, GluePhysics.bond]

theorem step_west (r : Position 2) (x y : ℤ) :
    PositiveRouteStep (rootSystem r).glue.interactionLaw (pos2 x y, uTile)
        (pos2 (x - 1) y, uTile) := by
  refine ⟨east, ?_, ?_⟩
  · funext k; fin_cases k <;> simp [pos2, Position.translate, east, Direction.step,
      AxisSign.coefficient]
  · simp [bondStrength, rootSystem, uTile, GluePhysics.interactionLaw, GluePhysics.bond]

theorem pos2_ne {a b c d : ℤ} (h : a ≠ c) : pos2 a b ≠ pos2 c d := fun e => h (by
  simpa using congrFun e 0)

/-- The seed of the east instance. -/
abbrev sysE : System 2 Unit := rootSystem (pos2 (-1) 0)

/-- `P = (0,0),(1,0),(2,0)`. -/
def pathE : TypedPath 2 sysE.glue.interactionLaw where
  nodes := [(pos2 0 0, uTile), (pos2 1 0, uTile), (pos2 2 0, uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
    · simpa using step_east (pos2 (-1) 0) 0 0
    · simpa using step_east (pos2 (-1) 0) 1 0

theorem pathE_producible : ProduciblePath sysE pathE := by
  refine ⟨(pos2 (-1) 0, uTile), ?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 (-1) 0) uTile (pos2 (-1) 0) = some uTile
    exact System.SingletonRoot.raw_root _ uTile
  · simpa [pathE, TypedPath.head] using step_east (pos2 (-1) 0) (-1) 0
  · intro n hn
    simp only [pathE, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> exact Finset.mem_singleton_self _
  · intro n hn
    simp only [pathE, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 0 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 1 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 2 0) uTile
        (pos2_ne (by decide))

/-- The mirrored seed. -/
abbrev sysW : System 2 Unit := rootSystem (pos2 1 0)

/-- The mirrored path `(0,0),(−1,0),(−2,0)`. -/
def pathW : TypedPath 2 sysW.glue.interactionLaw where
  nodes := [(pos2 0 0, uTile), (pos2 (-1) 0, uTile), (pos2 (-2) 0, uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
    · simpa using step_west (pos2 1 0) 0 0
    · simpa using step_west (pos2 1 0) (-1) 0

/-! ### Every obstacle lies on row `0` -/

theorem row0_not_hits {s : Segment} (hs : s.1 1 = 0 ∧ s.2 1 = 0) {m : Point} (hm : m.2 = 0)
    {e : Direction 2} (he : e = north ∨ e = south) {x : Point} (hx : OnOpenRay m e x) :
    ¬SegmentHits s x := by
  intro hhit
  unfold SegmentHits OnSegment at hhit
  simp only [scale4Position, hs.1, hs.2, mul_zero] at hhit
  have hy : x.2 = 0 := by omega
  rcases he with rfl | rfl
  · have := ((onOpenRay_north_iff _ _).mp hx).2; omega
  · have := ((onOpenRay_south_iff _ _).mp hx).2; omega

theorem obstaclesE_row0 : ∀ s ∈ obstacles sysE pathE, s.1 1 = 0 ∧ s.2 1 = 0 := by
  rintro s ((hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩)
  · change s ∈ [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [rootSystem_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [rootSystem_support, Set.mem_singleton_iff] at h2
    rw [h1, h2]; exact ⟨rfl, rfl⟩

theorem obstaclesW_row0 : ∀ s ∈ obstacles sysW pathW, s.1 1 = 0 ∧ s.2 1 = 0 := by
  rintro s ((hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩)
  · change s ∈ [(pos2 0 0, pos2 (-1) 0), (pos2 (-1) 0, pos2 (-2) 0)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [rootSystem_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [rootSystem_support, Set.mem_singleton_iff] at h2
    rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- Row 12: both glues of `P` are visible from the north and from the south against
`O(P,σ)`. -/
theorem visE (a : ℕ) (ha : a < 2) (e : Direction 2) (he : e = north ∨ e = south) :
    GlueVisible sysE pathE a e := by
  refine ⟨by simp [pathE]; omega, fun s hs x hx => row0_not_hits (obstaclesE_row0 s hs) ?_ he hx⟩
  interval_cases a <;> rfl

theorem visW (a : ℕ) (ha : a < 2) (e : Direction 2) (he : e = north ∨ e = south) :
    GlueVisible sysW pathW a e := by
  refine ⟨by simp [pathW]; omega, fun s hs x hx => row0_not_hits (obstaclesW_row0 s hs) ?_ he hx⟩
  interval_cases a <;> rfl

/-- Row 12: the anchor segment `(0,0)–(−1,0)` belongs to the repaired obstacle set and not to
the literal fn. 8 set. -/
theorem anchor_mem : (pos2 0 0, pos2 (-1) 0) ∈ obstacles sysE pathE ∧
    (pos2 0 0, pos2 (-1) 0) ∉ literalObstacles sysE pathE := by
  have hadj : Adjacent (pos2 0 0) (pos2 (-1) 0) := ⟨west, by
    funext k; fin_cases k <;> simp [pos2, Position.translate, west, Direction.step,
      AxisSign.coefficient]⟩
  refine ⟨Or.inr ⟨rfl, hadj, by rw [rootSystem_support]; rfl⟩, ?_⟩
  rintro (hs | ⟨-, h1, -⟩)
  · change _ ∈ [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
    rcases hs with ⟨-, h⟩ | ⟨h, -⟩ <;> exact pos2_ne (by decide) h
  · rw [rootSystem_support, Set.mem_singleton_iff] at h1
    exact pos2_ne (by decide) h1

theorem lastE : GlueVisible sysE pathE (pathE.nodes.length - 2) north :=
    visE 1 (by decide) _ (Or.inl rfl)
theorem lastW : GlueVisible sysW pathW (pathW.nodes.length - 2) north :=
    visW 1 (by decide) _ (Or.inl rfl)

theorem eastE (a : ℕ) (ha : a < 2) : GluePoints pathE a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [pathE]; omega, ?_⟩
  interval_cases a <;> decide

theorem westW (a : ℕ) (ha : a < 2) : GluePoints pathW a west := by
  rw [gluePoints_west_iff]
  refine ⟨by simp [pathW]; omega, ?_⟩
  interval_cases a <;> decide

/-- Row 13 non-vacuity (east): all hypotheses of `lemma23_east` hold for glues `0, 1`. -/
example : 0 < 1 ∧ GluePoints pathE 1 east :=
  lemma23_east sysE pathE lastE (visE 0 (by decide) _ (Or.inr rfl))
      (visE 1 (by decide) _ (Or.inr rfl))
    (eastE 0 (by decide)) (by decide)

/-- Row 13 non-vacuity (west): all hypotheses of `lemma23_west` hold for glues `0, 1` of the
mirrored instance. -/
example : 0 < 1 ∧ GluePoints pathW 1 west :=
  lemma23_west sysW pathW lastW (visW 0 (by decide) _ (Or.inr rfl))
      (visW 1 (by decide) _ (Or.inr rfl))
    (westW 0 (by decide)) (by decide)

/-- Row 14: `(0, 1, 1)` is a shield of `P` (`j = k`). -/
theorem shieldE : IsShield sysE pathE 0 1 1 where
  lt_ij := by decide
  le_jk := le_rfl
  lt_len := by simp [pathE]
  east_i := eastE 0 (by decide)
  east_j := eastE 1 (by decide)
  same_glue := rfl
  vis_i := visE 0 (by decide) _ (Or.inr rfl)
  vis_j := visE 1 (by decide) _ (Or.inr rfl)
  vis_k := visE 1 (by decide) _ (Or.inl rfl)
  clear := by
    intro a ha hak x hx
    have : a = 0 := by omega
    subst this
    exact row0_not_hits ⟨rfl, rfl⟩ (by rfl) (Or.inl rfl) hx

/-- Rows 14a, 15: the shield's pumping vector points east, its cut has a south start tail and a
north end tail, and the start of the cut (the midpoint of glue `0`) lies in the workspace. -/
example : pathPos pathE 0 0 < pathPos pathE 1 0 ∧ shieldE.cut.d0 = .negative ∧
    shieldE.cut.d1 = .positive ∧ shieldE.cut.core.pt 0 ∈ shieldE.workspace :=
  ⟨shieldE.vector_east, rfl, rfl, Or.inl ⟨0, by rw [shieldE.cut.cutPt_core le_rfl
                                                  (by positivity)]; rfl⟩⟩

/-- Row 17: the prefix WLOG applies to the producible path `P` with shield `(0,1,1)`. -/
example : IsShield sysE (pathE.take 3 (by decide)) 0 1 1 ∧
    (pathE.take 3 (by decide)).nodes.length - 2 = 1 :=
  let h := shield_prefix_wlog pathE_producible shieldE
  ⟨h.2.1, h.2.2.1⟩

end ShieldExample
end MRW20
end Tile
