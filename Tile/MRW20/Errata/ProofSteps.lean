/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ErrataExamples
import Tile.MRW20.Section4Unconditional
import Tile.Geometry.RealPlane.AppendixB
import Tile.MRW20.RouteRegionSplice

/-!
# MRW20 errata: kernel checks for printed proof steps

Each theorem refutes, on an explicit instance, the literal reading of one printed step recorded in
`docs/errata/mrw20.md` (entry named in the docstring), or shows that the literal sentence holds and
the defect is at its call site. compiled and reviewed by the controller.
-/
namespace Tile.MRW20.ErrataProofSteps

open Geometry Geometry.Planar ATAM ATAM.Paths
open ATAM.Transport2D ATAM.Transport2D.Example
open Tile.MRW20.ErrataExamples
open Tile.Geometry.RealPlane

/-- **MRW20-S01, Lemma B.2 at `k = i`.**

For `pathAB`, take `i = 1`, `j = 2`.  The pump word at `i + (j-i)` has the
`tileB` type of `P_j`, whereas the translate of the pump word at `i` retains
the `tileA` type of `P_i`.  Thus the printed full-node equality is false at
the endpoint, although the position equality is the first component of
`TypedPath.pumpWord_period`. -/
theorem s01_printed_full_tile_identity_false :
    pathAB.pumpWord 1 2 (by decide) (by decide) (1 + (2 - 1)) ≠
      (pathAB.pumpWord 1 2 (by decide) (by decide) 1).translate
        (pathAB.pumpVector 1 2 (by decide) (by decide)) := by
  intro h
  have hleft :
      pathAB.pumpWord 1 2 (by decide) (by decide) (1 + (2 - 1)) =
        pathAB.nodes[2] := by
    simpa using
      (pathAB.pumpWord_prefix 1 2 (by decide) (by decide)
        (n := 2) (by decide))
  have hbase :
      pathAB.pumpWord 1 2 (by decide) (by decide) 1 =
        pathAB.nodes[1] := by
    simpa using
      (pathAB.pumpWord_of_le 1 2 (by decide) (by decide)
        (n := 1) (by decide))
  rw [hleft, hbase] at h
  have hs := congrArg Prod.snd h
  simp only [Node.translate_snd] at hs
  change tileB = tileA at hs
  exact ab_tile_ne hs.symm

/-- **MRW20-S06, the literal Lemma 4.2 sentence is not false.**

The printed strict hypothesis implies the repaired non-strict hypothesis, so
its conclusion follows from the compiled repaired theorem.  The defect is at
the later call site, which supplies equality rather than strict excess. -/
theorem s06_literal_statement_is_true
    {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw)
    (htemp : S.TemperatureOne) (hP : ProduciblePath S P)
    (hlast : LastUniqueEast S P)
    (W : Finset ℕ) (hW : S.tileSet.card + 1 < W.card)
    (hWv : ∀ a ∈ W,
      GlueVisible S P a south ∧ GluePoints P a west) :
    PumpableOrFragile S P :=
  Unconditional.lemma_4_2 S P htemp hP hlast W
    (Nat.le_of_lt hW) hWv

/-- Equality at the Lemma 4.3 call site proves the repaired threshold but not
the printed strict threshold. -/
theorem s06_call_site_threshold_gap (tileCount occurrenceCount : ℕ)
    (hcount : occurrenceCount = tileCount + 1) :
    tileCount + 1 ≤ occurrenceCount ∧
      ¬ tileCount + 1 < occurrenceCount := by
  omega

/-- **MRW20-S12, the strict inequality in the Lemma 4.5 proof is false.**

The existing straight-east example has the single-edge span `(0,0)`.  It has
up orientation because the definition is `s ≤ n`, but `s < n` is false. -/
theorem s12_single_edge_up_span :
    SpanOnColumn planeSystem east3 0 0 1 ∧
      spanUp 0 0 = true ∧
        ¬ ((0 : ℕ) < 0) := by
  have visible : ∀ e, e = north ∨ e = south →
      GlueVisible planeSystem east3 0 e := by
    intro e he
    refine ⟨by simp [east3], ?_⟩
    exact SpanExample.visible_of_row_zero he
      (by rw [SpanExample.east3_pos0]; rfl)
      (by rw [SpanExample.east3_pos1]; rfl)
  have heast : GluePoints east3 0 east := by
    rw [gluePoints_east_iff, SpanExample.east3_pos0,
      SpanExample.east3_pos1]
    exact ⟨by simp [east3], by simp [ATAM.Transport2D.Example.pt2], by
        simp [ATAM.Transport2D.Example.pt2]⟩
  refine ⟨?_, ⟨rfl, by omega⟩⟩
  refine ⟨⟨visible south (Or.inr rfl),
    visible north (Or.inl rfl), rfl⟩, ?_⟩
  rw [glueColumn_of_east heast, SpanExample.east3_pos0]
  rfl

/-- **MRW20-S34, the east/west choice in the proof of Theorem B.3 is
inverted.**

For the valid Definition-12 curve `c(t) = (0,t)`, the northeast ray
`(-1,0) + t(1,1)` from the west meets `c` at `t = 1`, while no northeast ray
point `(1+s,s)`, `s ≥ 0`, from the east lies on `c`.  This is the opposite of
the printed first anchor sentence. -/
theorem s34_printed_compass_reversed :
    SimpleInfiniteAlmostVertical appendixBVerticalLine ∧
      (∃ t : ℝ, 0 < t ∧
        ((-1 + t, t) : Plane) = appendixBVerticalLine t) ∧
      ¬ ∃ s t : ℝ, 0 ≤ s ∧
        ((1 + s, s) : Plane) = appendixBVerticalLine t := by
  refine ⟨appendixB_vertical_is_definition12, ?_, ?_⟩
  · refine ⟨1, by norm_num, ?_⟩
    norm_num [appendixBVerticalLine]
  · rintro ⟨s, t, hs, h⟩
    have hx := congrArg Prod.fst h
    change (1 : ℝ) + s = 0 at hx
    linarith

end Tile.MRW20.ErrataProofSteps

/-! ## Section 3 steps (MRW20-S17, S22); draft Pro the source analysis -/

namespace Tile.MRW20.ErrataProofSteps

open Geometry Geometry.Planar ATAM ATAM.Paths

/-- **MRW20-S17, Claim 3.5 without the later hypothesis `j < k`.**

On the existing three-node all-`U` path, `(i,j,k) = (0,1,1)` is a shield.
Every dominant index lies between `i+1=1` and `k=1`, hence is exactly `1`.
This refutes the literal unqualified sentence “Claim 3.5. `m₀ > i+1`” at
mrw. 944; the missing branch hypothesis `j < k` is imposed only at mrw. 1282. -/
theorem s17_printed_false :
    ProduciblePath ShieldExample.sysE ShieldExample.pathE ∧
      IsShield ShieldExample.sysE ShieldExample.pathE 0 1 1 ∧
        ∃ m₀, IsDominant ShieldExample.pathE 0 1 1 m₀ ∧
          ¬ 0 + 1 < m₀ := by
  obtain ⟨m₀, hm₀⟩ := ShieldExample.shieldE.exists_dominant
  refine ⟨ShieldExample.pathE_producible, ShieldExample.shieldE, m₀, hm₀, ?_⟩
  have hlo := hm₀.eligible.lo
  have hhi := hm₀.eligible.hi
  omega

/-! ## MRW20-S22: a shield whose first glue is not north-visible -/

/-- One all-`U` tile type, with its singleton seed at `(1,3)`. -/
abbrev s22System : System 2 Unit :=
  ShieldExample.rootSystem (pos2 1 3)

/-- Every north step of two `U` tiles binds in `s22System`. -/
theorem s22_step_north (x y : ℤ) :
    PositiveRouteStep s22System.glue.interactionLaw
      (pos2 x y, ShieldExample.uTile)
      (pos2 x (y + 1), ShieldExample.uTile) := by
  refine ⟨south, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [s22System, pos2, Position.translate, south, Direction.step,
        AxisSign.coefficient]
  · simp [s22System, bondStrength, ShieldExample.rootSystem,
      ShieldExample.uTile, GluePhysics.interactionLaw, GluePhysics.bond]

/-- Every south step of two `U` tiles binds in `s22System`. -/
theorem s22_step_south (x y : ℤ) :
    PositiveRouteStep s22System.glue.interactionLaw
      (pos2 x y, ShieldExample.uTile)
      (pos2 x (y - 1), ShieldExample.uTile) := by
  refine ⟨north, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [s22System, pos2, Position.translate, north, Direction.step,
        AxisSign.coefficient]
  · simp [s22System, bondStrength, ShieldExample.rootSystem,
      ShieldExample.uTile, GluePhysics.interactionLaw, GluePhysics.bond]

/-- Coordinate inequality for concrete two-dimensional positions. -/
theorem s22_pos2_ne {a b c d : ℤ} (h : a ≠ c ∨ b ≠ d) :
    pos2 a b ≠ pos2 c d := by
  intro e
  rcases h with h | h
  · exact h (by simpa using congrFun e 0)
  · exact h (by simpa using congrFun e 1)

/-- Every non-root concrete cell is vacant in the singleton seed. -/
theorem s22_vacant {x y : ℤ} (h : x ≠ 1 ∨ y ≠ 3) :
    Configuration.Vacant s22System.seedState.1 (pos2 x y) :=
  System.SingletonRoot.raw_of_ne
    (root := pos2 1 3) (p := pos2 x y) ShieldExample.uTile
    (s22_pos2_ne h)

/--
The seven-node path
`(1,2),(0,2),(0,1),(0,0),(1,0),(1,1),(2,1)`.
The earlier bond `P₀P₁` crosses the north ray of glue `3`, while the terminal
glue `5` has a clear north ray.
-/
def s22Path : TypedPath 2 s22System.glue.interactionLaw where
  nodes := [(pos2 1 2, ShieldExample.uTile),
    (pos2 0 2, ShieldExample.uTile),
    (pos2 0 1, ShieldExample.uTile),
    (pos2 0 0, ShieldExample.uTile),
    (pos2 1 0, ShieldExample.uTile),
    (pos2 1 1, ShieldExample.uTile),
    (pos2 2 1, ShieldExample.uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_
        (List.IsChain.cons_cons ?_
          (List.IsChain.cons_cons ?_
            (List.IsChain.cons_cons ?_
              (List.IsChain.cons_cons ?_ (List.isChain_singleton _))))))
    · simpa [s22System] using
        (ShieldExample.step_west (pos2 1 3) 1 2)
    · simpa using s22_step_south 0 2
    · simpa using s22_step_south 0 1
    · simpa [s22System] using
        (ShieldExample.step_east (pos2 1 3) 0 0)
    · simpa using s22_step_north 1 0
    · simpa [s22System] using
        (ShieldExample.step_east (pos2 1 3) 1 1)

theorem s22_path_anchored :
    SeedAnchored s22System
      (pos2 1 3, ShieldExample.uTile) s22Path := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 1 3) ShieldExample.uTile
      (pos2 1 3) = some ShieldExample.uTile
    exact System.SingletonRoot.raw_root _ ShieldExample.uTile
  · simpa [s22Path, TypedPath.head] using s22_step_south 1 3
  · intro n hn
    simp only [s22Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_singleton_self _
  · intro n hn
    simp only [s22Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact s22_vacant (by decide)

theorem s22_path_producible : ProduciblePath s22System s22Path :=
  ⟨_, s22_path_anchored⟩

theorem s22_pos_zero : pathPos s22Path 0 = pos2 1 2 := rfl
theorem s22_pos_one : pathPos s22Path 1 = pos2 0 2 := rfl
theorem s22_pos_two : pathPos s22Path 2 = pos2 0 1 := rfl
theorem s22_pos_three : pathPos s22Path 3 = pos2 0 0 := rfl
theorem s22_pos_four : pathPos s22Path 4 = pos2 1 0 := rfl
theorem s22_pos_five : pathPos s22Path 5 = pos2 1 1 := rfl
theorem s22_pos_six : pathPos s22Path 6 = pos2 2 1 := rfl

/-- The six straight runs containing every path or anchor obstacle, at scale four. -/
def s22Runs (x : Point) : Prop :=
  (x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 8) ∨
    (x.2 = 8 ∧ 0 ≤ x.1 ∧ x.1 ≤ 4) ∨
      (x.2 = 0 ∧ 0 ≤ x.1 ∧ x.1 ≤ 4) ∨
        (x.1 = 4 ∧ 0 ≤ x.2 ∧ x.2 ≤ 4) ∨
          (x.2 = 4 ∧ 4 ≤ x.1 ∧ x.1 ≤ 8) ∨
            (x.1 = 4 ∧ 8 ≤ x.2 ∧ x.2 ≤ 12)

theorem s22_bond_runs {a : ℕ} (ha : a < 6) {x : Point}
    (hx : SegmentHits (pathPos s22Path a, pathPos s22Path (a + 1)) x) :
    s22Runs x := by
  unfold s22Runs
  interval_cases a <;>
    simp [SegmentHits, OnSegment, scale4Position, s22_pos_zero,
      s22_pos_one, s22_pos_two, s22_pos_three, s22_pos_four,
      s22_pos_five, s22_pos_six] at hx <;> omega

theorem s22_obstacles_runs {s : Segment}
    (hs : s ∈ obstacles s22System s22Path) {x : Point}
    (hx : SegmentHits s x) : s22Runs x := by
  rcases hs with (hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩
  · change s ∈ [(pos2 1 2, pos2 0 2),
      (pos2 0 2, pos2 0 1),
      (pos2 0 1, pos2 0 0),
      (pos2 0 0, pos2 1 0),
      (pos2 1 0, pos2 1 1),
      (pos2 1 1, pos2 2 1)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    unfold s22Runs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SegmentHits, OnSegment, scale4Position] at hx <;> omega
  · rw [ShieldExample.rootSystem_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [ShieldExample.rootSystem_support, Set.mem_singleton_iff] at h2
    have hs_eq : s = (pos2 1 2, pos2 1 3) := Prod.ext h1 h2
    rw [hs_eq] at hx
    unfold s22Runs
    simp [SegmentHits, OnSegment, scale4Position] at hx
    omega

theorem s22_visible_south (a : ℕ) (ha : a = 3 ∨ a = 5) :
    GlueVisible s22System s22Path a south := by
  have hindex : a + 1 < s22Path.nodes.length := by
    rcases ha with rfl | rfl <;> simp [s22Path]
  refine ⟨hindex, fun s hs x hx hhit => ?_⟩
  have hr := (onOpenRay_south_iff _ _).mp hx
  have hR := s22_obstacles_runs hs hhit
  rcases ha with rfl | rfl
  · simp [scale4Midpoint, s22_pos_zero, s22_pos_one, s22_pos_two,
      s22_pos_three, s22_pos_four, s22_pos_five, s22_pos_six] at hr
    unfold s22Runs at hR
    omega
  · simp [scale4Midpoint, s22_pos_zero, s22_pos_one, s22_pos_two,
      s22_pos_three, s22_pos_four, s22_pos_five, s22_pos_six] at hr
    unfold s22Runs at hR
    omega

theorem s22_terminal_visible_north :
    GlueVisible s22System s22Path 5 north := by
  refine ⟨by simp [s22Path], fun s hs x hx hhit => ?_⟩
  have hr := (onOpenRay_north_iff _ _).mp hx
  have hR := s22_obstacles_runs hs hhit
  simp [scale4Midpoint, s22_pos_zero, s22_pos_one, s22_pos_two,
    s22_pos_three, s22_pos_four, s22_pos_five, s22_pos_six] at hr
  unfold s22Runs at hR
  omega

theorem s22_east (a : ℕ) (ha : a = 3 ∨ a = 5) :
    GluePoints s22Path a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [s22Path]; omega, ?_⟩
  rcases ha with rfl | rfl <;> decide

/-- `(3,5,5)` is a shield even for the repaired obstacle set. -/
theorem s22_shield : IsShield s22System s22Path 3 5 5 where
  lt_ij := by decide
  le_jk := le_rfl
  lt_len := by simp [s22Path]
  east_i := s22_east 3 (Or.inl rfl)
  east_j := s22_east 5 (Or.inr rfl)
  same_glue := rfl
  vis_i := s22_visible_south 3 (Or.inl rfl)
  vis_j := s22_visible_south 5 (Or.inr rfl)
  vis_k := s22_terminal_visible_north
  clear := by
    intro a hia hak x hx hhit
    have hr := (onOpenRay_north_iff _ _).mp hx
    simp [shieldBase, glueMid, scale4Midpoint, s22_pos_three,
      s22_pos_five, s22_pos_six] at hr
    have ha : a = 3 ∨ a = 4 := by omega
    rcases ha with rfl | rfl
    · simp [SegmentHits, OnSegment, scale4Position, s22_pos_three,
        s22_pos_four] at hhit
      omega
    · simp [SegmentHits, OnSegment, scale4Position, s22_pos_four,
        s22_pos_five] at hhit
      omega

/-- The earlier path bond that blocks the north ray is an obstacle. -/
theorem s22_blocker_mem :
    (pos2 1 2, pos2 0 2) ∈ obstacles s22System s22Path := by
  refine Or.inl (Or.inl ?_)
  change (pos2 1 2, pos2 0 2) ∈
    [(pos2 1 2, pos2 0 2),
      (pos2 0 2, pos2 0 1),
      (pos2 0 1, pos2 0 0),
      (pos2 0 0, pos2 1 0),
      (pos2 1 0, pos2 1 1),
      (pos2 1 1, pos2 2 1)]
  simp

/-- The same blocker belongs to the paper's literal footnote-8 obstacle set. -/
theorem s22_blocker_literal_mem :
    (pos2 1 2, pos2 0 2) ∈ literalObstacles s22System s22Path := by
  refine Or.inl ?_
  change (pos2 1 2, pos2 0 2) ∈
    [(pos2 1 2, pos2 0 2),
      (pos2 0 2, pos2 0 1),
      (pos2 0 1, pos2 0 0),
      (pos2 0 0, pos2 1 0),
      (pos2 1 0, pos2 1 1),
      (pos2 1 1, pos2 2 1)]
  simp

theorem s22_blocker_ray :
    OnOpenRay (glueMid s22Path 3) north (2, 8) := by
  have hm : glueMid s22Path 3 = (2, 0) := rfl
  rw [hm]
  exact (onOpenRay_north_iff _ _).mpr (by decide)

theorem s22_blocker_hit :
    SegmentHits (pos2 1 2, pos2 0 2) (2, 8) := by
  unfold SegmentHits OnSegment scale4Position
  norm_num [pos2]

theorem s22_not_visible_north :
    ¬ GlueVisible s22System s22Path 3 north := by
  rintro ⟨-, hvisible⟩
  exact hvisible _ s22_blocker_mem _ s22_blocker_ray s22_blocker_hit

theorem s22_not_literal_visible_north :
    ¬ LiteralGlueVisible s22System s22Path 3 north := by
  rintro ⟨-, hvisible⟩
  exact hvisible _ s22_blocker_literal_mem _ s22_blocker_ray s22_blocker_hit

/-- **MRW20-S22, Claim 3.11's “visible from both” sentence.**

The concrete producible path has shield `(3,5,5)`. Glue `3` is south-visible,
but its north ray meets the actual earlier path bond `P₀P₁` at micro-point
`(2,8)` (real point `(1/2,2)`). Thus north visibility fails both for the
repaired obstacle set and for the paper's literal footnote-8 obstacle set.
This refutes mrw. 1264–1265. -/
theorem s22_printed_false :
    ProduciblePath s22System s22Path ∧
      IsShield s22System s22Path 3 5 5 ∧
        GlueVisible s22System s22Path 3 south ∧
          ¬ GlueVisible s22System s22Path 3 north ∧
            ¬ LiteralGlueVisible s22System s22Path 3 north := by
  exact ⟨s22_path_producible, s22_shield,
    s22_visible_south 3 (Or.inl rfl), s22_not_visible_north,
    s22_not_literal_visible_north⟩

end Tile.MRW20.ErrataProofSteps

namespace Tile.MRW20.ErrataProofSteps

open Geometry Geometry.Planar ATAM ATAM.Paths

/-! ## MRW20-S09: the four-type far-east chain -/

/-- Indices 0, 1, 2, 3 name S, A, B, C. Only consecutive types bind. -/
def s09Tile (k : Fin 4) : TileType 2 (GluePort ℕ) :=
  fun e =>
    if e = east then
      if k.val < 3 then some k.val else none
    else if e = west then
      if 0 < k.val then some (k.val - 1) else none
    else none

/-- S is at x = 99; A, B, C are at x = 100, 101, 102. -/
def s09Site (k : Fin 4) : Position 2 :=
  pos2 (99 + (k.val : ℤ)) 0

theorem s09_tile_injective : Function.Injective s09Tile := by
  unfold Function.Injective
  decide

theorem s09_site_injective : Function.Injective s09Site := by
  intro a b h
  have hx := congrFun h 0
  change 99 + (a.val : ℤ) = 99 + (b.val : ℤ) at hx
  apply Fin.ext
  omega

noncomputable def s09System : System 2 ℕ := by
  classical
  exact
    { glue := ⟨fun _ => 1⟩
      tileSet := Finset.univ.image s09Tile
      seed := System.SingletonRoot.raw (s09Site 0) (s09Tile 0)
      temperature := 1
      temperature_pos := Nat.one_pos
      seed_finite := by
        rw [System.SingletonRoot.raw_support]
        exact Set.finite_singleton _
      seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
      seed_usesOnly := by
        intro p t ht
        by_cases hp : p = s09Site 0
        · subst p
          rw [System.SingletonRoot.raw_root] at ht
          cases ht
          exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [System.SingletonRoot.raw_of_ne (s09Tile 0) hp] at ht
          cases ht
      seed_stable := stable_one_of_bindingConnected
        (System.SingletonRoot.raw_bindingConnected _
          (s09Site 0) (s09Tile 0)) }

theorem s09_temperature_one : s09System.TemperatureOne := rfl

theorem s09_tile_mem (k : Fin 4) :
    s09Tile k ∈ s09System.tileSet := by
  classical
  change s09Tile k ∈ Finset.univ.image s09Tile
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

/-- Keep classical inventory equality inside this adapter. -/
theorem s09_mem_tileSet (t : TileType 2 (GluePort ℕ)) :
    t ∈ s09System.tileSet ↔ ∃ k : Fin 4, t = s09Tile k := by
  classical
  constructor
  · intro ht
    change t ∈ Finset.univ.image s09Tile at ht
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp ht
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact s09_tile_mem k

theorem s09_seed_support :
    s09System.seed.support = {s09Site 0} :=
  System.SingletonRoot.raw_support _ _

theorem s09_counts :
    s09System.tileSet.card = 4 ∧
      s09System.seed.support.ncard = 1 := by
  classical
  constructor
  · change (Finset.univ.image s09Tile).card = 4
    rw [Finset.card_image_of_injective _ s09_tile_injective]
    simp
  · rw [s09_seed_support]
    simp

def s09Path : TypedPath 2 s09System.glue.interactionLaw where
  nodes :=
    [(s09Site 1, s09Tile 1), (s09Site 2, s09Tile 2),
      (s09Site 3, s09Tile 3)]
  ne_nil := by simp
  simple := by
    refine ⟨by decide, ?_⟩
    exact List.IsChain.cons_cons ⟨west, by decide, by decide⟩
      (List.IsChain.cons_cons ⟨west, by decide, by decide⟩
        (List.isChain_singleton _))

theorem s09_path_anchored :
    SeedAnchored s09System (s09Site 0, s09Tile 0) s09Path := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (System.SingletonRoot.raw_root (s09Site 0) (s09Tile 0) :
      System.SingletonRoot.raw (s09Site 0) (s09Tile 0) (s09Site 0) = some (s09Tile 0))
  · change PositiveRouteStep s09System.glue.interactionLaw
      (s09Site 0, s09Tile 0) (s09Site 1, s09Tile 1)
    exact ⟨west, by decide, by decide⟩
  · intro n hn
    simp only [s09Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> exact s09_tile_mem _
  · intro n hn
    simp only [s09Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact System.SingletonRoot.raw_of_ne
        (root := s09Site 0) (p := s09Site 1) (s09Tile 0) (by decide)
    · exact System.SingletonRoot.raw_of_ne
        (root := s09Site 0) (p := s09Site 2) (s09Tile 0) (by decide)
    · exact System.SingletonRoot.raw_of_ne
        (root := s09Site 0) (p := s09Site 3) (s09Tile 0) (by decide)

theorem s09_producible : ProduciblePath s09System s09Path :=
  ⟨_, s09_path_anchored⟩

/-- An actual finite production carries all three path nodes. -/
theorem s09_finitely_produced :
    ∃ α : s09System.State,
      s09System.FiniteProduces s09System.seedState α ∧
        ∀ n ∈ s09Path.nodes, α.1 n.1 = some n.2 := by
  obtain ⟨α, -, hprod, hplaced, -⟩ :=
    anchored_placementRun s09System s09_temperature_one s09_path_anchored
  exact ⟨α, hprod, hplaced⟩

/-! ## Structural exclusion of fragility -/

/-- Each occupied tile has its designated type and absolute position. -/
def s09Located (α : RawAssembly 2 (GluePort ℕ)) : Prop :=
  ∀ p t, α p = some t →
    ∃ k : Fin 4, p = s09Site k ∧ t = s09Tile k

/-- A finite local bond check: four types, four types, four directions.
No assembly or production history is enumerated. -/
theorem s09_bond_site :
    ∀ (a b : Fin 4) (e : Direction 2),
      0 < bondStrength s09System.glue.interactionLaw
        (s09Tile a) (s09Tile b) e →
      Position.translate e.step (s09Site a) = s09Site b := by
  decide

theorem s09_seed_located : s09Located s09System.seed := by
  intro p t hp
  change System.SingletonRoot.raw (s09Site 0) (s09Tile 0) p = some t at hp
  by_cases h : p = s09Site 0
  · subst p
    rw [System.SingletonRoot.raw_root] at hp
    exact ⟨0, rfl, (Option.some.inj hp).symm⟩
  · rw [System.SingletonRoot.raw_of_ne (s09Tile 0) h] at hp
    cases hp

/-- A supporting neighbor propagates the position/type invariant. -/
theorem s09_attach_located {α : s09System.State}
    (hα : s09Located α.1) {p : Position 2}
    {t : TileType 2 (GluePort ℕ)}
    (hattach : s09System.CanAttach α p t) :
    ∃ k : Fin 4, p = s09Site k ∧ t = s09Tile k := by
  obtain ⟨a, rfl⟩ := (s09_mem_tileSet t).mp hattach.1
  have hpositive :
      0 < attachmentStrength s09System.glue.interactionLaw
        α.1 p (s09Tile a) :=
    s09System.temperature_pos.trans_le hattach.2.2
  obtain ⟨e, he⟩ := (attachmentStrength_pos_iff
    s09System.glue.interactionLaw α.1 p (s09Tile a)).mp hpositive
  obtain ⟨u, hu⟩ := exists_neighbor_of_contribution_pos he
  obtain ⟨b, hbpos, hbtile⟩ := hα _ _ hu
  have hb : 0 < bondStrength s09System.glue.interactionLaw
      (s09Tile a) (s09Tile b) e := by
    simpa only [SupportingSide, contribution, hu, hbtile] using he
  exact ⟨a, Position.translate_injective e.step
    (hbpos.trans (s09_bond_site a b e hb).symm), rfl⟩

/-- Induction over arbitrary finite production histories. -/
theorem s09_produced_located {β : s09System.State}
    (hβ : s09System.FiniteProduces s09System.seedState β) :
    s09Located β.1 := by
  change Relation.ReflTransGen s09System.OneStep s09System.seedState β at hβ
  induction hβ with
  | refl => exact s09_seed_located
  | @tail α β hprefix hstep ih =>
      rcases (System.oneStep_iff_exists_canAttach s09System α β).mp hstep with
        ⟨p, t, hattach, rfl⟩
      intro q u hu
      rw [System.attachState_val] at hu
      by_cases hqp : q = p
      · subst q
        rw [Configuration.place_same] at hu
        have htu : t = u := Option.some.inj hu
        subst u
        exact s09_attach_located ih hattach
      · rw [Configuration.place_of_ne α.1 t hqp] at hu
        exact ih q u hu

theorem s09_not_fragile : ¬ FragilePath s09System s09Path := by
  rintro ⟨β, hβ, n, hn, t, ht, hne⟩
  obtain ⟨a, hapos, hatile⟩ := s09_produced_located hβ n.1 t ht
  have hnode :
      ∃ b : Fin 4, n.1 = s09Site b ∧ n.2 = s09Tile b := by
    simp only [s09Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
  obtain ⟨b, hbpos, hbtile⟩ := hnode
  have hab : a = b := s09_site_injective (hapos.symm.trans hbpos)
  apply hne
  exact hatile.trans ((congrArg s09Tile hab).trans hbtile.symm)

/-! ## Structural exclusion of pumping -/

/-- The three possible periods fail at their first repeated bond. -/
theorem s09_pump_seam_impossible (i j : ℕ) (hij : i < j)
    (hj : j < s09Path.nodes.length) :
    ¬ PositiveRouteStep s09System.glue.interactionLaw
      (s09Path.pumpWord i j hij hj j)
      (s09Path.pumpWord i j hij hj (j + 1)) := by
  have hj' : j < 3 := hj
  have hpairs :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
    omega
  rcases hpairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert hij hj hj' <;> unfold PositiveRouteStep <;> decide

theorem s09_not_pumpable : ¬ Pumpable s09System s09Path := by
  rintro ⟨i, j, hij, hj, parent, Q, hQ, hanch⟩
  have hs := Q.step j
  rw [hQ] at hs
  exact s09_pump_seam_impossible i j hij hj hs

/-! ## Endpoint and exact span columns -/

theorem s09_path_x (a : ℕ) (ha : a < 3) :
    pathPos s09Path a 0 = 100 + (a : ℤ) := by
  interval_cases a <;> rfl

theorem s09_path_y (a : ℕ) (ha : a < 3) :
    pathPos s09Path a 1 = 0 := by
  interval_cases a <;> rfl

theorem s09_last_x : s09Path.last.1 0 = 102 := rfl

theorem s09_lastUniqueEast : LastUniqueEast s09System s09Path := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [s09_seed_support, Set.mem_singleton_iff] at hq
    subst q
    change (99 : ℤ) < 102
    omega
  · intro a ha
    change a + 1 < 3 at ha
    rw [s09_path_x a (by omega), s09_last_x]
    omega

/-- Every internal glue column is 100 or 101, with maximum 101. -/
theorem s09_glue_columns :
    glueColumn s09Path 1 = 101 ∧
      ∀ a, a + 1 < s09Path.nodes.length →
        glueColumn s09Path a = 100 ∨ glueColumn s09Path a = 101 := by
  constructor
  · rfl
  · intro a ha
    change a + 1 < 3 at ha
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem s09_span_column {s n : ℕ} {x : ℤ}
    (h : SpanOnColumn s09System s09Path s n x) :
    x = 100 ∨ x = 101 := by
  rcases s09_glue_columns.2 s h.1.1.1 with hs | hs
  · exact Or.inl (h.2.symm.trans hs)
  · exact Or.inr (h.2.symm.trans hs)

theorem s09_obstacles_row_zero :
    ∀ s ∈ obstacles s09System s09Path,
      s.1 1 = 0 ∧ s.2 1 = 0 := by
  rintro s ((hs | hs) | hs)
  · obtain ⟨a, ha, rfl⟩ := mem_pathObstacles_iff.1 hs
    change a + 1 < 3 at ha
    exact ⟨s09_path_y a (by omega), s09_path_y (a + 1) ha⟩
  · obtain ⟨-, hleft, hright⟩ := hs
    rw [s09_seed_support, Set.mem_singleton_iff] at hleft hright
    rw [hleft, hright]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hhead, -, hseed⟩ := hs
    rw [s09_seed_support, Set.mem_singleton_iff] at hseed
    rw [hhead, hseed]
    exact ⟨rfl, rfl⟩

theorem s09_vertical_visible (a : ℕ) (ha : a + 1 < 3)
    (e : Direction 2) (he : e = north ∨ e = south) :
    GlueVisible s09System s09Path a e := by
  refine ⟨ha, ?_⟩
  intro s hs x hx hhit
  obtain ⟨hleft, hright⟩ := s09_obstacles_row_zero s hs
  obtain ⟨k, hk, -, hxrow⟩ := hx
  have hy : x.2 = 0 := by
    have hh := hhit.2
    simp only [scale4Position, hleft, hright, mul_zero] at hh
    omega
  have hpa := s09_path_y a (by omega)
  have hpb := s09_path_y (a + 1) ha
  rcases he with rfl | rfl
  · rw [stepVector_north] at hxrow
    simp [scale4Midpoint, hpa, hpb] at hxrow
    omega
  · rw [stepVector_south] at hxrow
    simp [scale4Midpoint, hpa, hpb] at hxrow
    omega

theorem s09_span_at (a : ℕ) (ha : a + 1 < 3) :
    SpanOnColumn s09System s09Path a a (100 + (a : ℤ)) ∧
      SpanPointsEast s09Path a a := by
  have heast : GluePoints s09Path a east := by
    rw [gluePoints_east_iff]
    refine ⟨ha, ?_, ?_⟩
    · rw [s09_path_x (a + 1) ha, s09_path_x a (by omega)]
      push_cast <;> omega
    · rw [s09_path_y (a + 1) ha, s09_path_y a (by omega)]
  refine ⟨⟨⟨s09_vertical_visible a ha south (Or.inr rfl),
    s09_vertical_visible a ha north (Or.inl rfl), rfl⟩, ?_⟩,
    heast, heast⟩
  rw [glueColumn_of_east heast, s09_path_x a (by omega)]

theorem s09_span_columns_exact (x : ℤ) :
    (∃ s n, SpanOnColumn s09System s09Path s n x ∧
      SpanPointsEast s09Path s n) ↔ x = 100 ∨ x = 101 := by
  constructor
  · rintro ⟨s, n, hspan, -⟩
    exact s09_span_column hspan
  · rintro (rfl | rfl)
    · exact ⟨0, 0, s09_span_at 0 (by decide)⟩
    · exact ⟨1, 1, s09_span_at 1 (by decide)⟩

/-! ## The standalone absolute bound is false -/

/-- Even the weaker claim of one span below the absolute bound is false. -/
theorem s09_no_small_span :
    ¬ ∃ (x : ℤ) (s n : ℕ),
      x ≤ (s09System.tileSet.card : ℤ) +
        (s09System.seed.support.ncard : ℤ) ∧
      SpanOnColumn s09System s09Path s n x := by
  rintro ⟨x, s, n, hx, hspan⟩
  rw [s09_counts.1, s09_counts.2] at hx
  rcases s09_span_column hspan with hx' | hx' <;> omega

/-- Here the paper's X is 101, so x ≤ X is exactly x < last.x.
The absolute bound is 5; evaluating the asserted tail at x = x₀ refutes it. -/
theorem s09_absolute_tail_false :
    ¬ ∃ x₀ : ℤ,
      x₀ ≤ (s09System.tileSet.card : ℤ) +
        (s09System.seed.support.ncard : ℤ) ∧
      ∀ x : ℤ, x₀ ≤ x → x < s09Path.last.1 0 →
        ∃ s n, SpanOnColumn s09System s09Path s n x ∧
          SpanPointsEast s09Path s n := by
  rintro ⟨x₀, hbound, htail⟩
  have hx : x₀ < s09Path.last.1 0 := by
    rw [s09_last_x]
    rw [s09_counts.1, s09_counts.2] at hbound
    omega
  obtain ⟨s, n, hspan, -⟩ := htail x₀ le_rfl hx
  exact s09_no_small_span ⟨x₀, s, n, hbound, hspan⟩

/-- All hypotheses and all three failed alternatives on one fixed instance. -/
theorem s09_standalone_counterexample :
    s09System.TemperatureOne ∧
    s09System.tileSet.card = 4 ∧
    s09System.seed.support.ncard = 1 ∧
    ProduciblePath s09System s09Path ∧
    LastUniqueEast s09System s09Path ∧
    ¬ Pumpable s09System s09Path ∧
    ¬ FragilePath s09System s09Path ∧
    ¬ (∃ x₀ : ℤ,
      x₀ ≤ (s09System.tileSet.card : ℤ) +
        (s09System.seed.support.ncard : ℤ) ∧
      ∀ x : ℤ, x₀ ≤ x → x < s09Path.last.1 0 →
        ∃ s n, SpanOnColumn s09System s09Path s n x ∧
          SpanPointsEast s09Path s n) := by
  exact ⟨s09_temperature_one, s09_counts.1, s09_counts.2,
    s09_producible, s09_lastUniqueEast, s09_not_pumpable,
    s09_not_fragile, s09_absolute_tail_false⟩

/-- MRW20-S09: refutation of standalone printed Lemma 4.3.
The repaired relative-coordinate theorem is a different statement. -/
theorem s09_printed_lemma_false :
    ¬ (∀ (S : System 2 ℕ) (P : TypedPath 2 S.glue.interactionLaw),
      S.TemperatureOne →
      ProduciblePath S P →
      LastUniqueEast S P →
      Pumpable S P ∨ FragilePath S P ∨
        ∃ x₀ : ℤ,
          x₀ ≤ (S.tileSet.card : ℤ) + (S.seed.support.ncard : ℤ) ∧
          ∀ x : ℤ, x₀ ≤ x → x < P.last.1 0 →
            ∃ s n, SpanOnColumn S P s n x ∧ SpanPointsEast P s n) := by
  intro h
  rcases h s09System s09Path s09_temperature_one
      s09_producible s09_lastUniqueEast with hp | hf | hx
  · exact s09_not_pumpable hp
  · exact s09_not_fragile hf
  · exact s09_absolute_tail_false hx

end Tile.MRW20.ErrataProofSteps

/-! ## Lemma 3.1 "Moreover" (MRW20-S43); draft Pro the source analysis, compiled with this module -/

namespace Tile.MRW20.ErrataProofSteps

open Geometry Geometry.Planar ATAM ATAM.Paths

/-- West/east port table; the two vertical ports are empty. -/
def s43Ports (w e : GluePort Bool) : TileType 2 (GluePort Bool) :=
  fun d => if d = west then w else if d = east then e else none

def s43TileSeed : TileType 2 (GluePort Bool) :=
  s43Ports none (some false)

def s43TileA : TileType 2 (GluePort Bool) :=
  s43Ports (some false) (some true)

def s43TileB : TileType 2 (GluePort Bool) :=
  s43Ports (some false) none

def s43TileC : TileType 2 (GluePort Bool) :=
  s43Ports (some true) (some true)

theorem s43_tileSeed_ne_tileA : s43TileSeed ≠ s43TileA := by
  intro h
  have hp := congrFun h east
  change (some false : GluePort Bool) = some true at hp
  cases hp

theorem s43_tileSeed_ne_tileB : s43TileSeed ≠ s43TileB := by
  intro h
  have hp := congrFun h east
  change (some false : GluePort Bool) = none at hp
  cases hp

theorem s43_tileSeed_ne_tileC : s43TileSeed ≠ s43TileC := by
  intro h
  have hp := congrFun h east
  change (some false : GluePort Bool) = some true at hp
  cases hp

theorem s43_tileA_ne_tileB : s43TileA ≠ s43TileB := by
  intro h
  have hp := congrFun h east
  change (some true : GluePort Bool) = none at hp
  cases hp

theorem s43_tileA_ne_tileC : s43TileA ≠ s43TileC := by
  intro h
  have hp := congrFun h west
  change (some false : GluePort Bool) = some true at hp
  cases hp

theorem s43_tileB_ne_tileC : s43TileB ≠ s43TileC := by
  intro h
  have hp := congrFun h west
  change (some false : GluePort Bool) = some true at hp
  cases hp

theorem s43_tileB_ne_tileA : s43TileB ≠ s43TileA :=
  Ne.symm s43_tileA_ne_tileB

/-- Four types, strength-one glues, and the singleton seed S@(-1,0). -/
def s43System : System 2 Bool where
  glue := ⟨fun _ => 1⟩
  tileSet :=
    Finset.cons s43TileSeed
      (Finset.cons s43TileA
        (Finset.cons s43TileB {s43TileC}
          (by simpa only [Finset.mem_singleton] using s43_tileB_ne_tileC))
        (by
          simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
          exact ⟨s43_tileA_ne_tileB, s43_tileA_ne_tileC⟩))
      (by
        simp only [Finset.mem_cons, Finset.mem_singleton, not_or]
        exact ⟨s43_tileSeed_ne_tileA, s43_tileSeed_ne_tileB,
          s43_tileSeed_ne_tileC⟩)
  seed := System.SingletonRoot.raw (pos2 (-1) 0) s43TileSeed
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ s43TileSeed
  seed_usesOnly := by
    intro p c hc
    by_cases hp : p = pos2 (-1) 0
    · subst hp
      rw [System.SingletonRoot.raw_root] at hc
      cases hc
      simp
    · rw [System.SingletonRoot.raw_of_ne s43TileSeed hp] at hc
      cases hc
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ (pos2 (-1) 0) s43TileSeed)

theorem s43_temperatureOne : s43System.TemperatureOne := rfl

theorem s43_tileCount : s43System.tileSet.card = 4 := by decide

theorem s43_inventory_iff {t : TileType 2 (GluePort Bool)} :
    t ∈ s43System.tileSet ↔
      t = s43TileSeed ∨ t = s43TileA ∨ t = s43TileB ∨ t = s43TileC := by
  simp only [s43System, Finset.mem_cons, Finset.mem_singleton]

theorem s43_tileSeed_mem : s43TileSeed ∈ s43System.tileSet :=
  s43_inventory_iff.mpr (Or.inl rfl)

theorem s43_tileA_mem : s43TileA ∈ s43System.tileSet :=
  s43_inventory_iff.mpr (Or.inr (Or.inl rfl))

theorem s43_tileB_mem : s43TileB ∈ s43System.tileSet :=
  s43_inventory_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

theorem s43_tileC_mem : s43TileC ∈ s43System.tileSet :=
  s43_inventory_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))

theorem s43System_support :
    s43System.seed.support = {pos2 (-1) 0} :=
  System.SingletonRoot.raw_support _ s43TileSeed

theorem s43_seed_root :
    s43System.seed (pos2 (-1) 0) = some s43TileSeed :=
  (System.SingletonRoot.raw_root (pos2 (-1) 0) s43TileSeed :
    System.SingletonRoot.raw (pos2 (-1) 0) s43TileSeed (pos2 (-1) 0) = some s43TileSeed)

theorem s43_step_east (x y : ℤ)
    (parent child : TileType 2 (GluePort Bool)) (b : Bool)
    (hp : parent east = some b) (hc : child west = some b) :
    PositiveRouteStep s43System.glue.interactionLaw
      (pos2 x y, parent) (pos2 (x + 1) y, child) := by
  refine ⟨west, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [pos2, Position.translate, west, Direction.step,
        AxisSign.coefficient]
  · change 0 < s43System.glue.interactionLaw.strength
      (child west) (parent east)
    rw [hc, hp]
    cases b <;> decide

theorem s43_seed_step_a :
    PositiveRouteStep s43System.glue.interactionLaw
      (pos2 (-1) 0, s43TileSeed) (pos2 0 0, s43TileA) := by
  simpa using s43_step_east (-1) 0 s43TileSeed s43TileA false rfl rfl

theorem s43_seed_step_b :
    PositiveRouteStep s43System.glue.interactionLaw
      (pos2 (-1) 0, s43TileSeed) (pos2 0 0, s43TileB) := by
  simpa using s43_step_east (-1) 0 s43TileSeed s43TileB false rfl rfl

/-- The ledger path A@(0,0), C@(1,0), C@(2,0). -/
def s43Path : TypedPath 2 s43System.glue.interactionLaw where
  nodes := [(pos2 0 0, s43TileA), (pos2 1 0, s43TileC),
    (pos2 2 0, s43TileC)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
    · simpa using s43_step_east 0 0 s43TileA s43TileC true rfl rfl
    · simpa using s43_step_east 1 0 s43TileC s43TileC true rfl rfl

theorem s43_path_anchored :
    SeedAnchored s43System (pos2 (-1) 0, s43TileSeed) s43Path := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact s43_seed_root
  · simpa [s43Path, TypedPath.head] using s43_seed_step_a
  · intro n hn
    simp only [s43Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact s43_tileA_mem
    · exact s43_tileC_mem
    · exact s43_tileC_mem
  · intro n hn
    simp only [s43Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 0 0) s43TileSeed
        (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 1 0) s43TileSeed
        (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 2 0) s43TileSeed
        (ShieldExample.pos2_ne (by decide))

theorem s43_path_producible : ProduciblePath s43System s43Path :=
  ⟨_, s43_path_anchored⟩

theorem s43_obstacles_row :
    ∀ s ∈ obstacles s43System s43Path, s.1 1 = 0 ∧ s.2 1 = 0 := by
  rintro s ((hs | ⟨hadj, hfirst, hsecond⟩) | ⟨hfirst, -, hsecond⟩)
  · change s ∈ [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [s43System_support, Set.mem_singleton_iff] at hfirst hsecond
    exact absurd (hfirst.trans hsecond.symm) hadj.ne
  · rw [s43System_support, Set.mem_singleton_iff] at hsecond
    rw [hfirst, hsecond]
    exact ⟨rfl, rfl⟩

theorem s43_visible (a : ℕ) (ha : a < 2) (e : Direction 2)
    (he : e = north ∨ e = south) :
    GlueVisible s43System s43Path a e := by
  refine ⟨by simp [s43Path]; omega,
    fun s hs x hx =>
      ShieldExample.row0_not_hits (s43_obstacles_row s hs) ?_ he hx⟩
  interval_cases a <;> rfl

theorem s43_east (a : ℕ) (ha : a < 2) :
    GluePoints s43Path a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [s43Path]; omega, ?_⟩
  interval_cases a <;> decide

/-- The exact ledger shield, including its j = k endpoint case. -/
theorem s43_isShield : IsShield s43System s43Path 0 1 1 where
  lt_ij := by decide
  le_jk := le_rfl
  lt_len := by simp [s43Path]
  east_i := s43_east 0 (by decide)
  east_j := s43_east 1 (by decide)
  same_glue := rfl
  vis_i := s43_visible 0 (by decide) _ (Or.inr rfl)
  vis_j := s43_visible 1 (by decide) _ (Or.inr rfl)
  vis_k := s43_visible 1 (by decide) _ (Or.inl rfl)
  clear := by
    intro a ha hak x hx
    have hzero : a = 0 := by omega
    subst a
    exact ShieldExample.row0_not_hits
      ⟨rfl, rfl⟩ (by rfl) (Or.inl rfl) hx

/-- Every position in the period-one pump word is the next nonnegative
point of the horizontal row. -/
theorem s43_pump_position (n : ℕ) :
    (s43Path.pumpWord 0 1 (by decide) (by decide) n).1 =
      pos2 (n : ℤ) 0 := by
  induction n with
  | zero =>
      rw [s43Path.pumpWord_prefix 0 1 (by decide) (by decide)
        (Nat.zero_le 1)] <;> rfl
  | succ n ih =>
      have hp :=
        (s43Path.pumpWord_period 0 1 (by decide) (by decide)).1
          n (Nat.zero_le n)
      simp only [Nat.sub_zero] at hp
      rw [hp, ih]
      funext d
      fin_cases d <;>
        simp [TypedPath.pumpVector, s43Path, pos2, Position.translate] <;>
        omega

/-- The actual repository predicate Pumpable holds: the pump at (0,1)
has no seed collision and no repeated position, hence is a seed-anchored
typed ray. -/
theorem s43_pumpable : Pumpable s43System s43Path := by
  have hseam :
      Position.translate west.step (s43Path.nodes[1]).1 =
        (s43Path.nodes[0]).1 := by
    funext d
    fin_cases d <;>
      simp [s43Path, pos2, Position.translate, west, Direction.step,
        AxisSign.coefficient]
  have hglue :
      (s43Path.nodes[1]).2 west.opposite =
        (s43Path.nodes[0]).2 west.opposite := rfl
  rcases TypedPath.pumpWord_maximalPrefixOrRay
      s43System s43_temperatureOne s43Path s43_path_anchored
      0 1 (by decide) (by decide) west hseam hglue with
    ⟨r, _, hbad, _⟩ | ⟨_, R, hR, hanch, _⟩
  · exfalso
    rcases hbad with hseed | ⟨s, hs, hpos⟩
    · rw [s43_pump_position, s43System_support,
        Set.mem_singleton_iff] at hseed
      have hx := congrFun hseed (0 : Fin 2)
      change (r : ℤ) = -1 at hx
      omega
    · rw [s43_pump_position, s43_pump_position] at hpos
      have hx := congrFun hpos (0 : Fin 2)
      change (s : ℤ) = (r : ℤ) at hx
      omega
  · exact ⟨0, 1, by decide, by decide,
      (pos2 (-1) 0, s43TileSeed), R, hR, hanch⟩

/-- The competing first tile B can be placed next to the seed instead of A. -/
def s43AlternativePath : TypedPath 2 s43System.glue.interactionLaw :=
  TypedPath.single (pos2 0 0, s43TileB)

theorem s43_alternative_anchored :
    SeedAnchored s43System (pos2 (-1) 0, s43TileSeed)
      s43AlternativePath where
  parent_occupied := by
    change System.SingletonRoot.raw (pos2 (-1) 0) s43TileSeed
      (pos2 (-1) 0) = some s43TileSeed
    exact System.SingletonRoot.raw_root _ s43TileSeed
  parent_step := by
    simpa [s43AlternativePath, TypedPath.head] using s43_seed_step_b
  inventory := by
    intro n hn
    simp only [s43AlternativePath, TypedPath.single_nodes,
      List.mem_singleton] at hn
    rcases hn with rfl
    exact s43_tileB_mem
  vacant := by
    intro n hn
    simp only [s43AlternativePath, TypedPath.single_nodes,
      List.mem_singleton] at hn
    rcases hn with rfl
    exact System.SingletonRoot.raw_of_ne
      (root := pos2 (-1) 0) (p := pos2 0 0) s43TileSeed
      (ShieldExample.pos2_ne (by decide))

/-- Fragility is witnessed by an actually finitely produced state carrying
B at the position of the A node of P. -/
theorem s43_fragile : FragilePath s43System s43Path := by
  obtain ⟨β, _, hβ, hplaced, _⟩ :=
    anchored_placementRun s43System s43_temperatureOne
      s43_alternative_anchored
  have htile : β.1 (pos2 0 0) = some s43TileB :=
    hplaced (pos2 0 0, s43TileB)
      (by simp [s43AlternativePath])
  exact fragilePath_of_conflict s43System s43Path hβ
    (z := (pos2 0 0, s43TileA)) (by simp [s43Path])
    htile s43_tileB_ne_tileA

/-- The complete local port table after A.  This is one finite check over
the four inventory tile types and the four coordinate directions. -/
theorem s43_local_port_table :
    (∀ d : Direction 2,
      0 < bondStrength s43System.glue.interactionLaw
        s43TileSeed s43TileA d → d = east) ∧
    (∀ d : Direction 2,
      ¬ 0 < bondStrength s43System.glue.interactionLaw
        s43TileA s43TileA d) ∧
    (∀ d : Direction 2,
      ¬ 0 < bondStrength s43System.glue.interactionLaw
        s43TileB s43TileA d) ∧
    (∀ d : Direction 2,
      0 < bondStrength s43System.glue.interactionLaw
        s43TileC s43TileA d → d = west) := by
  decide

/-- Any positive inventory successor of A@(0,0) is either the seed tile
back at (-1,0), or C@(1,0).  Directions in PositiveRouteStep are viewed
from the child. -/
theorem s43_positive_successor_cases
    {z : Node 2 (GluePort Bool)}
    (hinv : z.2 ∈ s43System.tileSet)
    (hstep : PositiveRouteStep s43System.glue.interactionLaw
      (pos2 0 0, s43TileA) z) :
    z = (pos2 (-1) 0, s43TileSeed) ∨
      z = (pos2 1 0, s43TileC) := by
  rcases z with ⟨p, t⟩
  rcases hstep with ⟨d, hpos, hbond⟩
  rcases s43_inventory_iff.mp hinv with rfl | rfl | rfl | rfl
  · have hd : d = east := s43_local_port_table.1 d hbond
    subst d
    left
    apply Prod.ext
    · funext a
      have hcoord := congrFun hpos a
      fin_cases a <;>
        simp [pos2, Position.translate, east, Direction.step,
          AxisSign.coefficient] at hcoord ⊢ <;> omega
    · rfl
  · exact (s43_local_port_table.2.1 d hbond).elim
  · exact (s43_local_port_table.2.2.1 d hbond).elim
  · have hd : d = west := s43_local_port_table.2.2.2 d hbond
    subst d
    right
    apply Prod.ext
    · funext a
      have hcoord := congrFun hpos a
      fin_cases a <;>
        simp [pos2, Position.translate, west, Direction.step,
          AxisSign.coefficient] at hcoord ⊢ <;> omega
    · rfl

/-- The universal first-successor fact: seed vacancy excludes the only
backward positive successor, so every seed-anchored continuation after
A@(0,0) begins with C@(1,0). -/
theorem s43_first_successor
    {parent : Node 2 (GluePort Bool)}
    {W : TypedPath 2 s43System.glue.interactionLaw}
    {z : Node 2 (GluePort Bool)}
    {tail : TypedWord 2 (GluePort Bool)}
    (hW : SeedAnchored s43System parent W)
    (hnodes : W.nodes = (pos2 0 0, s43TileA) :: z :: tail) :
    z = (pos2 1 0, s43TileC) := by
  have hzmem : z ∈ W.nodes := by
    rw [hnodes]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hchain := W.chain
  rw [hnodes, List.isChain_cons_cons] at hchain
  rcases s43_positive_successor_cases
      (hW.inventory z hzmem) hchain.1 with hseed | heast
  · have hvac := hW.vacant z hzmem
    change s43System.seed z.1 = none at hvac
    have hvac' : s43System.seed (pos2 (-1) 0) = none := by
      simpa only [hseed] using hvac
    have hbad := s43_seed_root.symm.trans hvac'
    cases hbad
  · exact heast

/-- Every occurrence at (1,0) in any seed-anchored continuation after A
has type C.  The first successor is C; position simplicity forbids any
later occurrence at the same position.  No workspace hypothesis is used. -/
theorem s43_continuation_agrees
    {parent : Node 2 (GluePort Bool)}
    {W : TypedPath 2 s43System.glue.interactionLaw}
    {Q : TypedWord 2 (GluePort Bool)}
    (hW : SeedAnchored s43System parent W)
    (hnodes : W.nodes = (pos2 0 0, s43TileA) :: Q)
    {z : Node 2 (GluePort Bool)}
    (hz : z ∈ Q)
    (hpos : z.1 = pos2 1 0) :
    z.2 = s43TileC := by
  cases Q with
  | nil =>
      simp at hz
  | cons q tail =>
      have hfirst : q = (pos2 1 0, s43TileC) :=
        s43_first_successor hW hnodes
      have hnd := W.nodup
      rw [hnodes] at hnd
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hz with rfl | hz
      · exact congrArg Prod.snd hfirst
      · have hmem : q.1 ∈ tail.map Prod.fst :=
          List.mem_map.mpr
            ⟨z, hz, hpos.trans (congrArg Prod.fst hfirst).symm⟩
        exact (hnd.2.1 hmem).elim

/-- MRW20-S43: the exact repository workspace-conflict witness is
impossible for the shield (0,1,1).  Its possible conflict index is
necessarily 1, where every anchored continuation has the prescribed C
tile.  The exclusion holds even without the workspace restriction. -/
theorem s43_no_shield_conflict
    (h : IsShield s43System s43Path 0 1 1) :
    ¬ ShieldConflictWitness h := by
  rintro ⟨Q, _hQ, parent, W, hW, hnodes,
    z, hz, r, hrlo, hrhi, hpos, htype⟩
  have hr : r = 1 := by omega
  subst r
  change W.nodes = (pos2 0 0, s43TileA) :: Q at hnodes
  change z.1 = pos2 1 0 at hpos
  change z.2 ≠ s43TileC at htype
  exact htype (s43_continuation_agrees hW hnodes hz hpos)

/-- A four-type, temperature-one, producible shielded path is both
pumpable and fragile, but has no workspace conflict witness. -/
theorem s43_counterexample :
    s43System.TemperatureOne ∧
      s43System.tileSet.card = 4 ∧
      ProduciblePath s43System s43Path ∧
      Pumpable s43System s43Path ∧
      FragilePath s43System s43Path ∧
      ¬ ShieldConflictWitness s43_isShield :=
  ⟨s43_temperatureOne, s43_tileCount, s43_path_producible,
    s43_pumpable, s43_fragile, s43_no_shield_conflict s43_isShield⟩

/-- MRW20-S43, Lemma 3.1, mrw. 716-717 (restated at mrw. 1912):
the printed universal implication from fragility to a workspace conflict
witness is false, already for the Boolean glue-label type. -/
theorem s43_printed_moreover_false :
    ¬ (∀ (S : System 2 Bool)
        (P : TypedPath 2 S.glue.interactionLaw),
      S.TemperatureOne → ProduciblePath S P →
        ∀ (i j k : ℕ) (h : IsShield S P i j k),
          FragilePath S P → ShieldConflictWitness h) := by
  intro hmoreover
  exact s43_no_shield_conflict s43_isShield
    (hmoreover s43System s43Path s43_temperatureOne
      s43_path_producible 0 1 1 s43_isShield s43_fragile)

end Tile.MRW20.ErrataProofSteps


/-! ## Route r (MRW20-S20); draft Pro the source analysis -/

namespace Tile.MRW20.ErrataProofSteps

open Geometry Geometry.Planar ATAM ATAM.Paths Route


/-! ## MRW20-S20: the printed height filter, not the repaired selector -/

/-- Strict prefix of positional words. -/
def s20StrictPrefix (q r : List (Position 2)) : Prop :=
  q <+: r ∧ q ≠ r

/-- **Transcription of the printed family, mrw. 1138–1140.**

The paper requires: "for all q′ ∈ S that is a strict prefix or a strict
extension of q, the last tile of q′ is strictly lower than the last tile
of q".

Here the quantified family is the unfiltered family `Route.Admissible h`,
using the repository's existing edge-aware encoding of mrw. 1131–1137.
This errata-local predicate describes the printed filter; it does not
replace `Route.Admissible`, `Route.candidates`, or the repaired selector. -/
def s20PrintedFamily
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    (q : List (Position 2)) : Prop :=
  Admissible h q ∧
    ∀ q' : List (Position 2), Admissible h q' →
      (s20StrictPrefix q' q ∨ s20StrictPrefix q q') →
        height q' < height q

/-! ## The ledger's sixteen-tile fixture -/

abbrev s20System : System 2 Unit :=
  ShieldExample.rootSystem (pos2 (-1) 0)

theorem s20_step_north (x y : ℤ) :
    PositiveRouteStep s20System.glue.interactionLaw
      (pos2 x y, ShieldExample.uTile)
      (pos2 x (y + 1), ShieldExample.uTile) := by
  refine ⟨south, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [s20System, pos2, Position.translate, south, Direction.step,
        AxisSign.coefficient]
  · simp [s20System, bondStrength, ShieldExample.rootSystem,
      ShieldExample.uTile, GluePhysics.interactionLaw, GluePhysics.bond]

theorem s20_step_south (x y : ℤ) :
    PositiveRouteStep s20System.glue.interactionLaw
      (pos2 x y, ShieldExample.uTile)
      (pos2 x (y - 1), ShieldExample.uTile) := by
  refine ⟨north, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [s20System, pos2, Position.translate, north, Direction.step,
        AxisSign.coefficient]
  · simp [s20System, bondStrength, ShieldExample.rootSystem,
      ShieldExample.uTile, GluePhysics.interactionLaw, GluePhysics.bond]

/-- The S20 fixture in the archived `check_two_crossing.py` control:
`(0,0),(1,0),(2,0),(3,0),(3,-1),(4,-1),(5,-1),(5,0),
 (5,1),(5,2),(4,2),(4,1),(3,1),(2,1),(2,2),(3,2)`.
The singleton seed is at `(-1,0)` and every tile is `uTile`. -/
def s20Path : TypedPath 2 s20System.glue.interactionLaw where
  nodes := [
    (pos2 0 0, ShieldExample.uTile),
    (pos2 1 0, ShieldExample.uTile),
    (pos2 2 0, ShieldExample.uTile),
    (pos2 3 0, ShieldExample.uTile),
    (pos2 3 (-1), ShieldExample.uTile),
    (pos2 4 (-1), ShieldExample.uTile),
    (pos2 5 (-1), ShieldExample.uTile),
    (pos2 5 0, ShieldExample.uTile),
    (pos2 5 1, ShieldExample.uTile),
    (pos2 5 2, ShieldExample.uTile),
    (pos2 4 2, ShieldExample.uTile),
    (pos2 4 1, ShieldExample.uTile),
    (pos2 3 1, ShieldExample.uTile),
    (pos2 2 1, ShieldExample.uTile),
    (pos2 2 2, ShieldExample.uTile),
    (pos2 3 2, ShieldExample.uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_east (pos2 (-1) 0) 0 0) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_east (pos2 (-1) 0) 1 0) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_east (pos2 (-1) 0) 2 0) ?_
    refine List.IsChain.cons_cons (by simpa using s20_step_south 3 0) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_east (pos2 (-1) 0) 3 (-1)) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_east (pos2 (-1) 0) 4 (-1)) ?_
    refine List.IsChain.cons_cons (by simpa using s20_step_north 5 (-1)) ?_
    refine List.IsChain.cons_cons (by simpa using s20_step_north 5 0) ?_
    refine List.IsChain.cons_cons (by simpa using s20_step_north 5 1) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_west (pos2 (-1) 0) 5 2) ?_
    refine List.IsChain.cons_cons (by simpa using s20_step_south 4 2) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_west (pos2 (-1) 0) 4 1) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_west (pos2 (-1) 0) 3 1) ?_
    refine List.IsChain.cons_cons (by simpa using s20_step_north 2 1) ?_
    refine List.IsChain.cons_cons
      (by simpa using ShieldExample.step_east (pos2 (-1) 0) 2 2) ?_
    exact List.isChain_singleton _

theorem s20_length : s20Path.nodes.length = 16 := rfl

theorem s20_vacant {x y : ℤ} (h : x ≠ -1 ∨ y ≠ 0) :
    Configuration.Vacant s20System.seedState.1 (pos2 x y) :=
  System.SingletonRoot.raw_of_ne
    (root := pos2 (-1) 0) (p := pos2 x y) ShieldExample.uTile
    (s22_pos2_ne h)

theorem s20_path_anchored :
    SeedAnchored s20System
      (pos2 (-1) 0, ShieldExample.uTile) s20Path := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 (-1) 0) ShieldExample.uTile
      (pos2 (-1) 0) = some ShieldExample.uTile
    exact System.SingletonRoot.raw_root _ ShieldExample.uTile
  · simpa [s20Path, TypedPath.head] using
      ShieldExample.step_east (pos2 (-1) 0) (-1) 0
  · intro n hn
    simp only [s20Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_singleton_self _
  · intro n hn
    simp only [s20Path, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact s20_vacant (by decide)

theorem s20_path_producible : ProduciblePath s20System s20Path :=
  ⟨_, s20_path_anchored⟩

/-- A finite description of the path and anchor obstacles at scale four. -/
def s20Runs (x : Point) : Prop :=
  (x.2 = 0 ∧ -4 ≤ x.1 ∧ x.1 ≤ 12) ∨
  (x.1 = 12 ∧ -4 ≤ x.2 ∧ x.2 ≤ 0) ∨
  (x.2 = -4 ∧ 12 ≤ x.1 ∧ x.1 ≤ 20) ∨
  (x.1 = 20 ∧ -4 ≤ x.2 ∧ x.2 ≤ 8) ∨
  (x.2 = 8 ∧ 16 ≤ x.1 ∧ x.1 ≤ 20) ∨
  (x.1 = 16 ∧ 4 ≤ x.2 ∧ x.2 ≤ 8) ∨
  (x.2 = 4 ∧ 8 ≤ x.1 ∧ x.1 ≤ 16) ∨
  (x.1 = 8 ∧ 4 ≤ x.2 ∧ x.2 ≤ 8) ∨
  (x.2 = 8 ∧ 8 ≤ x.1 ∧ x.1 ≤ 12)

theorem s20_runs_height {x : Point} (hx : s20Runs x) : x.2 ≤ 8 := by
  unfold s20Runs at hx
  omega

theorem s20_bond_runs {a : ℕ} (ha : a < 15) {x : Point}
    (hx : SegmentHits (pathPos s20Path a, pathPos s20Path (a + 1)) x) :
    s20Runs x := by
  unfold s20Runs
  interval_cases a <;>
    simp [SegmentHits, OnSegment, scale4Position,
      pathPos, pathNode, s20Path, pos2] at hx <;> omega

theorem s20_obstacles_runs {s : Segment}
    (hs : s ∈ obstacles s20System s20Path) {x : Point}
    (hx : SegmentHits s x) : s20Runs x := by
  rcases hs with (hs | ⟨hadj, hleft, hright⟩) | ⟨hhead, -, hroot⟩
  · change s ∈ [
      (pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0),
      (pos2 2 0, pos2 3 0), (pos2 3 0, pos2 3 (-1)),
      (pos2 3 (-1), pos2 4 (-1)), (pos2 4 (-1), pos2 5 (-1)),
      (pos2 5 (-1), pos2 5 0), (pos2 5 0, pos2 5 1),
      (pos2 5 1, pos2 5 2), (pos2 5 2, pos2 4 2),
      (pos2 4 2, pos2 4 1), (pos2 4 1, pos2 3 1),
      (pos2 3 1, pos2 2 1), (pos2 2 1, pos2 2 2),
      (pos2 2 2, pos2 3 2)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    unfold s20Runs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SegmentHits, OnSegment, scale4Position, pos2] at hx <;> omega
  · rw [ShieldExample.rootSystem_support, Set.mem_singleton_iff] at hleft hright
    exact absurd (hleft.trans hright.symm) hadj.ne
  · rw [ShieldExample.rootSystem_support, Set.mem_singleton_iff] at hroot
    have hs_eq : s = (pos2 0 0, pos2 (-1) 0) := Prod.ext hhead hroot
    rw [hs_eq] at hx
    unfold s20Runs
    simp [SegmentHits, OnSegment, scale4Position, pos2] at hx
    omega

theorem s20_visible_south (a : ℕ) (ha : a = 0 ∨ a = 2) :
    GlueVisible s20System s20Path a south := by
  have hindex : a + 1 < s20Path.nodes.length := by
    rw [s20_length]
    rcases ha with rfl | rfl <;> omega
  refine ⟨hindex, fun s hs x hx hhit => ?_⟩
  have hr := (onOpenRay_south_iff _ _).mp hx
  have hR := s20_obstacles_runs hs hhit
  rcases ha with rfl | rfl <;>
    simp [scale4Midpoint, pathPos, pathNode, s20Path, pos2] at hr <;>
    unfold s20Runs at hR <;> omega

theorem s20_terminal_mid : glueMid s20Path 14 = (10, 8) := rfl

theorem s20_terminal_visible_north :
    GlueVisible s20System s20Path 14 north := by
  refine ⟨by rw [s20_length]; omega, fun s hs x hx hhit => ?_⟩
  have hy := s20_runs_height (s20_obstacles_runs hs hhit)
  have hr := (onOpenRay_north_iff _ _).mp hx
  have hm : scale4Midpoint (pathPos s20Path 14)
      (pathPos s20Path 15) = (10, 8) := rfl
  rw [hm] at hr
  have hgt : 8 < x.2 := hr.2
  omega

theorem s20_east (a : ℕ) (ha : a = 0 ∨ a = 2) :
    GluePoints s20Path a east := by
  rcases ha with rfl | rfl <;> rw [gluePoints_east_iff] <;> decide

/-- The ledger's shield `(0,2,14)`, including the repaired anchor obstacle. -/
theorem s20_shield : IsShield s20System s20Path 0 2 14 where
  lt_ij := by decide
  le_jk := by decide
  lt_len := by rw [s20_length]; omega
  east_i := s20_east 0 (Or.inl rfl)
  east_j := s20_east 2 (Or.inr rfl)
  same_glue := rfl
  vis_i := s20_visible_south 0 (Or.inl rfl)
  vis_j := s20_visible_south 2 (Or.inr rfl)
  vis_k := s20_terminal_visible_north
  clear := by
    intro a hia hak x hx hhit
    have hy := s20_runs_height (s20_bond_runs (by omega) hhit)
    have hr := (onOpenRay_north_iff _ _).mp hx
    have hb : shieldBase s20Path 0 2 14 = (2, 8) := rfl
    rw [hb] at hr
    have hgt : 8 < x.2 := hr.2
    omega

/-! ## The terminal pair and its edge-aware workspace certificates -/

def s20West : Position 2 := pos2 2 2

def s20East : Position 2 := pos2 3 2

/-- Only 59 fixed micro points are checked here, not routes or assemblies.
The cut core uses micro times 2 through 58. -/
theorem s20_core_gap {t : ℕ} (ht : t ≤ 58) :
    ¬ (10 < (embPt s20Path t).1 ∧
      (embPt s20Path t).1 < 16 ∧ 8 ≤ (embPt s20Path t).2) := by
  interval_cases t <;> decide

/-- The narrow vertical strip immediately east of the terminal ray is free
of the cut at and above terminal height. -/
theorem s20_off_above {x y : ℤ}
    (hx : 10 < x) (hx' : x < 16) (hy : 8 ≤ y) :
    ¬ s20_shield.cut.OnCut (x, y) := by
  intro hon
  rcases glueCut_onCut hon with ⟨t, htlo, hthi, he⟩ | hr | hr
  · change embPt s20Path t = (x, y) at he
    have ht : t ≤ 58 := by omega
    have hgap := s20_core_gap ht
    rw [he] at hgap
    exact hgap ⟨hx, hx', hy⟩
  · rw [onOpenRay_vert_iff,
      positionPath_vertexAt s20Path (by rw [s20_length]; omega),
      positionPath_vertexAt s20Path (by rw [s20_length]; omega)] at hr
    have hcol : x = 2 := by
      simpa [scale4Midpoint, pathPos, pathNode, s20Path, pos2] using hr.1
    omega
  · rw [onOpenRay_vert_iff,
      positionPath_vertexAt s20Path (by rw [s20_length]; omega),
      positionPath_vertexAt s20Path (by rw [s20_length]; omega)] at hr
    have hcol : x = 10 := by
      simpa [scale4Midpoint, pathPos, pathNode, s20Path, pos2] using hr.1
    omega

theorem s20_right_at_top (x : ℤ) (hx : 10 < x) (hx' : x < 16) :
    s20_shield.cut.StrictRight (x, 8) := by
  have hoff : ∀ n : ℕ, 0 ≤ n →
      ¬ s20_shield.cut.OnCut (x, 8 + (n : ℤ)) := by
    intro n _
    exact s20_off_above hx hx' (by omega)
  have hcal := s20_shield.cut.g1_18_up rfl rfl
    (x, 8) 0 (Or.inl rfl)
    (fun n => (x, 8 + (n : ℤ))) (fun _ => rfl) hoff 0 le_rfl
  have hcol : s20_shield.cut.X1 ≤ x := by
    change (10 : ℤ) ≤ x
    omega
  simpa using hcal.2.2.mpr hcol

theorem s20_bar_segment (t : ℕ) :
    segPt s20West s20East t = (8 + (t : ℤ), 8) := by
  apply Prod.ext <;> simp [segPt, s20West, s20East, pos2]

theorem s20_bar_closedRight (t : ℕ) (ht : t ≤ 4) :
    s20_shield.cut.ClosedRight (8 + (t : ℤ), 8) := by
  by_cases hsmall : t ≤ 2
  · left
    have hon := s20_shield.onCut_segPt (n := 14) (t := t)
      (by decide) le_rfl ht (fun h => by omega) (fun _ => hsmall)
    change s20_shield.cut.OnCut (segPt s20West s20East t) at hon
    rwa [s20_bar_segment] at hon
  · right
    exact s20_right_at_top _ (by omega) (by omega)

theorem s20_bar_rightEdge (t : ℕ) (ht : t < 4) {e : UnitEdge}
    (he : e.Traverses (8 + (t : ℤ), 8)
      (8 + ((t + 1 : ℕ) : ℤ), 8)) :
    s20_shield.cut.RightEdge e := by
  by_cases hsmall : t ≤ 1
  · have he' : e.Traverses
        (segPt (pathPos s20Path 14) (pathPos s20Path 15) t)
        (segPt (pathPos s20Path 14) (pathPos s20Path 15) (t + 1)) := by
      change e.Traverses (segPt s20West s20East t)
        (segPt s20West s20East (t + 1))
      simpa only [s20_bar_segment] using he
    exact s20_shield.rightEdge_segPt (n := 14) (t := t)
      (by decide) le_rfl ht (fun h => by omega) (fun _ => by omega) he'
  · right
    have hR := s20_right_at_top (8 + ((t + 1 : ℕ) : ℤ))
      (by omega) (by omega)
    obtain ⟨hlo, hhi, -⟩ := s20_shield.cut.flank_parity_of_offcut he hR.1
    exact ⟨by unfold TwoEndedCut.RightCell; rw [hlo]; exact hR.2,
      by unfold TwoEndedCut.RightCell; rw [hhi]; exact hR.2⟩

theorem s20_bar_point {x : Point}
    (hy : x.2 = 8) (hlo : 8 ≤ x.1) (hhi : x.1 ≤ 12) :
    s20_shield.cut.ClosedRight x := by
  let t : ℕ := (x.1 - 8).toNat
  have hcast : (t : ℤ) = x.1 - 8 := Int.toNat_of_nonneg (by omega)
  have ht : t ≤ 4 := by omega
  have hx : x = (8 + (t : ℤ), 8) := Prod.ext (by omega) hy
  rw [hx]
  exact s20_bar_closedRight t ht

/-- Both orientations of every unit edge in the short horizontal bar
have the required right-shore certificate. -/
theorem s20_bar_edge {x y : Point}
    (hxrow : x.2 = 8) (hxlo : 8 ≤ x.1) (hxhi : x.1 ≤ 12)
    (hyrow : y.2 = 8) (hylo : 8 ≤ y.1) (hyhi : y.1 ≤ 12)
    {e : UnitEdge} (he : e.Traverses x y) :
    s20_shield.cut.RightEdge e := by
  cases e with
  | horizontal b =>
      have hb : b.2 = 8 ∧ 8 ≤ b.1 ∧ b.1 < 12 := by
        have h := he
        simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip,
          Prod.ext_iff] at h
        omega
      let t : ℕ := (b.1 - 8).toNat
      have hcast : (t : ℤ) = b.1 - 8 := Int.toNat_of_nonneg (by omega)
      have ht : t < 4 := by omega
      have hbpos : b = (8 + (t : ℤ), 8) := Prod.ext (by omega) hb.1
      apply s20_bar_rightEdge t ht
      refine Or.inl ⟨?_, ?_⟩
      · simpa only [UnitEdge.base] using hbpos.symm
      · apply Prod.ext
        · dsimp only [UnitEdge.tip]
          omega
        · dsimp only [UnitEdge.tip]
          exact hb.1.symm
  | vertical b =>
      have h := he
      simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip,
        Prod.ext_iff] at h
      omega

/-- `AB` is the translated edge `P₉P₁₀ - (2,0)`, with either orientation. -/
theorem s20_bridge_graph {a b : Position 2}
    (hab : (a = s20West ∧ b = s20East) ∨
      (a = s20East ∧ b = s20West)) :
    GraphEdge s20Path 0 2 14 a b := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inr (Or.inr ⟨9, by decide, by decide, ?_⟩)
    apply Sym2.eq_iff.mpr
    right
    constructor <;> funext d <;> fin_cases d <;> rfl
  · refine Or.inr (Or.inr ⟨9, by decide, by decide, ?_⟩)
    apply Sym2.eq_iff.mpr
    left
    constructor <;> funext d <;> fin_cases d <;> rfl

/-- An inserted `AB` or `BA` edge is admissible geometrically, not just an
edge of the finite graph. -/
theorem s20_bridge {a b : Position 2}
    (hab : (a = s20West ∧ b = s20East) ∨
      (a = s20East ∧ b = s20West)) :
    InsBond s20_shield a b := by
  refine ⟨s20_bridge_graph hab, ?_, ?_⟩
  · intro t ht
    apply s20_bar_point
    all_goals
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [segPt, s20West, s20East, pos2] <;> omega
  · intro t ht e he
    apply s20_bar_edge (x := segPt a b t) (y := segPt a b (t + 1))
      ?_ ?_ ?_ ?_ ?_ ?_ he
    all_goals
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [segPt, s20West, s20East, pos2] <;> omega

theorem s20_endpoint_graph {z : Position 2}
    (hz : z = s20West ∨ z = s20East) :
    GraphVertex s20Path 0 2 14 z := by
  rcases hz with rfl | rfl
  · exact Or.inr (Or.inl ⟨14, by decide, le_rfl, rfl⟩)
  · refine Or.inr (Or.inr ⟨9, by decide, by decide, ?_⟩)
    funext d
    fin_cases d <;> rfl

theorem s20_terminal_point_bounds {q : List (Position 2)}
    (hlast : lastPos q = s20West ∨ lastPos q = s20East)
    {x : Point} (hx : TerminalPt s20Path 14 q x) :
    x.2 = 8 ∧ 8 ≤ x.1 ∧ x.1 ≤ 12 := by
  rcases hlast with hlast | hlast <;>
    simp [TerminalPt, hlast, s20_terminal_mid, s20West, s20East, pos2] at hx <;>
    exact ⟨by omega, by omega, by omega⟩

/-- The terminal half segment is checked independently, so truncating at
an earlier terminal does not assume the old terminal certificate suffices. -/
theorem s20_terminal_checked {q : List (Position 2)}
    (hlast : lastPos q = s20West ∨ lastPos q = s20East) :
    TermOK s20_shield q := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hlast with hlast | hlast <;>
      simp [Terminal, hlast, s20_terminal_mid, s20West, s20East, pos2]
  · intro x hx
    obtain ⟨hy, hlo, hhi⟩ := s20_terminal_point_bounds hlast hx
    exact s20_bar_point hy hlo hhi
  · intro x y hstep hx hy e he
    obtain ⟨hxrow, hxlo, hxhi⟩ := s20_terminal_point_bounds hlast hx
    obtain ⟨hyrow, hylo, hyhi⟩ := s20_terminal_point_bounds hlast hy
    exact s20_bar_edge hxrow hxlo hxhi hyrow hylo hyhi he

/-- A finite vertex check, not an enumeration of candidate paths. -/
theorem s20_graph_terminal_vertex {x : Position 2}
    (hG : GraphVertex s20Path 0 2 14 x)
    (hcol : x 0 = 2 ∨ x 0 = 3) (hy : 2 ≤ x 1) :
    x = s20West ∨ x = s20East := by
  rcases hG with rfl | ⟨n, hnlo, hnhi, rfl⟩ | ⟨n, hnlo, hnhi, rfl⟩
  · norm_num [pathPos, pathNode, s20Path, pos2] at hcol
  · interval_cases n <;>
      (try norm_num [pathPos, pathNode, s20Path, pos2] at hcol) <;>
      (try norm_num [pathPos, pathNode, s20Path, pos2] at hy)
    all_goals
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
  · interval_cases n <;>
      (try norm_num [Position.translate, backShift, pathPos, pathNode,
        s20Path, pos2] at hcol) <;>
      (try norm_num [Position.translate, backShift, pathPos, pathNode,
        s20Path, pos2] at hy)
    all_goals
      first
      | (left; funext d; fin_cases d <;> rfl)
      | (right; funext d; fin_cases d <;> rfl)

theorem s20_endpoint_cases {q : List (Position 2)}
    (hq : Admissible s20_shield q) :
    lastPos q = s20West ∨ lastPos q = s20East := by
  have hlen := two_le_length_of_take hq.firstTwo
  have hne : q ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp at hlen
  have hmem : lastPos q ∈ q := by
    rw [lastPos_eq hne]
    exact List.getLast_mem hne
  have hG := hq.vertices (lastPos q) hmem
  have hterm := hq.terminal
  unfold Terminal at hterm
  rw [s20_terminal_mid] at hterm
  dsimp only at hterm
  exact s20_graph_terminal_vertex hG (by omega) (by omega)

theorem s20_admissible_height {q : List (Position 2)}
    (hq : Admissible s20_shield q) : height q = 2 := by
  rw [height_eq_lastPos]
  rcases s20_endpoint_cases hq with h | h <;> rw [h] <;> rfl

theorem s20_endpoint_ne_initial {z : Position 2}
    (hz : z = s20West ∨ z = s20East) :
    z ≠ pathPos s20Path 0 ∧ z ≠ pathPos s20Path 1 := by
  rcases hz with rfl | rfl <;> constructor <;> intro h
  all_goals
    have hx := congrFun h 0
    norm_num [s20West, s20East, pathPos, pathNode, s20Path, pos2] at hx

/-! ## Structural transfer of admissibility -/

private theorem s20_tail_prefix {α : Type*} {u v : List α}
    (hu : u <+: v) : u.tail <+: v.tail := by
  obtain ⟨r, rfl⟩ := hu
  cases u with
  | nil => exact List.nil_prefix
  | cons a u => exact ⟨r, rfl⟩

private theorem s20_split_mem {α : Type*} {z : α} {r : List α}
    (hz : z ∈ r) : ∃ pre suffix, r = pre ++ z :: suffix := by
  induction r with
  | nil => simp at hz
  | cons a r ih =>
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨[], r, rfl⟩
      · obtain ⟨pre, suffix, hr⟩ := ih hz
        exact ⟨a :: pre, suffix, by simp [hr]⟩

section Transfer

variable {Label : Type*} [DecidableEq Label]
variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
variable {i j k : ℕ} {h : IsShield S P i j k}

/-- A prefix remains admissible when it retains the initial pair and has
a separately checked terminal half segment. -/
theorem s20_admissible_prefix {q u : List (Position 2)}
    (hq : Admissible h q) (hu : u <+: q) (hlen : 2 ≤ u.length)
    (hterm : TermOK h u) : Admissible h u := by
  have hfirst : u.take 2 = [pathPos P i, pathPos P (i + 1)] := by
    have he : u.take 2 = q.take 2 := by
      obtain ⟨r, rfl⟩ := hu
      rw [List.take_append_of_le_length hlen]
    exact he.trans hq.firstTwo
  refine admissible_of_pairs h hq hfirst
    (hq.nodup.sublist hu.sublist) ?_ ?_ (Or.inr hterm)
  · intro x hx
    exact Or.inl ((s20_tail_prefix hu).subset hx)
  · intro e he
    left
    obtain ⟨r, hr⟩ := s20_tail_prefix hu
    simpa only [hr] using (pairs_mem_append_left (m := r) he)

/-- Adding one fresh endpoint preserves admissibility when the new bond
and the new terminal are checked. No enumeration of paths is involved. -/
theorem s20_admissible_append {q : List (Position 2)}
    (hq : Admissible h q) (z : Position 2) (hz : z ∉ q)
    (hvertex : GraphVertex P i j k z)
    (hbond : InsBond h (lastPos q) z)
    (hterm : TermOK h (q ++ [z])) :
    Admissible h (q ++ [z]) := by
  have hlen := two_le_length_of_take hq.firstTwo
  have htail : (q ++ [z]).tail = q.tail ++ [z] := by
    obtain ⟨rest, hr⟩ := adm_cons hq
    rw [hr]
    rfl
  have hfirst : (q ++ [z]).take 2 =
      [pathPos P i, pathPos P (i + 1)] := by
    rw [List.take_append_of_le_length hlen]
    exact hq.firstTwo
  have hnd : (q ++ [z]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hq.nodup, by simp, ?_⟩
    intro x hx y hy hxy
    have hyz : y = z := by simpa only [List.mem_singleton] using hy
    subst y
    subst x
    exact hz hx
  refine admissible_of_pairs h hq hfirst hnd ?_ ?_ (Or.inr hterm)
  · intro x hx
    rw [htail] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · have hxz : x = z := by simpa only [List.mem_singleton] using hx
      subst x
      refine Or.inr ⟨hvertex, ?_⟩
      simpa only [segPt_four] using hbond.2.1 4 (by decide)
  · intro e he
    simp only [htail] at he
    rcases pairs_append he with he | he | ⟨hpos, hsingle, heq⟩
    · exact Or.inl he
    · simp at he
    · right
      have hlast : q.tail[q.tail.length - 1]'(by omega) = lastPos q := by
        rw [adm_lastPos hq, lastPos_eq (adm_tail_ne hq), List.getLast_eq_getElem]
      rw [heq]
      simpa only [List.getElem_singleton, hlast] using hbond

end Transfer

/-! ## Every candidate has a comparable, equal-height companion -/

/-- If the other terminal has been visited, stop there; otherwise append
it. The new terminal half segment and, in the second case, the whole
inserted bond are checked above. -/
theorem s20_companion_at_other {q : List (Position 2)}
    (hq : Admissible s20_shield q) {z : Position 2}
    (hz : z = s20West ∨ z = s20East)
    (hne : z ≠ lastPos q)
    (hbridge : InsBond s20_shield (lastPos q) z) :
    ∃ q', Admissible s20_shield q' ∧
      (s20StrictPrefix q' q ∨ s20StrictPrefix q q') ∧ lastPos q' = z := by
  classical
  by_cases hmem : z ∈ q
  · obtain ⟨rest, hform⟩ := adm_cons hq
    obtain ⟨hzfirst, hzsecond⟩ := s20_endpoint_ne_initial hz
    have hrest : z ∈ rest := by
      rw [hform] at hmem
      simpa only [List.mem_cons, hzfirst, hzsecond, false_or] using hmem
    obtain ⟨pre, suffix, hsplit⟩ := s20_split_mem hrest
    let q' : List (Position 2) :=
      pathPos s20Path 0 :: pathPos s20Path 1 :: (pre ++ [z])
    have hp : q' <+: q := by
      refine ⟨suffix, ?_⟩
      simp [q', hform, hsplit, List.append_assoc]
    have hlength : 2 ≤ q'.length := by simp [q']
    have hlast : lastPos q' = z := by
      change lastPos ((pathPos s20Path 0 :: pathPos s20Path 1 :: pre) ++ [z]) = z
      exact lastPos_concat _ _
    have hterm : TermOK s20_shield q' :=
      s20_terminal_checked (by rw [hlast]; exact hz)
    have hadm := s20_admissible_prefix hq hp hlength hterm
    have hproper : q' ≠ q := by
      intro heq
      apply hne
      exact hlast.symm.trans (congrArg lastPos heq)
    exact ⟨q', hadm, Or.inl ⟨hp, hproper⟩, hlast⟩
  · have hlast : lastPos (q ++ [z]) = z := lastPos_concat q z
    have hterm : TermOK s20_shield (q ++ [z]) :=
      s20_terminal_checked (by rw [hlast]; exact hz)
    have hadm := s20_admissible_append hq z hmem
      (s20_endpoint_graph hz) hbridge hterm
    have hproper : q ≠ q ++ [z] := by
      intro heq
      have heqlen := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at heqlen
      omega
    exact ⟨q ++ [z], hadm, Or.inr ⟨⟨[z], rfl⟩, hproper⟩, hlast⟩

/-- **S20's structural obstruction.** For every unfiltered admissible
candidate there is a strict prefix or strict extension which is also
admissible and has exactly the same terminal height. -/
theorem s20_equal_height_companion {q : List (Position 2)}
    (hq : Admissible s20_shield q) :
    ∃ q', Admissible s20_shield q' ∧
      (s20StrictPrefix q' q ∨ s20StrictPrefix q q') ∧ height q' = height q := by
  obtain ⟨z, hz, hne, hbridge⟩ :
      ∃ z : Position 2, (z = s20West ∨ z = s20East) ∧
        z ≠ lastPos q ∧ InsBond s20_shield (lastPos q) z := by
    rcases s20_endpoint_cases hq with hwest | heast
    · refine ⟨s20East, Or.inr rfl, ?_,
        s20_bridge (Or.inl ⟨hwest, rfl⟩)⟩
      rw [hwest]
      exact s22_pos2_ne (Or.inl (by decide))
    · refine ⟨s20West, Or.inl rfl, ?_,
        s20_bridge (Or.inr ⟨heast, rfl⟩)⟩
      rw [heast]
      exact s22_pos2_ne (Or.inl (by decide))
  obtain ⟨q', hadm, hprefix, hlast⟩ :=
    s20_companion_at_other hq hz hne hbridge
  exact ⟨q', hadm, hprefix,
    (s20_admissible_height hadm).trans (s20_admissible_height hq).symm⟩

/-- The printed height-filtered family is empty on the concrete fixture. -/
theorem s20_printed_family_empty :
    {q : List (Position 2) | s20PrintedFamily s20_shield q} = ∅ := by
  ext q
  change s20PrintedFamily s20_shield q ↔ False
  constructor
  · rintro ⟨hq, hfilter⟩
    obtain ⟨q', hq', hprefix, hheight⟩ := s20_equal_height_companion hq
    have hlt := hfilter q' hq' hprefix
    rw [hheight] at hlt
    exact (lt_irrefl (height q)) hlt
  · exact False.elim

/-- **MRW20-S20, mrw. 1143–1146.** The actual sixteen-tile producible
path has shield `(0,2,14)`. The repository's unfiltered candidate family
is nonempty on that very shield, whereas the transcribed printed family
is empty. Its nonemptiness is therefore not implied by the existence of
the source route. -/
theorem s20_printed_false :
    ProduciblePath s20System s20Path ∧
      IsShield s20System s20Path 0 2 14 ∧
      (Route.candidates s20_shield).Nonempty ∧
      {q : List (Position 2) | s20PrintedFamily s20_shield q} = ∅ := by
  exact ⟨s20_path_producible, s20_shield,
    Route.candidates_nonempty s20_shield, s20_printed_family_empty⟩

end Tile.MRW20.ErrataProofSteps
