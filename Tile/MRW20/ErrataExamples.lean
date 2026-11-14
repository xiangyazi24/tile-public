/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.WorkspaceExamples
import Tile.MRW20.ShieldInduction

/-!
# Tile.MRW20.ErrataExamples (compiled in the accepted closure, the accepted build master c6daa3731)

Concrete F4 and two-type fixtures against the declarations supplied in the source analysis.

The unconditional SpecialState and separator-shore theorem are NOT claimed
in this module. The SpecialState construction is explicitly conditional on
the one remaining cut-membership exclusion, at the micro point (11, 0).
No new assumption is installed as an axiom.
-/

namespace Tile
namespace MRW20
namespace ErrataExamples

open Geometry Geometry.Planar ATAM ATAM.Paths

/-! ## F4: the existing four-node, all-glue example -/

abbrev sysF4 : System 2 Unit := ShieldExample.sysE

abbrev pathF4 : TypedPath 2 sysF4.glue.interactionLaw :=
  ShieldExample.pathF

theorem f4_isShield : IsShield sysF4 pathF4 0 1 2 :=
  ShieldExample.shieldF

theorem f4_producible : ProduciblePath sysF4 pathF4 :=
  ShieldExample.pathF_producible

theorem f4_vector :
    pathPos pathF4 1 - pathPos pathF4 0 = pos2 1 0 := by
  funext d
  fin_cases d <;> rfl

theorem f4_last_position : pathPos pathF4 3 = pos2 3 0 := rfl

/-- H1--H3, supplied by the compiled initial-state theorem. -/
theorem f4_initial :
    PartialState f4_isShield 2 2 0 0 (initialCurve pathF4 2) :=
  f4_isShield.initial_partialState ShieldExample.domF

/-- The five micro points of E[P[1..2]] + w. -/
theorem f4_transEmb_cases {x : Point}
    (hx : TransEmb pathF4 0 1 1 2 1 x) :
    x = (8, 0) ∨ x = (9, 0) ∨ x = (10, 0) ∨
      x = (11, 0) ∨ x = (12, 0) := by
  rcases hx with ⟨t, ht, ht', rfl⟩
  have h4 : 4 ≤ t := by omega
  have h8 : t ≤ 8 := by omega
  interval_cases t <;> decide

/-- The first three shifted micro points belong to the exit half. -/
theorem f4_exitHalf_of_transEmb_of_le {x : Point}
    (hx : TransEmb pathF4 0 1 1 2 1 x) (hle : x.1 ≤ 10) :
    ExitHalfPoint pathF4 2 x := by
  rcases f4_transEmb_cases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨8, by decide, by decide, rfl⟩
  · exact ⟨9, by decide, by decide, rfl⟩
  · exact ⟨10, by decide, by decide, rfl⟩
  · change (11 : ℤ) ≤ 10 at hle
    omega
  · change (12 : ℤ) ≤ 10 at hle
    omega

/-- The initial boundary g has no point east of micro column 10. -/
theorem f4_boundary_x_le {x : Point}
    (hx : StateBoundaryPoint pathF4 2 2 (initialCurve pathF4 2) x) :
    x.1 ≤ 10 := by
  rcases hx with ⟨z, hz, rfl⟩ | ⟨t, ht, ht', rfl⟩ | hr
  · change (8 : ℤ) ≤ 10
    decide
  · have h8 : 8 ≤ t := by omega
    have h10 : t ≤ 10 := by omega
    interval_cases t <;> decide
  · have hh := (onOpenRay_north_iff _ _).mp hr
    have hm : glueMid pathF4 2 = (10, 0) := rfl
    rw [hm] at hh
    dsimp only at hh
    omega

/-- SC-H4' for the boundary g, without any extra hypothesis. -/
theorem f4_bdry_half (x : Point)
    (hx : TransEmb pathF4 0 1 1 2 1 x)
    (hb : StateBoundaryPoint pathF4 2 2 (initialCurve pathF4 2) x) :
    ExitHalfPoint pathF4 2 x :=
  f4_exitHalf_of_transEmb_of_le hx (f4_boundary_x_le hb)

/-- H3 excludes the last shifted micro point from the original shield cut. -/
theorem f4_cut_misses_12 : ¬ f4_isShield.cut.OnCut (12, 0) :=
  (f4_initial.sep 1 (by decide)).2 0 le_rfl

/-- Conditional construction. The premise at (11,0) remains to be proved. -/
theorem f4_specialState_of_cut_misses_11
    (h11 : ¬ f4_isShield.cut.OnCut (11, 0)) :
    SpecialState f4_isShield 2 1 2 0 0 (initialCurve pathF4 2) where
  toPartialState := f4_initial
  lo := by decide
  um := by decide
  m_le_k := le_rfl
  shift_k := by decide
  typed := rfl
  shift_k1 := by decide
  cut_half := by
    intro x hx hc
    rcases f4_transEmb_cases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨8, by decide, by decide, rfl⟩
    · exact ⟨9, by decide, by decide, rfl⟩
    · exact ⟨10, by decide, by decide, rfl⟩
    · exact False.elim (h11 hc)
    · exact False.elim (f4_cut_misses_12 hc)
  bdry_half := f4_bdry_half

/-- The outstanding cut exclusion is exactly the outstanding SpecialState
obligation for these fixed data. This does not discharge either side. -/
theorem f4_specialState_iff_cut_misses_11 :
    SpecialState f4_isShield 2 1 2 0 0 (initialCurve pathF4 2) ↔
      ¬ f4_isShield.cut.OnCut (11, 0) := by
  constructor
  · intro hs hc
    have hx : TransEmb pathF4 0 1 1 2 1 (11, 0) :=
      ⟨7, by decide, by decide, rfl⟩
    rcases hs.cut_half (11, 0) hx hc with ⟨t, ht, ht', he⟩
    have h8 : 8 ≤ t := by omega
    have h10 : t ≤ 10 := by omega
    interval_cases t
    · exact (by decide : embPt pathF4 8 ≠ (11, 0)) he
    · exact (by decide : embPt pathF4 9 ≠ (11, 0)) he
    · exact (by decide : embPt pathF4 10 ≠ (11, 0)) he
  · exact f4_specialState_of_cut_misses_11

/-- The shield cut of F4 misses the scale-four point `(11, 0)`: its micro walk stops at
`(10, 0)` and its tails lie on the columns `x = 2` and `x = 10`. -/
theorem f4_cut_misses_11 : ¬ f4_isShield.cut.OnCut (11, 0) := by
  intro hon
  rcases glueCut_onCut hon with ⟨t, h1, h2, he⟩ | hr | hr
  · change embPt pathF4 t = (11, 0) at he
    have h1' : 2 ≤ t := by omega
    have h2' : t ≤ 10 := by omega
    interval_cases t <;> exact absurd he (by decide)
  · rw [onOpenRay_vert_iff, positionPath_vertexAt pathF4 (by simp [pathF4, ShieldExample.pathF]),
      positionPath_vertexAt pathF4 (by simp [pathF4, ShieldExample.pathF])] at hr
    simp [scale4Midpoint, pathPos, pathNode, pathF4, ShieldExample.pathF,
      AxisSign.coefficient] at hr
  · rw [onOpenRay_vert_iff, positionPath_vertexAt pathF4 (by simp [pathF4, ShieldExample.pathF]),
      positionPath_vertexAt pathF4 (by simp [pathF4, ShieldExample.pathF])] at hr
    simp [scale4Midpoint, pathPos, pathNode, pathF4, ShieldExample.pathF,
      AxisSign.coefficient] at hr

/-- **Unconditional SpecialState on F4**: `(u, m, v) = (1, 2, 2)`, `s = 0`, `a = 0`. -/
theorem f4_specialState :
    SpecialState f4_isShield 2 1 2 0 0 (initialCurve pathF4 2) :=
  f4_specialState_of_cut_misses_11 f4_cut_misses_11

/-! ## Empty-common-prefix fixture -/

/-- The Boolean parameter changes only the unused north port. -/
def abTile (b : Bool) : TileType 2 (GluePort Unit) :=
  fun d => if d = north then (if b then none else some ()) else some ()

def tileA : TileType 2 (GluePort Unit) := abTile false

def tileB : TileType 2 (GluePort Unit) := abTile true

theorem ab_tile_ne : tileA ≠ tileB := by
  intro h
  have hn := congrFun h north
  change (some () : GluePort Unit) = none at hn
  cases hn

theorem ab_only_north (d : Direction 2) (hd : d ≠ north) :
    tileA d = tileB d := by
  simp [tileA, tileB, abTile, hd]

theorem ab_horizontal_ports :
    tileA east = some () ∧ tileB east = some () ∧
      tileA west = some () ∧ tileB west = some () :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ab_north_ports :
    tileA north = some () ∧ tileB north = none :=
  ⟨rfl, rfl⟩

/-- Strength-one glue, temperature one, seed A@(-1,0), two tile types.
Finset.cons avoids a classical equality decision for tile functions. -/
def sysAB : System 2 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := Finset.cons tileA {tileB} (by
    simpa only [Finset.mem_singleton] using ab_tile_ne)
  seed := System.SingletonRoot.raw (pos2 (-1) 0) tileA
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ tileA
  seed_usesOnly := by
    intro p c hc
    by_cases hp : p = pos2 (-1) 0
    · subst hp
      rw [System.SingletonRoot.raw_root] at hc
      cases hc
      simp
    · rw [System.SingletonRoot.raw_of_ne tileA hp] at hc
      cases hc
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ (pos2 (-1) 0) tileA)

theorem sysAB_support : sysAB.seed.support = {pos2 (-1) 0} :=
  System.SingletonRoot.raw_support _ tileA

/-- Every horizontal A/B combination binds. -/
theorem ab_step_east (a b : Bool) (x y : ℤ) :
    PositiveRouteStep sysAB.glue.interactionLaw
      (pos2 x y, abTile a) (pos2 (x + 1) y, abTile b) := by
  refine ⟨west, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [pos2, Position.translate, west, Direction.step,
        AxisSign.coefficient]
  · have hw : ∀ c : Bool, abTile c west = some () := by
      intro c
      cases c <;> decide
    have he : ∀ c : Bool, abTile c west.opposite = some () := by
      intro c
      cases c <;> decide
    show 0 < sysAB.glue.interactionLaw.strength
      (abTile b west) (abTile a west.opposite)
    rw [hw b, he a]
    decide

/-- Row-zero positions 0,1,2,3, with types A,A,B,A. -/
def pathAB : TypedPath 2 sysAB.glue.interactionLaw where
  nodes := [(pos2 0 0, tileA), (pos2 1 0, tileA),
    (pos2 2 0, tileB), (pos2 3 0, tileA)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_
        (List.IsChain.cons_cons ?_ (List.isChain_singleton _)))
    · exact ab_step_east false false 0 0
    · exact ab_step_east false true 1 0
    · exact ab_step_east true false 2 0

theorem pathAB_anchored :
    SeedAnchored sysAB (pos2 (-1) 0, tileA) pathAB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 (-1) 0) tileA
      (pos2 (-1) 0) = some tileA
    exact System.SingletonRoot.raw_root _ tileA
  · simpa [pathAB, TypedPath.head, tileA] using
      ab_step_east false false (-1) 0
  · intro n hn
    simp only [pathAB, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp [sysAB]
  · intro n hn
    simp only [pathAB, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 0 0) tileA
        (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 1 0) tileA
        (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 2 0) tileA
        (ShieldExample.pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne
        (root := pos2 (-1) 0) (p := pos2 3 0) tileA
        (ShieldExample.pos2_ne (by decide))

theorem f4ab_producible : ProduciblePath sysAB pathAB :=
  ⟨_, pathAB_anchored⟩

theorem obstaclesAB_row0 :
    ∀ s ∈ obstacles sysAB pathAB, s.1 1 = 0 ∧ s.2 1 = 0 := by
  rintro s ((hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩)
  · change s ∈ [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0),
      (pos2 2 0, pos2 3 0)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [sysAB_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [sysAB_support, Set.mem_singleton_iff] at h2
    rw [h1, h2]
    exact ⟨rfl, rfl⟩

theorem visAB (a : ℕ) (ha : a < 3) (e : Direction 2)
    (he : e = north ∨ e = south) :
    GlueVisible sysAB pathAB a e := by
  refine ⟨by simp [pathAB]; omega,
    fun s hs x hx =>
      ShieldExample.row0_not_hits (obstaclesAB_row0 s hs) ?_ he hx⟩
  interval_cases a <;> rfl

theorem eastAB (a : ℕ) (ha : a < 3) :
    GluePoints pathAB a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [pathAB]; omega, ?_⟩
  interval_cases a <;> decide

theorem f4ab_isShield : IsShield sysAB pathAB 0 1 2 where
  lt_ij := by decide
  le_jk := by decide
  lt_len := by simp [pathAB]
  east_i := eastAB 0 (by decide)
  east_j := eastAB 1 (by decide)
  same_glue := rfl
  vis_i := visAB 0 (by decide) _ (Or.inr rfl)
  vis_j := visAB 1 (by decide) _ (Or.inr rfl)
  vis_k := visAB 2 (by decide) _ (Or.inl rfl)
  clear := by
    intro a ha hak x hx
    interval_cases a <;>
      exact ShieldExample.row0_not_hits
        ⟨rfl, rfl⟩ (by rfl) (Or.inl rfl) hx

def wAB : Position 2 := pathPos pathAB 1 - pathPos pathAB 0

theorem f4ab_vector : wAB = pos2 1 0 := by
  funext d
  fin_cases d <;> rfl

/-- The route start is P_1 = P_2 - w. -/
theorem f4ab_start_position :
    pathPos pathAB 1 = pathPos pathAB 2 - wAB := by
  funext d
  fin_cases d <;> rfl

/-- The two tiles competing for that position have different types. -/
theorem f4ab_type_mismatch :
    (pathNode pathAB 1).2 ≠ (pathNode pathAB 2).2 :=
  ab_tile_ne

/-- Bounded comparison of the two suffixes at route index r.
Both pathNode occurrences are within the actual path. -/
def abConflictAt (r : ℕ) : Prop :=
  r + 1 < pathAB.nodes.length ∧
    r + 2 < pathAB.nodes.length ∧
    pathPos pathAB (r + 1) = pathPos pathAB (r + 2) - wAB ∧
    (pathNode pathAB (r + 1)).2 ≠ (pathNode pathAB (r + 2)).2

theorem f4ab_conflict_zero : abConflictAt 0 :=
  ⟨by decide, by decide, f4ab_start_position, f4ab_type_mismatch⟩

theorem f4ab_firstConflict :
    abConflictAt 0 ∧ ∀ r : ℕ, r < 0 → ¬ abConflictAt r := by
  refine ⟨f4ab_conflict_zero, ?_⟩
  intro r hr
  omega

/-- The unshifted suffix starting at P_1. -/
def routeAB : List (Position 2 × TileType 2 (GluePort Unit)) :=
  pathAB.nodes.drop 1

/-- The suffix starting at P_2, translated by -w. -/
def translatedRouteAB : List (Position 2 × TileType 2 (GluePort Unit)) :=
  (pathAB.nodes.drop 2).map (fun n => (n.1 - wAB, n.2))

/-- Every common typed prefix is empty; this is stronger than take 0 = []. -/
theorem f4ab_emptyCommonPrefix
    (R U V : List (Position 2 × TileType 2 (GluePort Unit)))
    (hR : R ++ U = routeAB)
    (hT : R ++ V = translatedRouteAB) :
    R = [] := by
  cases R with
  | nil => rfl
  | cons p tail =>
    change p :: (tail ++ U) =
      (pos2 1 0, tileA) ::
        [(pos2 2 0, tileB), (pos2 3 0, tileA)] at hR
    change p :: (tail ++ V) =
      (pos2 2 0 - wAB, tileB) ::
        [(pos2 3 0 - wAB, tileA)] at hT
    have ha : p.2 = tileA :=
      congrArg Prod.snd (List.cons.inj hR).1
    have hb : p.2 = tileB :=
      congrArg Prod.snd (List.cons.inj hT).1
    exact False.elim (ab_tile_ne (ha.symm.trans hb))

end ErrataExamples
end MRW20
end Tile
