/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Theorem46

/-!
# MRW20 §4 non-vacuity: the east line at `t = s = 1`, `K = 10240` (row 45)

PLAN §5.11.7 (P10-3:192; r10-dot:400): on SL4's one-type temperature-one plane system
(`ATAM.Transport2D.Example.planeSystem`: one tile type with glue `()` of strength one on all
sides, seed one tile at the origin), the east line `(1,0), (2,0), …, (10241,0)` satisfies every
hypothesis of `theorem_4_6_of_shieldLemma`: it is producible, every other tile is strictly west of
the last one, and the last tile is `10241 ≥ K(1,1) = 10240` east of the seed tile.  The same path
satisfies `LastUniqueEast`, the common hypothesis of Lemmas 4.1–4.5.
-/

namespace Tile
namespace MRW20
namespace Sec4Examples

open Geometry ATAM ATAM.Paths ATAM.Transport2D ATAM.Transport2D.Example

/-- The east ray `(1,0), (2,0), …` of `allTile`. -/
def eastRay : TypedRay 2 planeSystem.glue.interactionLaw where
  node n := (pt2 ((n : ℤ) + 1) 0, allTile)
  injective := by
    intro m n h
    have h0 := congrFun h 0
    simp only [pt2] at h0
    have : ((m : ℤ) + 1) = (n : ℤ) + 1 := h0
    omega
  step n := by
    show PositiveRouteStep _ (pt2 ((n : ℤ) + 1) 0, allTile)
      (pt2 (((n + 1 : ℕ) : ℤ) + 1) 0, allTile)
    push_cast
    exact allTile_step _ 0

/-- The east line with `10241` tiles. -/
def line : TypedPath 2 planeSystem.glue.interactionLaw := eastRay.prefixPath 10240

theorem line_length : line.nodes.length = 10241 := by simp [line]

theorem line_node {k : ℕ} (hk : k < line.nodes.length) :
    line.nodes[k] = (pt2 ((k : ℤ) + 1) 0, allTile) := by
  simp [line, eastRay]

theorem line_last : line.last = (pt2 10241 0, allTile) := by
  rw [TypedPath.last, List.getLast_eq_getElem, line_node]
  rw [line_length]
  norm_num

theorem mem_line {z : Node 2 (GluePort Unit)} (hz : z ∈ line.nodes) :
    ∃ k, k < 10241 ∧ z = eastRay.node k := by
  unfold line at hz
  rw [TypedRay.prefixPath_nodes] at hz
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
  exact ⟨k, List.mem_range.1 hk, rfl⟩

theorem pt2_zero_ne (k : ℕ) : pt2 ((k : ℤ) + 1) 0 ≠ pt2 0 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [pt2] at h0
  have : ((k : ℤ) + 1) = 0 := h0
  omega

theorem line_anchored : SeedAnchored planeSystem (pt2 0 0, allTile) line where
  parent_occupied := by simp [System.seedState, planeSystem, seedRaw]
  parent_step := by
    have : line.head = (pt2 1 0, allTile) := by
      rw [TypedPath.head_eq_getElem, line_node (by rw [line_length]; omega)]
      norm_num
    rw [this]
    simpa using allTile_step 0 0
  inventory := by
    intro n hn
    obtain ⟨k, -, rfl⟩ := mem_line hn
    simp [planeSystem, eastRay]
  vacant := by
    intro n hn
    obtain ⟨k, -, rfl⟩ := mem_line hn
    show seedRaw (pt2 ((k : ℤ) + 1) 0) = none
    unfold seedRaw
    rw [if_neg (pt2_zero_ne k)]

theorem planeSystem_card : planeSystem.tileSet.card = 1 := by simp [planeSystem]

theorem planeSystem_ncard : planeSystem.seed.support.ncard = 1 := by
  show seedRaw.support.ncard = 1
  rw [seedRaw_support, Set.ncard_singleton]

/-- **Row 45, non-vacuity** (PLAN §5.11.7): the east line satisfies every hypothesis of
`theorem_4_6_of_shieldLemma` at `t = s = 1`, `K = 10240`. -/
theorem line_hypotheses :
    planeSystem.TemperatureOne ∧ ProduciblePath planeSystem line ∧
      (∀ z ∈ line.nodes, z ≠ line.last → z.1 0 < line.last.1 0) ∧
      (∀ q ∈ planeSystem.seed.support,
        (theorem46Bound planeSystem.tileSet.card planeSystem.seed.support.ncard : ℤ) ≤
          line.last.1 0 - q 0) := by
  refine ⟨rfl, ⟨_, line_anchored⟩, ?_, ?_⟩
  · intro z hz hne
    obtain ⟨k, hk, rfl⟩ := mem_line hz
    rw [line_last]
    have hk' : k ≠ 10240 := by
      rintro rfl
      exact hne (by rw [line_last]; simp [eastRay])
    show (k : ℤ) + 1 < 10241
    omega
  · intro q hq
    have hq' : q ∈ seedRaw.support := hq
    rw [seedRaw_support, Set.mem_singleton_iff] at hq'
    subst hq'
    rw [planeSystem_card, planeSystem_ncard, theorem46Bound_one_one, line_last]
    simp [pt2]

/-- The same path has the unique easternmost last tile of Lemmas 4.1–4.5. -/
theorem line_lastUniqueEast : LastUniqueEast planeSystem line := by
  refine ⟨fun q hq => ?_, fun a ha => ?_⟩
  · have hq' : q ∈ seedRaw.support := hq
    rw [seedRaw_support, Set.mem_singleton_iff] at hq'
    subst hq'
    rw [line_last]; simp [pt2]
  · rw [line_length] at ha
    rw [pathPos_eq_getElem line (by rw [line_length]; omega), line_node, line_last]
    simp only [pt2]
    show (a : ℤ) + 1 < 10241
    omega

/-- `theorem_4_6_of_shieldLemma` instantiated on the east line (conditional on the Lemma 3.1
interface). -/
example (shieldLemma : ShieldLemmaStatement Unit) :
    Pumpable planeSystem line ∨ FragilePath planeSystem line :=
  theorem_4_6_of_shieldLemma shieldLemma planeSystem line line_hypotheses.1 line_hypotheses.2.1
    line_hypotheses.2.2.1 line_hypotheses.2.2.2

end Sec4Examples
end MRW20
end Tile
