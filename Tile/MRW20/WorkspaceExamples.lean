/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.ShieldExamples
import Tile.MRW20.JK
import Tile.MRW20.RegionD

/-!
# Non-vacuity for MRW20 group C-a, rows 18–32

Two instances on the system of `ShieldExample` (one tile type `U` with glue on every face, seed
`U@(−1,0)`, temperature one):

* `pathE = (0,0),(1,0),(2,0)` with the shield `(0,1,1)` (`j = k`, Claim 3.11);
* `pathF = (0,0),(1,0),(2,0),(3,0)` with the shield `(0,1,2)` (`j < k`, `|P| = k + 2`), whose
  dominant index is `m₀ = 2 > j` (`v = (1,0)`, both `P_1`, `P_2` on the lowest ray, `P_2`
  easternmost).

Every theorem of rows 18–32 is applied to one of them with all hypotheses discharged.
-/

namespace Tile
namespace MRW20
namespace ShieldExample

open Geometry Geometry.Planar ATAM ATAM.Paths

/-- `P = (0,0),(1,0),(2,0),(3,0)`. -/
def pathF : TypedPath 2 sysE.glue.interactionLaw where
  nodes := [(pos2 0 0, uTile), (pos2 1 0, uTile), (pos2 2 0, uTile), (pos2 3 0, uTile)]
  ne_nil := by simp
  simple := by
    refine ⟨by simp [TypedWord.positions], ?_⟩
    refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.isChain_singleton _)))
    · simpa using step_east (pos2 (-1) 0) 0 0
    · simpa using step_east (pos2 (-1) 0) 1 0
    · simpa using step_east (pos2 (-1) 0) 2 0

theorem pathF_anchored : SeedAnchored sysE (pos2 (-1) 0, uTile) pathF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show System.SingletonRoot.raw (pos2 (-1) 0) uTile (pos2 (-1) 0) = some uTile
    exact System.SingletonRoot.raw_root _ uTile
  · simpa [pathF, TypedPath.head] using step_east (pos2 (-1) 0) (-1) 0
  · intro n hn
    simp only [pathF, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact Finset.mem_singleton_self _
  · intro n hn
    simp only [pathF, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 0 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 1 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 2 0) uTile
        (pos2_ne (by decide))
    · exact System.SingletonRoot.raw_of_ne (root := pos2 (-1) 0) (p := pos2 3 0) uTile
        (pos2_ne (by decide))

theorem pathF_producible : ProduciblePath sysE pathF := ⟨_, pathF_anchored⟩

theorem obstaclesF_row0 : ∀ s ∈ obstacles sysE pathF, s.1 1 = 0 ∧ s.2 1 = 0 := by
  rintro s ((hs | ⟨hadj, h1, h2⟩) | ⟨h1, -, h2⟩)
  · change s ∈ [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 2 0), (pos2 2 0, pos2 3 0)] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [rootSystem_support, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.trans h2.symm) hadj.ne
  · rw [rootSystem_support, Set.mem_singleton_iff] at h2
    rw [h1, h2]; exact ⟨rfl, rfl⟩

theorem visF (a : ℕ) (ha : a < 3) (e : Direction 2) (he : e = north ∨ e = south) :
    GlueVisible sysE pathF a e := by
  refine ⟨by simp [pathF]; omega, fun s hs x hx => row0_not_hits (obstaclesF_row0 s hs) ?_ he hx⟩
  interval_cases a <;> rfl

theorem eastF (a : ℕ) (ha : a < 3) : GluePoints pathF a east := by
  rw [gluePoints_east_iff]
  refine ⟨by simp [pathF]; omega, ?_⟩
  interval_cases a <;> decide

/-- `(0, 1, 2)` is a shield of `pathF` (`j < k`). -/
theorem shieldF : IsShield sysE pathF 0 1 2 where
  lt_ij := by decide
  le_jk := by decide
  lt_len := by simp [pathF]
  east_i := eastF 0 (by decide)
  east_j := eastF 1 (by decide)
  same_glue := rfl
  vis_i := visF 0 (by decide) _ (Or.inr rfl)
  vis_j := visF 1 (by decide) _ (Or.inr rfl)
  vis_k := visF 2 (by decide) _ (Or.inl rfl)
  clear := by
    intro a ha hak x hx
    interval_cases a <;> exact row0_not_hits ⟨rfl, rfl⟩ (by rfl) (Or.inl rfl) hx

theorem eligibleF (a : ℕ) (ha : Eligible pathF 0 1 2 a) : a = 1 ∨ a = 2 := by
  have := ha.lo; have := ha.hi; omega

/-- The dominant index of `(pathF, (0,1,2))` is `m₀ = 2`. -/
theorem domF : IsDominant pathF 0 1 2 2 where
  eligible := ⟨by decide, le_rfl, by decide, by decide⟩
  lowest := by
    intro a ha
    rcases eligibleF a ha with rfl | rfl <;> decide
  eastmost := by
    intro a ha _
    rcases eligibleF a ha with rfl | rfl <;> decide

/-! ### Rows 18, 19, 20, 31, 31a, 32 -/

/-- Row 18 (Claim 3.2) on `pathF`. -/
example := shieldF.claim32

/-- Row 19 (Claim 3.3): the seed tile `(−1,0)` and `P_0` are strictly left of `c`. -/
example : shieldF.cut.StrictLeft (scale4Position (pos2 (-1) 0)) ∧
    shieldF.cut.StrictLeft (scale4Position (pathPos pathF 0)) :=
  ⟨(shieldF.claim33 pathF_producible).1 _ (by rw [rootSystem_support]; rfl),
    (shieldF.claim33 pathF_producible).2 0 le_rfl⟩

/-- Row 20 (Claim 3.4) on `pathF`: above its start the translated ray is strictly left. -/
example : shieldF.cut.StrictLeft (shieldRayPt pathF 0 1 2 1) :=
  (shieldF.claim34 1).2.2 le_rfl

/-- Rows 31, 31a, 32 (Definition 9, `D ⊆ C`, Claim 3.12) on `pathF`. -/
example : shieldF.regionD ⊆ shieldF.workspace ∧
    shieldF.cutD.StrictLeft (scale4Position (pathPos pathF 1)) :=
  ⟨shieldF.regionD_subset, (shieldF.claim312 pathF_producible).2 1 le_rfl⟩

/-! ### Rows 21–27 -/

/-- Row 21: existence of a dominant index (and the explicit one, `domF`). -/
example : ∃ m, IsDominant pathF 0 1 2 m := shieldF.exists_dominant

/-- Row 22 (Claim 3.5), `j < k`. -/
example : 0 + 1 < 2 := shieldF.claim35 (by decide) domF

/-- Row 23 (Claim 3.6). -/
example := shieldF.claim36 domF

/-- Row 24 (Claim 3.7). -/
example : domRay pathF 2 ⊆ shieldF.workspace := (shieldF.claim37 domF).1

/-- Row 25 (Claim 3.8), `m₀ = 2 > j = 1`, prefix normal form `|P| = k + 2`. -/
example : pathPos pathF 1 0 < pathPos pathF 2 0 :=
  (shieldF.claim38 pathF_producible rfl domF (by decide)).1

/-- Row 25, the visibility lift at `P_{m₀}` (glue `2` points east). -/
example : GlueVisible sysE pathF 2 south :=
  shieldF.dominant_lift pathF_producible rfl domF (n := 2) (by decide) (Or.inl rfl) rfl

/-- Row 26: the split of the workspace and both inclusions of the tiles. -/
example : shieldF.cMinus domF ∪ shieldF.cPlus domF = shieldF.workspace ∧
    scale4Position (pathPos pathF 1) ∈ shieldF.cMinus domF ∧
    scale4Position (pathPos pathF 2) ∈ shieldF.cPlus domF :=
  ⟨(shieldF.split domF).1,
    (shieldF.split_minus pathF_producible rfl domF 1 le_rfl (by decide)).1,
    (shieldF.split domF).2.2 2 le_rfl le_rfl⟩

/-- Row 27 (Claim 3.9). -/
example : domRayShift pathF 0 1 2 1 ⊆ shieldF.cPlus domF := shieldF.claim39 domF 1 one_pos

/-! ### Row 30 -/

/-- Row 30 (Claim 3.11) on `pathE` with the shield `(0,1,1)`: `pathE` pumps at `(0, 1)`. -/
example : ∃ hij : 0 < 1, ∃ hj : 1 < pathE.nodes.length, PumpsAt sysE pathE 0 1 hij hj := by
  obtain ⟨parent, hP⟩ := pathE_producible
  exact shieldE.claim311 rfl hP rfl

end ShieldExample
end MRW20
end Tile
