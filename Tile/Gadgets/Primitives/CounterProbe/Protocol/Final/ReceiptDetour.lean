/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.RailDetour
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptSelectors

/-!
# Tail-safe receipt geometry

The original receipt crossed the preceding tail at lane two.  This module
replaces only the first two eastward edges of its long transit by the bridge
`up, east, east, down`.  The bridge reaches the same phase-two cell in lane
three, so every existing receipt-turn selector keeps its coordinate and the
remaining periodic transit is unchanged.

This layer is geometric.  Four fresh bridge roles and their candidate
classifier are supplied by the final inventory rather than inferred here.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Direction program -/

/-- Four-edge bridge around the preceding tail's lane-two terminal. -/
def finalReceiptTailBridgeDirections :
    List (Tile.Geometry.Direction 3) :=
  [finalUp, finalEast, finalEast, finalDown]

/-- The bridge starts in lane one and rejoins the old phase-two transit cell
in lane three. -/
theorem finalReceiptTailBridge_end (plane : ℤ) :
    finalWalkEnd (finalPt 1 (plane - 1) 0)
        finalReceiptTailBridgeDirections =
      finalPt 3 (plane - 1) 0 := by
  norm_num [finalReceiptTailBridgeDirections, finalWalkEnd, finalPt_eq_iff]

/-- Tail-safe receipt directions.  After the unchanged western entry, the
bridge skips lane two, then the remaining `20*width` eastward edges reach the
old receipt endpoint. -/
def finalDetouredReceiptDirections (width : ℕ) :
    List (Tile.Geometry.Direction 3) :=
  ((([finalWest] ++ List.replicate 6 finalInward) ++
      finalReceiptTailBridgeDirections) ++
    List.replicate (20 * width) finalEast) ++
  ([finalDown] ++ List.replicate 2 finalOutward)

/-- Complete tail-safe receipt path. -/
def finalDetouredReceiptPath (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalEowForwardBlocker plane)
    (finalDetouredReceiptDirections width)

/-! ## 2. Boundary and size -/

/-- The repaired receipt still ends at the existing below-track rail head. -/
theorem finalDetouredReceiptDirections_endpoint (plane : ℤ) (width : ℕ) :
    finalWalkEnd (finalEowForwardBlocker plane)
        (finalDetouredReceiptDirections width) =
      finalReceiptHeadCell plane width := by
  have hprefix :
      finalWalkEnd (finalEowForwardBlocker plane)
          (([finalWest] ++ List.replicate 6 finalInward) ++
            finalReceiptTailBridgeDirections) =
        finalPt 3 (plane - 1) 0 := by
    rw [finalWalkEnd_append, finalReceiptEntry_end,
      finalReceiptTailBridge_end]
  have htransit :
      finalWalkEnd (finalEowForwardBlocker plane)
          ((([finalWest] ++ List.replicate 6 finalInward) ++
              finalReceiptTailBridgeDirections) ++
            List.replicate (20 * width) finalEast) =
        finalPt (20 * (width : ℤ) + 3) (plane - 1) 0 := by
    rw [finalWalkEnd_append, hprefix, finalWalkEnd_replicate_east]
    apply finalPt_eq_iff.mpr
    simp
    omega
  rw [finalDetouredReceiptDirections, finalWalkEnd_append, htransit]
  rw [finalWalkEnd_append]
  simp only [finalWalkEnd, final_translate_down]
  rw [finalWalkEnd_replicate_outward]
  apply finalPt_eq_iff.mpr
  simp [finalRailHeadLane]
  omega

/-- The repaired direction word has `20*width+14` unit edges. -/
theorem length_finalDetouredReceiptDirections (width : ℕ) :
    (finalDetouredReceiptDirections width).length = 20 * width + 14 := by
  simp [finalDetouredReceiptDirections, finalReceiptTailBridgeDirections]

/-- The repaired receipt therefore owns `20*width+15` cells. -/
theorem length_finalDetouredReceiptPath (plane : ℤ) (width : ℕ) :
    (finalDetouredReceiptPath plane width).length = 20 * width + 15 := by
  rw [finalDetouredReceiptPath, finalWalkCells_length,
    length_finalDetouredReceiptDirections]

/-- The repaired receipt is an explicit unit-step cubic-grid chain. -/
theorem finalDetouredReceiptPath_isChain (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent
      (finalDetouredReceiptPath plane width) :=
  finalWalkCells_isChain _ _

private theorem finalReceiptEastDownOut_nodup (x y : ℤ) (n : ℕ) :
    (finalWalkCells (finalPt x y 0)
      (List.replicate n finalEast ++
        [finalDown, finalOutward, finalOutward])).Nodup := by
  rw [finalWalkCells_append, finalWalkEnd_replicate_east]
  apply List.Nodup.append (finalEastWalk_nodup x y 0 n)
  · simp [finalWalkCells, final_translate_down, final_translate_outward,
      finalPt_eq_iff]
    omega
  · intro q hqEast hqTail
    obtain ⟨k, -, rfl⟩ := finalEastWalk_mem hqEast
    simp [finalWalkCells, final_translate_down,
      final_translate_outward, finalPt_eq_iff] at hqTail

private theorem finalReceiptEastDownOut_mem {x y : ℤ} {n : ℕ}
    {q : Tile.Geometry.Position 3}
    (h : q ∈ finalWalkCells (finalPt x y 0)
      (List.replicate n finalEast ++
        [finalDown, finalOutward, finalOutward])) :
    (∃ k : ℕ, k ≤ n ∧ q = finalPt (x + k) y 0) ∨
      q = finalPt (x + n) y (-1) ∨
      q = finalPt (x + n) (y + 1) (-1) ∨
      q = finalPt (x + n) (y + 2) (-1) := by
  rw [finalWalkCells_append, finalWalkEnd_replicate_east] at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl (finalEastWalk_mem h)
  · simp [finalWalkCells, final_translate_down, final_translate_outward] at h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (by
        simpa only [show y + 1 + 1 = y + 2 by omega] using h)))

/-- The repaired receipt visits every owned lattice cell exactly once for every
width.  This is the future-vacancy producer needed by a route certificate; a
unit-step chain alone would not exclude a later cell from an earlier prefix. -/
theorem finalDetouredReceiptPath_nodup (plane : ℤ) (width : ℕ) :
    (finalDetouredReceiptPath plane width).Nodup := by
  let prefixDirections : List (Tile.Geometry.Direction 3) :=
    ([finalWest] ++ List.replicate 6 finalInward) ++
      finalReceiptTailBridgeDirections
  let suffixDirections : List (Tile.Geometry.Direction 3) :=
    List.replicate (20 * width) finalEast ++
      [finalDown, finalOutward, finalOutward]
  have directions_eq : finalDetouredReceiptDirections width =
      prefixDirections ++ suffixDirections := by
    simp [finalDetouredReceiptDirections, prefixDirections, suffixDirections]
  rw [finalDetouredReceiptPath, directions_eq, finalWalkCells_append]
  have prefix_end :
      finalWalkEnd (finalEowForwardBlocker plane) prefixDirections =
        finalPt 3 (plane - 1) 0 := by
    simp [prefixDirections, finalReceiptTailBridgeDirections,
      finalEowForwardBlocker, finalWalkEnd, final_translate_west,
      final_translate_inward, final_translate_up, final_translate_east,
      final_translate_down, finalPt_eq_iff]
    all_goals omega
  rw [prefix_end]
  apply List.Nodup.append
  · simp [prefixDirections, finalReceiptTailBridgeDirections,
      finalEowForwardBlocker, finalWalkCells, final_translate_west,
      final_translate_inward, final_translate_up, final_translate_east,
      final_translate_down, finalPt_eq_iff]
    omega
  · exact (finalReceiptEastDownOut_nodup
      (3 : ℤ) (plane - 1) (20 * width)).tail
  · intro q hprefix hsuffix
    have hsuffixFull : q ∈ finalWalkCells (finalPt 3 (plane - 1) 0)
        suffixDirections := List.mem_of_mem_tail hsuffix
    have cases := finalReceiptEastDownOut_mem hsuffixFull
    simp [prefixDirections, finalReceiptTailBridgeDirections,
      finalEowForwardBlocker, finalWalkCells, final_translate_west,
      final_translate_inward, final_translate_up, final_translate_east,
      final_translate_down] at hprefix
    rcases hprefix with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases cases with ⟨k, hk, heq⟩ | heq | heq | heq
    all_goals (first
    | (have kpos : 0 < k := by
         by_contra notPos
         have kz : k = 0 := by omega
         subst k
         exact (finalWalkCells_start_not_mem_tail_of_nodup
           (finalPt 3 (plane - 1) 0) suffixDirections
           (finalReceiptEastDownOut_nodup
             3 (plane - 1) (20 * width))) (heq ▸ hsuffix)
       have xpos := congrArg (fun position => position 0) heq
       simp [finalPt] at xpos
       omega)
    | (have height := congrArg (fun position => position 2) heq
       simp [finalPt] at height))

/-- The repaired receipt begins at the existing EOW forward blocker. -/
theorem finalDetouredReceiptPath_head (plane : ℤ) (width : ℕ) :
    (finalDetouredReceiptPath plane width).head? =
      some (finalEowForwardBlocker plane) :=
  finalWalkCells_head _ _

/-- The repaired receipt ends at the existing below-track head. -/
theorem finalDetouredReceiptPath_last (plane : ℤ) (width : ℕ) :
    (finalDetouredReceiptPath plane width).getLast? =
      some (finalReceiptHeadCell plane width) := by
  rw [finalDetouredReceiptPath, finalWalkCells_getLast,
    finalDetouredReceiptDirections_endpoint]

/-! ## 3. Named bridge cells -/

/-- The old forward selector remains on the unchanged inward entry. -/
theorem finalRailForwardSelectorCell_mem_detouredReceipt
    (plane : ℤ) (width : ℕ) :
    finalRailForwardSelectorCell plane ∈
      finalDetouredReceiptPath plane width := by
  have hentry : finalRailForwardSelectorCell plane ∈
    finalWalkCells (finalPt 1 (plane + 5) 0)
      (List.replicate 6 finalInward) := by
    convert finalInwardWalk_cell_mem 1 (plane + 5) 0
      (n := 6) (k := 4) (by omega) using 1
    simp [finalRailForwardSelectorCell, finalPt_eq_iff]
    omega
  have hfullEntry : finalRailForwardSelectorCell plane ∈
      finalWalkCells (finalEowForwardBlocker plane)
        ([finalWest] ++ List.replicate 6 finalInward) := by
    simp only [List.singleton_append, finalEowForwardBlocker,
      finalWalkCells, final_translate_west]
    exact List.mem_cons_of_mem _ hentry
  rw [finalDetouredReceiptPath, finalDetouredReceiptDirections]
  exact finalWalkCells_mem_append_left _
    (finalWalkCells_mem_append_left _
      (finalWalkCells_mem_append_left _ hfullEntry))

/-- The bridge owns the upper lane-one cell. -/
theorem finalReceiptBridgeUpCell_mem (plane : ℤ) (width : ℕ) :
    finalPt 1 (plane - 1) 1 ∈ finalDetouredReceiptPath plane width := by
  rw [finalDetouredReceiptPath, finalDetouredReceiptDirections]
  apply finalWalkCells_mem_append_left
  apply finalWalkCells_mem_append_left
  rw [finalWalkCells_append, finalReceiptEntry_end]
  simp [finalReceiptTailBridgeDirections, finalWalkCells]

/-- The bridge owns the upper lane-two cell instead of the colliding
height-zero tail terminal. -/
theorem finalReceiptBridgeLaneTwoCell_mem (plane : ℤ) (width : ℕ) :
    finalPt 2 (plane - 1) 1 ∈ finalDetouredReceiptPath plane width := by
  rw [finalDetouredReceiptPath, finalDetouredReceiptDirections]
  apply finalWalkCells_mem_append_left
  apply finalWalkCells_mem_append_left
  rw [finalWalkCells_append, finalReceiptEntry_end]
  simp [finalReceiptTailBridgeDirections, finalWalkCells]

/-- The bridge rejoins at the same phase-two cell used by the old receipt. -/
theorem finalReceiptBridgeJoinCell_mem (plane : ℤ) (width : ℕ) :
    finalReceiptTransitCell plane 2 ∈
      finalDetouredReceiptPath plane width := by
  rw [finalDetouredReceiptPath, finalDetouredReceiptDirections]
  apply finalWalkCells_mem_append_left
  apply finalWalkCells_mem_append_left
  rw [finalWalkCells_append, finalReceiptEntry_end]
  simp [finalReceiptTailBridgeDirections, finalReceiptTransitCell,
    finalWalkCells]

/-- At width zero the bridge reaches the genuine phase-two endpoint and the
receipt then descends to the unchanged rail head. -/
theorem finalDetouredReceiptPath_zero (plane : ℤ) :
    finalDetouredReceiptPath plane 0 =
      finalWalkCells (finalEowForwardBlocker plane)
        (([finalWest] ++ List.replicate 6 finalInward) ++
          finalReceiptTailBridgeDirections ++
          ([finalDown] ++ List.replicate 2 finalOutward)) := by
  simp [finalDetouredReceiptPath, finalDetouredReceiptDirections]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
