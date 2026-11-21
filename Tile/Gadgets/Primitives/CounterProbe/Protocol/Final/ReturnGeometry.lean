/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.TailPhaseSelectors

/-!
# Geometry of the final typed return

The stride-twenty writer and its end-of-word tail stop at the future forward
blocker.  This module supplies the remaining geometric route to the next pass:

1. a receipt leaves the forward blocker, occupies the future rail-forward
   selector, and reaches a cell immediately below the rail head;
2. a fresh westward rail has period twenty, with its only stop interface in
   phase one and its endpoint in lane two;
3. the endpoint terminus moves west to a private lane, climbs to the next pass,
   lands, and hands off to the next hub.

The receipt and rail are deliberately disjoint.  They have exactly two
adjacencies: the receipt head below rail index zero is the intended positive
launch interface, while the receipt's occupied lane-one cell is the geometric
forward selector beside the rail endpoint.  The latter face must be blank in
the future tile inventory; this file states geometry, not a bond table or an
attachment classifier.

The old `Protocol.Return` and `Final.ReturnClimb` coordinates are not reused.
They belong to the superseded stride-two rail.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Receipt from the tail to a distinct rail head -/

/-- Directions from the tail's forward blocker to the distinct receipt head.
The route first moves to lane one, descends inward past the active pass, crosses
east, drops one micro-level, and returns outward below rail index zero. -/
def finalReceiptDirections (width : ℕ) :
    List (Tile.Geometry.Direction 3) :=
  ([finalWest] ++ List.replicate 6 finalInward) ++
    (List.replicate (20 * width + 2) finalEast ++
      ([finalDown] ++ List.replicate 2 finalOutward))

/-- The fixed entry segment reaches lane one in the deep crossing plane. -/
theorem finalReceiptEntry_end (plane : ℤ) :
    finalWalkEnd (finalEowForwardBlocker plane)
      ([finalWest] ++ List.replicate 6 finalInward) =
        finalPt 1 (plane - 1) 0 := by
  norm_num [finalEowForwardBlocker, finalWalkEnd,
    finalWalkEnd_replicate_inward, finalPt_eq_iff]
  omega

/-- After the downward exit step, dropping the old start cell leaves precisely
the two-step outward segment. -/
private theorem finalReceiptExit_tail_eq (x y : ℤ) :
    (finalWalkCells (finalPt x y 0)
      ([finalDown] ++ List.replicate 2 finalOutward)).tail =
      finalWalkCells (finalPt x y (-1))
        (List.replicate 2 finalOutward) := by
  simp [finalWalkCells, final_translate_down]

/-- Complete receipt path, including the tail's forward blocker and the
distinct receipt head. -/
def finalReceiptPath (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalEowForwardBlocker plane) (finalReceiptDirections width)

/-- The receipt is an explicit unit-step route. -/
theorem finalReceiptPath_isChain (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (finalReceiptPath plane width) :=
  finalWalkCells_isChain _ _

/-- The receipt begins at the terminal forward blocker of the EOW tail. -/
theorem finalReceiptPath_head (plane : ℤ) (width : ℕ) :
    (finalReceiptPath plane width).head? = some (finalEowForwardBlocker plane) :=
  finalWalkCells_head _ _

/-- The receipt ends at its own below-track head. -/
theorem finalReceiptPath_last (plane : ℤ) (width : ℕ) :
    (finalReceiptPath plane width).getLast? =
      some (finalReceiptHeadCell plane width) := by
  rw [finalReceiptPath, finalWalkCells_getLast]
  congr 1
  rw [finalReceiptDirections, finalWalkEnd_append,
    finalReceiptEntry_end, finalWalkEnd_append,
    finalWalkEnd_replicate_east]
  simp [finalWalkEnd, final_translate_down]
  apply finalPt_eq_iff.mpr
  simp [finalRailHeadLane]
  omega

/-- The rail-forward selector occurs on the receipt before its eastward
traverse, so it is occupied before the rail can reach the endpoint. -/
theorem finalRailForwardSelectorCell_mem_receipt (plane : ℤ) (width : ℕ) :
    finalRailForwardSelectorCell plane ∈ finalReceiptPath plane width := by
  rw [finalReceiptPath, finalReceiptDirections, finalWalkCells_append]
  simp only [List.mem_append]
  left
  simp only [List.singleton_append]
  rw [finalEowForwardBlocker, finalWalkCells, final_translate_west]
  simp only [List.mem_cons]
  right
  change finalRailForwardSelectorCell plane ∈
    finalWalkCells (finalPt 1 (plane + 5) 0)
      (List.replicate 6 finalInward)
  convert finalInwardWalk_cell_mem 1 (plane + 5) 0
    (n := 6) (k := 4) (by omega) using 1
  simp [finalRailForwardSelectorCell, finalPt_eq_iff]
  omega

/-- A receipt cell belongs to one of its three coordinate pieces: the western
inward entry, the deep eastward traverse, or the three-cell below-head exit. -/
theorem finalReceiptPath_mem_cases (plane : ℤ) (width : ℕ)
    {q : Tile.Geometry.Position 3} (hq : q ∈ finalReceiptPath plane width) :
    (q = finalEowForwardBlocker plane ∨
      (q 0 = 1 ∧ q 2 = 0 ∧ plane - 1 ≤ q 1 ∧ q 1 ≤ plane + 5)) ∨
    (q 1 = plane - 1 ∧ q 2 = 0 ∧
      2 ≤ q 0 ∧ q 0 ≤ 20 * (width : ℤ) + 3) ∨
    q = finalPt (20 * (width : ℤ) + 3) (plane - 1) (-1) ∨
    q = finalPt (20 * (width : ℤ) + 3) plane (-1) ∨
    q = finalReceiptHeadCell plane width := by
  rw [finalReceiptPath, finalReceiptDirections, finalWalkCells_append] at hq
  simp only [List.mem_append] at hq
  rcases hq with hentry | hrest
  · simp only [List.singleton_append] at hentry
    rw [finalEowForwardBlocker, finalWalkCells, final_translate_west] at hentry
    simp only [List.mem_cons] at hentry
    rcases hentry with hentry | hentry
    · left; left
      simpa [finalEowForwardBlocker] using hentry
    · obtain ⟨k, hk, rfl⟩ := finalInwardWalk_mem hentry
      left; right
      simp [finalPt]
      omega
  · rw [finalReceiptEntry_end, finalWalkCells_append,
      finalWalkCells_append_tail] at hrest
    simp only [List.mem_append] at hrest
    rcases hrest with hhorizontal | hexit
    · have hfull := List.mem_of_mem_tail hhorizontal
      obtain ⟨k, hk, heq⟩ := finalEastWalk_mem hfull
      have hk0 : k ≠ 0 := by
        intro hk0
        subst k
        exact finalWalkCells_start_not_mem_tail_of_nodup
          (finalPt 1 (plane - 1) 0)
          (List.replicate (20 * width + 2) finalEast)
          (finalEastWalk_nodup 1 (plane - 1) 0 (20 * width + 2))
          (by simpa [heq] using hhorizontal)
      right; left
      rw [heq]
      simp [finalPt]
      omega
    · rw [finalWalkEnd_replicate_east] at hexit
      rw [finalReceiptExit_tail_eq] at hexit
      obtain ⟨k, hk, heq⟩ := finalOutwardWalk_mem hexit
      interval_cases k
      ·
        right; right; left
        rw [heq]
        apply finalPt_eq_iff.mpr
        omega
      · right; right; right; left
        rw [heq]
        apply finalPt_eq_iff.mpr
        omega
      · right; right; right; right
        rw [heq]
        simp [finalReceiptHeadCell, finalRailHeadLane, finalPt_eq_iff]
        omega

/-- The receipt route has no repeated cell. -/
theorem finalReceiptPath_nodup (plane : ℤ) (width : ℕ) :
    (finalReceiptPath plane width).Nodup := by
  rw [finalReceiptPath, finalReceiptDirections, finalWalkCells_append]
  rw [finalReceiptEntry_end]
  have hrest :
      (finalWalkCells (finalPt 1 (plane - 1) 0)
        (List.replicate (20 * width + 2) finalEast ++
          ([finalDown] ++ List.replicate 2 finalOutward))).tail =
        (finalWalkCells (finalPt 1 (plane - 1) 0)
          (List.replicate (20 * width + 2) finalEast)).tail ++
        (finalWalkCells (finalPt (20 * (width : ℤ) + 3) (plane - 1) 0)
          ([finalDown] ++ List.replicate 2 finalOutward)).tail := by
    rw [finalWalkCells_append, finalWalkCells_append_tail,
      finalWalkEnd_replicate_east]
    congr 2
    congr 2
    omega
  rw [hrest]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.singleton_append, finalWalkCells]
    simp only [finalEowForwardBlocker, final_translate_west]
    apply List.nodup_cons.mpr
    refine ⟨?_, finalInwardWalk_nodup 1 (plane + 5) 0 6⟩
    intro hm
    obtain ⟨k, -, heq⟩ := finalInwardWalk_mem hm
    have hx := congrFun heq 0
    simp [finalPt] at hx
  · rw [List.nodup_append]
    refine ⟨(finalEastWalk_nodup _ _ _ _).tail, ?_, ?_⟩
    · rw [List.singleton_append, finalWalkCells]
      simp only [final_translate_down]
      apply List.nodup_cons.mpr
      simp only [final_translate_outward]
      refine ⟨?_, ?_⟩
      · intro hm
        have hm' : finalPt (20 * (width : ℤ) + 3) (plane - 1) (-1) ∈
            finalWalkCells (finalPt (20 * (width : ℤ) + 3) plane (-1))
              (List.replicate 1 finalOutward) := by
          convert hm using 1 <;> simp
        obtain ⟨k, -, heq⟩ := finalOutwardWalk_mem hm'
        have hy := congrFun heq 1
        simp [finalPt] at hy
        omega
      · convert finalOutwardWalk_nodup
          (20 * (width : ℤ) + 3) plane (-1) 1 using 1
        all_goals simp
    · intro p hp q hq
      have hp' := finalEastWalk_mem (List.mem_of_mem_tail hp)
      obtain ⟨k, -, heq⟩ := hp'
      rw [finalReceiptExit_tail_eq] at hq
      obtain ⟨m, -, hqm⟩ := finalOutwardWalk_mem hq
      intro h
      rw [heq, hqm] at h
      have hz := congrFun h 2
      simp [finalPt] at hz
  · intro p hp q hq
    rw [List.singleton_append, finalWalkCells] at hp
    simp only [finalEowForwardBlocker, final_translate_west, List.mem_cons] at hp
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨k, -, heq⟩ := finalEastWalk_mem (List.mem_of_mem_tail hq)
      have hk0 : k ≠ 0 := by
        intro hk0
        subst k
        exact finalWalkCells_start_not_mem_tail_of_nodup
          (finalPt 1 (plane - 1) 0)
          (List.replicate (20 * width + 2) finalEast)
          (finalEastWalk_nodup 1 (plane - 1) 0 (20 * width + 2))
          (by simpa [heq] using hq)
      rcases hp with hp | hp
      ·
        intro h
        rw [hp, heq] at h
        have hy := congrFun h 1
        simp [finalPt] at hy
        omega
      · obtain ⟨m, -, hpm⟩ := finalInwardWalk_mem hp
        intro h
        rw [hpm, heq] at h
        have hx := congrFun h 0
        simp [finalPt] at hx
        exact hk0 hx
    · rw [finalReceiptExit_tail_eq] at hq
      obtain ⟨k, -, hq'⟩ := finalOutwardWalk_mem hq
      have hwidth : (0 : ℤ) ≤ width := by positivity
      rcases hp with hp | hp
      · intro h
        rw [hp, hq'] at h
        have hx := congrFun h 0
        simp [finalPt] at hx
        omega
      · obtain ⟨m, -, hpm⟩ := finalInwardWalk_mem hp
        intro h
        rw [hpm, hq'] at h
        have hx := congrFun h 0
        simp [finalPt] at hx
        omega

/-! ## 2. Width-dependent selectors for the EOW tail -/

/-- A premature turn selector is one upward step from its transit cell. -/
theorem finalTailTurnSelector_adjacent (mode : FinalTailMode) (plane : ℤ)
    (width j : ℕ) :
    Tile.Geometry.Adjacent (finalTailTransitCell mode plane width j)
      (finalTailTurnSelectorCell mode plane width j) := by
  refine ⟨finalUp, ?_⟩
  simp [finalTailTransitCell, finalTailTurnSelectorCell]

/-- The forward selector is one westward step beyond the tail endpoint. -/
theorem finalTailForwardSelector_adjacent_endpoint (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Adjacent
      (finalTailTransitCell mode plane width (finalTailTransitLength mode width))
      (finalTailForwardSelectorCell mode plane) := by
  have hend :
      finalTailTransitCell mode plane width (finalTailTransitLength mode width) =
        finalPt 2 (plane + 6) (finalTailLowerHeight mode) := by
    cases mode <;> apply finalPt_eq_iff.mpr <;>
      simp [finalTailTransitLength,
        finalTailTransitLane, finalEowLane, FinalTailMode.index] <;> omega
  rw [hend, finalTailForwardSelectorCell]
  exact ⟨finalWest, by simp⟩

/-- Premature tail selectors are injectively indexed. -/
theorem finalTailTurnSelectorCell_injective (mode : FinalTailMode) (plane : ℤ)
    (width : ℕ) :
    Function.Injective (finalTailTurnSelectorCell mode plane width) := by
  intro j k h
  have hx := congrFun h 0
  simp [finalTailTurnSelectorCell, finalPt] at hx
  exact_mod_cast (show (j : ℤ) = (k : ℤ) by omega)

/-- The superseded dense tail-selector reference has no repeated cell. -/
theorem finalDenseTailSelectorFootprint_nodup (mode : FinalTailMode) (plane : ℤ)
    (width : ℕ) : (finalDenseTailSelectorFootprint mode plane width).Nodup := by
  rw [finalDenseTailSelectorFootprint, List.nodup_append]
  refine ⟨List.nodup_range.map
    (finalTailTurnSelectorCell_injective mode plane width), by simp, ?_⟩
  intro p hp q hq
  simp only [List.mem_singleton] at hq
  subst q
  rw [List.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  intro h
  have hz := congrFun h 2
  simp [finalTailTurnSelectorCell, finalTailForwardSelectorCell, finalPt] at hz

/-- Every cell in the superseded dense reference lies at micro-height at most
`-5`, well below the receipt, rail, and endpoint return. -/
theorem finalDenseTailSelectorFootprint_height_le_neg_five (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) {p : Tile.Geometry.Position 3}
    (hp : p ∈ finalDenseTailSelectorFootprint mode plane width) : p 2 ≤ -5 := by
  rw [finalDenseTailSelectorFootprint, List.mem_append] at hp
  rcases hp with hp | hp
  · rw [List.mem_map] at hp
    obtain ⟨j, -, rfl⟩ := hp
    cases mode <;>
      simp [finalTailTurnSelectorCell, finalTailLowerHeight,
        FinalTailMode.index, finalPt]
  · simp only [List.mem_singleton] at hp
    subst p
    cases mode <;>
      simp [finalTailForwardSelectorCell, finalTailLowerHeight,
        FinalTailMode.index, finalPt]

/-! ## 3. A fresh phase-one rail -/
/-- Ordinary phases have no stop site; phase one exposes the cell above the
track for occupancy selection. -/
def finalTypedRailStopSite (plane : ℤ) (width j : ℕ) :
    Option (Tile.Geometry.Position 3) :=
  if finalTypedRailPhase j = finalTypedRailStopPhase then
    some (finalTypedRailStopCell plane width j)
  else none

/-- An ordinary rail phase has no stop-selector interface. -/
theorem finalTypedRailStopSite_eq_none (plane : ℤ) (width j : ℕ)
    (h : finalTypedRailPhase j ≠ finalTypedRailStopPhase) :
    finalTypedRailStopSite plane width j = none := by
  simp [finalTypedRailStopSite, h]

/-- Every `20*k+1` occurrence is a stop phase. -/
theorem finalTypedRailPhase_twenty_mul_add_one (k : ℕ) :
    finalTypedRailPhase (20 * k + 1) = finalTypedRailStopPhase := by
  apply Fin.ext
  simp [finalTypedRailPhase, finalTypedRailStopPhase]

/-- The rail endpoint itself is in the sole stop phase. -/
theorem finalTypedRailPhase_endpoint (width : ℕ) :
    finalTypedRailPhase (finalTypedRailEndpoint width) =
      finalTypedRailStopPhase := by
  exact finalTypedRailPhase_twenty_mul_add_one width

/-- The rail endpoint is lane two. -/
theorem finalTypedRailCell_endpoint (plane : ℤ) (width : ℕ) :
    finalTypedRailCell plane width (finalTypedRailEndpoint width) =
      finalPt 2 (plane + 1) 0 := by
  apply finalPt_eq_iff.mpr
  simp [finalTypedRailEndpoint, finalRailHeadLane]

/-- The endpoint stop cell is the terminus in lane two. -/
theorem finalTypedRailStopCell_endpoint (plane : ℤ) (width : ℕ) :
    finalTypedRailStopCell plane width (finalTypedRailEndpoint width) =
      finalPt 2 (plane + 1) 1 := by
  apply finalPt_eq_iff.mpr
  simp [finalTypedRailEndpoint, finalRailHeadLane]

/-- The fresh rail is the explicit westward walk through its endpoint. -/
def finalTypedRailPath (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalTypedRailCell plane width 0)
    (List.replicate (finalTypedRailEndpoint width) finalWest)

/-- The fresh rail is a unit-step path. -/
theorem finalTypedRailPath_isChain (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (finalTypedRailPath plane width) :=
  finalWalkCells_isChain _ _

/-- The fresh rail never revisits a track cell. -/
theorem finalTypedRailPath_nodup (plane : ℤ) (width : ℕ) :
    (finalTypedRailPath plane width).Nodup := by
  rw [finalTypedRailPath, finalTypedRailCell]
  exact finalWestWalk_nodup _ _ _ _

/-- Every fresh-rail cell has a bounded occurrence index. -/
theorem mem_finalTypedRailPath (plane : ℤ) (width : ℕ)
    {q : Tile.Geometry.Position 3} (hq : q ∈ finalTypedRailPath plane width) :
    ∃ j : ℕ, j ≤ finalTypedRailEndpoint width ∧
      q = finalTypedRailCell plane width j := by
  rw [finalTypedRailPath, finalTypedRailCell] at hq
  obtain ⟨j, hj, heq⟩ := finalWestWalk_mem hq
  exact ⟨j, hj, by simpa [finalTypedRailCell] using heq⟩

/-- Index zero is the finalEast head of the fresh rail. -/
theorem finalTypedRailPath_head (plane : ℤ) (width : ℕ) :
    (finalTypedRailPath plane width).head? =
      some (finalTypedRailCell plane width 0) :=
  finalWalkCells_head _ _

/-- The last rail cell is the lane-two endpoint. -/
theorem finalTypedRailPath_last (plane : ℤ) (width : ℕ) :
    (finalTypedRailPath plane width).getLast? =
      some (finalTypedRailCell plane width (finalTypedRailEndpoint width)) := by
  rw [finalTypedRailPath, finalTypedRailCell, finalWalkCells_getLast,
    finalWalkEnd_replicate_west]
  apply congrArg some
  apply finalPt_eq_iff.mpr
  simp [finalTypedRailEndpoint]

/-- The receipt head is immediately below rail index zero. -/
theorem finalReceiptHead_adjacent_rail_zero (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Adjacent (finalReceiptHeadCell plane width)
      (finalTypedRailCell plane width 0) := by
  refine ⟨finalUp, ?_⟩
  simp [finalReceiptHeadCell, finalTypedRailCell, finalRailHeadLane]

/-- The receipt-owned forward selector is immediately west of the rail endpoint. -/
theorem finalRailForwardSelector_adjacent_endpoint (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Adjacent (finalRailForwardSelectorCell plane)
      (finalTypedRailCell plane width (finalTypedRailEndpoint width)) := by
  refine ⟨finalEast, ?_⟩
  simp [finalRailForwardSelectorCell, finalTypedRailCell,
    finalTypedRailEndpoint, finalRailHeadLane]

/-- Receipt and rail own disjoint cells. -/
theorem finalReceiptPath_ne_finalTypedRailPath (plane : ℤ) (width : ℕ)
    {p q : Tile.Geometry.Position 3} (hp : p ∈ finalReceiptPath plane width)
    (hq : q ∈ finalTypedRailPath plane width) : p ≠ q := by
  obtain ⟨j, hj, rfl⟩ := mem_finalTypedRailPath plane width hq
  have hp' := finalReceiptPath_mem_cases plane width hp
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have hj' : (j : ℤ) ≤ 20 * (width : ℤ) + 1 := by
    exact_mod_cast (show j ≤ 20 * width + 1 by
      simpa [finalTypedRailEndpoint] using hj)
  rcases hp' with (hp' | hp') | hp' | hp' | hp' | hp' <;>
    simp_all [finalTypedRailCell, finalReceiptHeadCell,
      finalEowForwardBlocker, finalRailHeadLane, finalPt] <;> omega

/-- An entry-column receipt cell can touch the rail only at the occupied
forward-selector interface beside the endpoint. -/
private theorem finalReceiptEntry_adjacent_rail_values (plane : ℤ) (width j : ℕ)
    {p : Tile.Geometry.Position 3}
    (hj : (j : ℤ) ≤ 20 * (width : ℤ) + 1)
    (hp : p 0 = 1 ∧ p 2 = 0 ∧ plane - 1 ≤ p 1 ∧ p 1 ≤ plane + 5)
    (hadj : Tile.Geometry.Adjacent p (finalTypedRailCell plane width j)) :
    p 1 = plane + 1 ∧ j = finalTypedRailEndpoint width := by
  have hwidth : (0 : ℤ) ≤ width := by positivity
  rcases hp with ⟨hp0, hp2, hpLower, hpUpper⟩
  rcases finalAdjacent_coordinate_cases hadj with h | h | h | h | h | h
  all_goals
    rcases h with ⟨h0, h1, h2⟩
    simp [finalTypedRailCell, finalRailHeadLane, finalPt] at h0 h1 h2
    constructor
    · omega
    · simp only [finalTypedRailEndpoint]
      exact_mod_cast (show (j : ℤ) = 20 * (width : ℤ) + 1 by omega)

/-- The high blocker at the start of the receipt is too far from the fresh
rail to create an unintended face adjacency. -/
private theorem finalEowForwardBlocker_not_adjacent_rail (plane : ℤ)
    (width j : ℕ) :
    ¬ Tile.Geometry.Adjacent (finalEowForwardBlocker plane)
      (finalTypedRailCell plane width j) := by
  intro hadj
  rcases finalAdjacent_coordinate_cases hadj with h | h | h | h | h | h
  all_goals
    rcases h with ⟨h0, h1, h2⟩
    simp [finalEowForwardBlocker, finalTypedRailCell,
      finalRailHeadLane, finalPt] at h0 h1 h2 <;> omega

/-- The deep horizontal receipt traverse is separated from the rail by two
pass-plane units. -/
private theorem finalReceiptHorizontal_not_adjacent_rail (plane : ℤ)
    (width j : ℕ) {p : Tile.Geometry.Position 3}
    (hp : p 1 = plane - 1 ∧ p 2 = 0) :
    ¬ Tile.Geometry.Adjacent p (finalTypedRailCell plane width j) := by
  intro hadj
  rcases hp with ⟨hp1, hp2⟩
  rcases finalAdjacent_coordinate_cases hadj with h | h | h | h | h | h
  all_goals
    rcases h with ⟨h0, h1, h2⟩
    simp [finalTypedRailCell, finalRailHeadLane, finalPt] at h0 h1 h2
    omega

/-- The first below-head exit cell is separated from the rail in both plane
and height. -/
private theorem finalReceiptExitOne_not_adjacent_rail (plane : ℤ)
    (width j : ℕ) :
    ¬ Tile.Geometry.Adjacent
      (finalPt (20 * (width : ℤ) + 3) (plane - 1) (-1))
      (finalTypedRailCell plane width j) := by
  intro hadj
  rcases finalAdjacent_coordinate_cases hadj with h | h | h | h | h | h
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, h1, -⟩
    simp [finalTypedRailCell, finalPt] at h1
    omega
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2

/-- The second below-head exit cell is diagonal, rather than face-adjacent,
to the rail head. -/
private theorem finalReceiptExitTwo_not_adjacent_rail (plane : ℤ)
    (width j : ℕ) :
    ¬ Tile.Geometry.Adjacent
      (finalPt (20 * (width : ℤ) + 3) plane (-1))
      (finalTypedRailCell plane width j) := by
  intro hadj
  rcases finalAdjacent_coordinate_cases hadj with h | h | h | h | h | h
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2
  · rcases h with ⟨-, h1, -⟩
    simp [finalTypedRailCell, finalPt] at h1
  · rcases h with ⟨-, -, h2⟩
    simp [finalTypedRailCell, finalPt] at h2

/-- A rail cell adjacent to the below-track receipt head has index zero. -/
private theorem finalReceiptHead_adjacent_rail_index_zero (plane : ℤ)
    (width j : ℕ)
    (hadj : Tile.Geometry.Adjacent (finalReceiptHeadCell plane width)
      (finalTypedRailCell plane width j)) : j = 0 := by
  rcases finalAdjacent_coordinate_cases hadj with h | h | h | h | h | h
  all_goals
    rcases h with ⟨h0, h1, h2⟩
    simp [finalReceiptHeadCell, finalTypedRailCell,
      finalRailHeadLane, finalPt] at h0 h1 h2 <;> omega

/-- The two intended interfaces are the only receipt--rail adjacencies. -/
theorem finalReceipt_rail_adjacent_iff (plane : ℤ) (width : ℕ)
    {p q : Tile.Geometry.Position 3} (hp : p ∈ finalReceiptPath plane width)
    (hq : q ∈ finalTypedRailPath plane width) :
    Tile.Geometry.Adjacent p q ↔
      (p = finalReceiptHeadCell plane width ∧
        q = finalTypedRailCell plane width 0) ∨
      (p = finalRailForwardSelectorCell plane ∧
        q = finalTypedRailCell plane width (finalTypedRailEndpoint width)) := by
  obtain ⟨j, hj, rfl⟩ := mem_finalTypedRailPath plane width hq
  have hp' := finalReceiptPath_mem_cases plane width hp
  have hjz : (j : ℤ) ≤ 20 * (width : ℤ) + 1 := by
    exact_mod_cast (show j ≤ 20 * width + 1 by
      simpa [finalTypedRailEndpoint] using hj)
  constructor
  · intro hadj
    rcases hp' with (hp' | hp') | hp' | hp' | hp' | hp'
    · subst p
      exact (finalEowForwardBlocker_not_adjacent_rail plane width j hadj).elim
    · obtain ⟨hy, hj'⟩ :=
        finalReceiptEntry_adjacent_rail_values plane width j hjz hp' hadj
      right
      constructor
      · rw [finalRailForwardSelectorCell]
        ext i
        fin_cases i <;> simp [finalPt] <;> omega
      · subst j
        rfl
    · exact (finalReceiptHorizontal_not_adjacent_rail plane width j
        ⟨hp'.1, hp'.2.1⟩ hadj).elim
    · subst p
      exact (finalReceiptExitOne_not_adjacent_rail plane width j hadj).elim
    · subst p
      exact (finalReceiptExitTwo_not_adjacent_rail plane width j hadj).elim
    · subst p
      have hj0 := finalReceiptHead_adjacent_rail_index_zero plane width j hadj
      subst j
      left
      exact ⟨rfl, rfl⟩
  · rintro (⟨rfl, hzero⟩ | ⟨rfl, hend⟩)
    · have hj0 : j = 0 := by
        have hx := congrFun hzero 0
        simp [finalTypedRailCell, finalRailHeadLane, finalPt] at hx
        omega
      subst j
      exact finalReceiptHead_adjacent_rail_zero plane width
    · have hje : j = finalTypedRailEndpoint width := by
        have hx := congrFun hend 0
        simp [finalTypedRailCell, finalRailHeadLane, finalPt] at hx
        omega
      subst j
      exact finalRailForwardSelector_adjacent_endpoint plane width

/-! ## 4. Ordinary phase-one stop selectors -/
/-- Every ordinary selector index has phase one. -/
theorem finalTypedRailSelectorIndex_phase (width i : ℕ) :
    finalTypedRailPhase (finalTypedRailSelectorIndex width i) =
      finalTypedRailStopPhase := by
  exact finalTypedRailPhase_twenty_mul_add_one (width - i - 1)

/-- An ordinary selector lies strictly before the genuine endpoint. -/
theorem finalTypedRailSelectorIndex_lt_endpoint {width i : ℕ} (hi : i < width) :
    finalTypedRailSelectorIndex width i < finalTypedRailEndpoint width := by
  simp [finalTypedRailSelectorIndex, finalTypedRailEndpoint]
  omega

/-- The ordinary selector of column `i` sits in its global local-lane-22 cell. -/
theorem finalTypedRailStopCell_selectorIndex (plane : ℤ) {width i : ℕ}
    (hi : i < width) :
    finalTypedRailStopCell plane width (finalTypedRailSelectorIndex width i) =
      finalPt (20 * (i : ℤ) + 22) (plane + 1) 1 := by
  apply finalPt_eq_iff.mpr
  simp [finalTypedRailSelectorIndex, finalRailHeadLane]
  omega

/-- All ordinary phase-one stop cells, written directly in their local-lane-22
coordinates and therefore excluding the genuine endpoint stop. -/
def finalTypedRailSelectorFootprint (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  (List.range width).map fun (i : ℕ) =>
    finalPt (20 * (i : ℤ) + 22) (plane + 1) 1

/-- Ordinary rail selectors are injectively indexed. -/
theorem finalTypedRailSelectorCell_injective (plane : ℤ) (_width : ℕ) :
    Function.Injective (fun i : ℕ =>
      finalPt (20 * (i : ℤ) + 22) (plane + 1) 1) := by
  intro i j h
  have hx := congrFun h 0
  simp [finalPt] at hx
  omega

/-- The ordinary rail-selector footprint has no repeated cell. -/
theorem finalTypedRailSelectorFootprint_nodup (plane : ℤ) (width : ℕ) :
    (finalTypedRailSelectorFootprint plane width).Nodup := by
  exact List.nodup_range.map
    (finalTypedRailSelectorCell_injective plane width)

/-- No ordinary selector occupies the genuine endpoint's stop cell. -/
theorem finalTypedRailSelectorFootprint_ne_endpoint (plane : ℤ) (width : ℕ)
    {p : Tile.Geometry.Position 3}
    (hp : p ∈ finalTypedRailSelectorFootprint plane width) :
    p ≠ finalTypedRailStopCell plane width (finalTypedRailEndpoint width) := by
  rw [finalTypedRailSelectorFootprint, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  intro h
  have hx := congrFun h 0
  have hi' := List.mem_range.mp hi
  simp [finalTypedRailStopCell, finalTypedRailEndpoint, finalPt] at hx
  omega

/-! ## 5. Endpoint terminus, climb, landing, and next hub -/

/-- Two west steps carry the lane-two terminus to the climb entry. -/
theorem finalTypedTerminus_west_two_eq_climbEntry (plane : ℤ) (width : ℕ) :
    finalWalkEnd (finalTypedRailTerminus plane width) (List.replicate 2 finalWest) =
      finalTypedClimbEntryCell plane := by
  rw [finalTypedRailTerminus, finalTypedRailStopCell_endpoint,
    finalWalkEnd_replicate_west]
  apply finalPt_eq_iff.mpr
  simp

/-- Consecutive climb cells are one outward unit step apart. -/
theorem finalTypedClimbCell_step (plane : ℤ) (k : ℕ) :
    finalTypedClimbCell plane (k + 1) =
      Tile.Geometry.Position.translate finalOutward.step (finalTypedClimbCell plane k) := by
  rw [finalTypedClimbCell, finalTypedClimbCell, final_translate_outward]
  apply finalPt_eq_iff.mpr
  simp
  omega

/-- The final climb cell is exactly the arrival. -/
theorem finalTypedClimbCell_last (plane : ℤ) :
    finalTypedClimbCell plane finalTypedClimbLength =
      finalTypedArrivalCell plane := by
  rw [finalTypedClimbCell, finalTypedArrivalCell,
    finalTypedClimbLength_eq_six]
  apply finalPt_eq_iff.mpr
  simp [finalNextPlane, finalRowPitch]
  omega

/-- The upper landing is three eastward steps from the climb top. -/
theorem finalTypedArrival_east_three_eq_landingUpper (plane : ℤ) :
    finalWalkEnd (finalTypedArrivalCell plane) (List.replicate 3 finalEast) =
      finalTypedLandingUpperCell plane := by
  rw [finalTypedArrivalCell, finalWalkEnd_replicate_east]
  apply finalPt_eq_iff.mpr
  simp

/-- The upper landing is one downward step from the height-zero landing. -/
theorem finalTypedLandingUpper_adjacent_landing (plane : ℤ) :
    Tile.Geometry.Adjacent (finalTypedLandingUpperCell plane)
      (finalTypedLandingCell plane) := by
  refine ⟨finalDown, ?_⟩
  simp [finalTypedLandingUpperCell, finalTypedLandingCell]

/-- The landing is one eastward step from the next pass's first hub. -/
theorem finalTypedLanding_adjacent_nextHub (plane : ℤ) :
    Tile.Geometry.Adjacent (finalTypedLandingCell plane)
      (finalHubCell (finalNextPlane plane) 0) := by
  refine ⟨finalEast, ?_⟩
  simp [finalTypedLandingCell, finalHubCell, finalWriterStride, finalHubOffset]

/-- Complete direction program from the endpoint terminus to the next hub. -/
def finalTypedReturnDirections : List (Tile.Geometry.Direction 3) :=
  List.replicate 2 finalWest ++ List.replicate finalTypedClimbLength finalOutward ++
    List.replicate 3 finalEast ++ [finalDown, finalEast]

/-- Complete endpoint-to-hub return path. -/
def finalTypedReturnPath (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalWalkCells (finalTypedRailTerminus plane width) finalTypedReturnDirections

/-- The endpoint-to-hub return is a unit-step path. -/
theorem finalTypedReturnPath_isChain (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (finalTypedReturnPath plane width) :=
  finalWalkCells_isChain _ _

/-- The return starts at the endpoint stop cell. -/
theorem finalTypedReturnPath_head (plane : ℤ) (width : ℕ) :
    (finalTypedReturnPath plane width).head? =
      some (finalTypedRailTerminus plane width) :=
  finalWalkCells_head _ _

/-- The first return cell is the lane-one west neighbour of the terminus. -/
theorem finalTypedReturnFirstWestCell_mem (plane : ℤ) (width : ℕ) :
    finalTypedReturnFirstWestCell plane ∈ finalTypedReturnPath plane width := by
  rw [finalTypedReturnPath, finalTypedReturnDirections,
    finalTypedRailTerminus, finalTypedRailStopCell_endpoint]
  convert finalWalkCells_first_step_mem (finalPt 2 (plane + 1) 1)
      finalWest
      (finalWest :: List.replicate finalTypedClimbLength finalOutward ++
        List.replicate 3 finalEast ++ [finalDown, finalEast]) using 1 <;>
    simp [finalTypedReturnFirstWestCell]

/-- The rail endpoint and first westward return cell form the explicit
endpoint-to-climb handoff edge. -/
theorem finalTypedRailTerminus_adjacent_returnFirstWest (plane : ℤ)
    (width : ℕ) :
    Tile.Geometry.Adjacent (finalTypedRailTerminus plane width)
      (finalTypedReturnFirstWestCell plane) := by
  rw [finalTypedRailTerminus, finalTypedRailStopCell_endpoint]
  refine ⟨finalWest, ?_⟩
  simp [finalTypedReturnFirstWestCell]

/-- The return ends at the next pass's first hub. -/
theorem finalTypedReturnPath_last (plane : ℤ) (width : ℕ) :
    (finalTypedReturnPath plane width).getLast? =
      some (finalHubCell (finalNextPlane plane) 0) := by
  rw [finalTypedReturnPath, finalTypedRailTerminus,
    finalTypedRailStopCell_endpoint, finalWalkCells_getLast]
  congr 1
  norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six,
    List.replicate, finalWalkEnd, final_translate_west,
    final_translate_outward, final_translate_east, final_translate_down,
    finalHubCell, finalNextPlane, finalRowPitch, finalWriterStride,
    finalHubOffset, finalPt_eq_iff]
  omega

/-- The endpoint-to-hub return has no repeated cell. -/
theorem finalTypedReturnPath_nodup (plane : ℤ) (width : ℕ) :
    (finalTypedReturnPath plane width).Nodup := by
  rw [finalTypedReturnPath, finalTypedRailTerminus,
    finalTypedRailStopCell_endpoint]
  norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six,
    List.replicate, finalWalkCells, final_translate_west,
    final_translate_outward, final_translate_east, final_translate_down,
    finalPt_eq_iff]
  omega

/-- Every return cell lies in one of five coordinate pieces: the low
westward entry, the private climb, the upper eastward traverse, the landing,
or the next hub. -/
theorem finalTypedReturnPath_mem_cases (plane : ℤ) (width : ℕ)
    {q : Tile.Geometry.Position 3} (hq : q ∈ finalTypedReturnPath plane width) :
    (q 1 = plane + 1 ∧ q 2 = 1 ∧ 0 ≤ q 0 ∧ q 0 ≤ 2) ∨
    (q 0 = 0 ∧ q 2 = 1 ∧ plane + 2 ≤ q 1 ∧ q 1 ≤ plane + 7) ∨
    (q 1 = plane + 7 ∧ q 2 = 1 ∧ 1 ≤ q 0 ∧ q 0 ≤ 3) ∨
    q = finalTypedLandingCell plane ∨
    q = finalHubCell (finalNextPlane plane) 0 := by
  rw [finalTypedReturnPath, finalTypedRailTerminus,
    finalTypedRailStopCell_endpoint] at hq
  norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six,
    List.replicate, finalWalkCells, final_translate_west,
    final_translate_outward, final_translate_east, final_translate_down,
    finalPt_eq_iff] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq |
      hq | hq | hq | hq <;> subst q
  all_goals simp [finalTypedLandingCell, finalHubCell, finalNextPlane,
    finalRowPitch, finalWriterStride, finalHubOffset, finalPt] <;> omega

/-- The track and endpoint-to-hub return own disjoint cells. -/
theorem finalTypedRailPath_ne_returnPath (plane : ℤ) (width : ℕ)
    {p q : Tile.Geometry.Position 3} (hp : p ∈ finalTypedRailPath plane width)
    (hq : q ∈ finalTypedReturnPath plane width) : p ≠ q := by
  obtain ⟨j, hj, rfl⟩ := mem_finalTypedRailPath plane width hp
  rw [finalTypedReturnPath, finalTypedRailTerminus,
    finalTypedRailStopCell_endpoint] at hq
  norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six,
    List.replicate, finalWalkCells, final_translate_west,
    final_translate_outward, final_translate_east, final_translate_down,
    finalPt_eq_iff] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq |
      hq | hq | hq | hq <;> subst q <;> intro h
  all_goals
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [finalTypedRailCell, finalRailHeadLane, finalPt] at h1 h2
    all_goals omega

/-- The sole rail--return face contact is the vertical endpoint-to-terminus
interface. -/
theorem finalTypedRail_return_adjacent_iff (plane : ℤ) (width : ℕ)
    {p q : Tile.Geometry.Position 3} (hp : p ∈ finalTypedRailPath plane width)
    (hq : q ∈ finalTypedReturnPath plane width) :
    Tile.Geometry.Adjacent p q ↔
      p = finalTypedRailCell plane width (finalTypedRailEndpoint width) ∧
      q = finalTypedRailTerminus plane width := by
  obtain ⟨j, hj, rfl⟩ := mem_finalTypedRailPath plane width hp
  have hjz : (j : ℤ) ≤ 20 * (width : ℤ) + 1 := by
    exact_mod_cast (show j ≤ 20 * width + 1 by
      simpa [finalTypedRailEndpoint] using hj)
  constructor
  · intro hadj
    rw [finalTypedReturnPath, finalTypedRailTerminus,
      finalTypedRailStopCell_endpoint] at hq
    norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six,
      List.replicate, finalWalkCells, final_translate_west,
      final_translate_outward, final_translate_east, final_translate_down,
      finalPt_eq_iff] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq |
        hq | hq | hq | hq <;> subst q
    all_goals
      rcases finalAdjacent_coordinate_cases hadj with hc | hc | hc | hc | hc | hc
      all_goals
        rcases hc with ⟨h0, h1, h2⟩
        simp [finalTypedRailCell, finalRailHeadLane, finalPt] at h0 h1 h2
        all_goals try omega
        all_goals
          constructor
          · rw [finalTypedRailCell, finalTypedRailCell]
            apply finalPt_eq_iff.mpr
            simp [finalTypedRailEndpoint, finalRailHeadLane]
            omega
          · ext i
            fin_cases i <;>
              simp [finalTypedRailTerminus, finalTypedRailStopCell_endpoint,
                finalPt]
  · rintro ⟨he, hterm⟩
    have hje : j = finalTypedRailEndpoint width := by
      have hx := congrFun he 0
      simp [finalTypedRailCell, finalRailHeadLane, finalPt] at hx
      have hez : (finalTypedRailEndpoint width : ℤ) =
          20 * (width : ℤ) + 1 := by
        simp [finalTypedRailEndpoint]
      exact_mod_cast (show (j : ℤ) =
        (finalTypedRailEndpoint width : ℤ) by omega)
    subst j
    rw [hterm]
    refine ⟨finalUp, ?_⟩
    simp [finalTypedRailTerminus, finalTypedRailStopCell,
      finalTypedRailCell, finalTypedRailEndpoint, finalRailHeadLane]

/-- Coordinate-only partition of the receipt, used to classify contacts
without unfolding the walk implementation. -/
private theorem finalReceiptPath_coordinate_cases (plane : ℤ) (width : ℕ)
    {p : Tile.Geometry.Position 3} (hp : p ∈ finalReceiptPath plane width) :
    (p 0 = 2 ∧ p 1 = plane + 5 ∧ p 2 = 0) ∨
    (p 0 = 1 ∧ p 2 = 0 ∧ plane - 1 ≤ p 1 ∧ p 1 ≤ plane + 5) ∨
    (p 1 = plane - 1 ∧ p 2 = 0 ∧ 2 ≤ p 0 ∧
      p 0 ≤ 20 * (width : ℤ) + 3) ∨
    (p 0 = 20 * (width : ℤ) + 3 ∧ p 1 = plane - 1 ∧ p 2 = -1) ∨
    (p 0 = 20 * (width : ℤ) + 3 ∧ p 1 = plane ∧ p 2 = -1) ∨
    (p 0 = 20 * (width : ℤ) + 3 ∧ p 1 = plane + 1 ∧ p 2 = -1) := by
  rcases finalReceiptPath_mem_cases plane width hp with
      (hp | hp) | hp | hp | hp | hp
  · subst p
    simp [finalEowForwardBlocker, finalPt]
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · subst p
    simp [finalPt]
  · subst p
    simp [finalPt]
  · subst p
    simp [finalReceiptHeadCell, finalRailHeadLane, finalPt]

/-- Coordinate-only partition of the endpoint return. -/
private theorem finalTypedReturnPath_coordinate_cases (plane : ℤ) (width : ℕ)
    {q : Tile.Geometry.Position 3} (hq : q ∈ finalTypedReturnPath plane width) :
    (q 1 = plane + 1 ∧ q 2 = 1 ∧ 0 ≤ q 0 ∧ q 0 ≤ 2) ∨
    (q 0 = 0 ∧ q 2 = 1 ∧ plane + 2 ≤ q 1 ∧ q 1 ≤ plane + 7) ∨
    (q 1 = plane + 7 ∧ q 2 = 1 ∧ 1 ≤ q 0 ∧ q 0 ≤ 3) ∨
    (q 0 = 3 ∧ q 1 = plane + 7 ∧ q 2 = 0) ∨
    (q 0 = 4 ∧ q 1 = plane + 7 ∧ q 2 = 0) := by
  rcases finalTypedReturnPath_mem_cases plane width hq with
      hq | hq | hq | hq | hq
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Or.inl hq))
  · subst q
    simp [finalTypedLandingCell, finalNextPlane, finalRowPitch, finalPt]
  · subst q
    simp [finalHubCell, finalNextPlane, finalRowPitch,
      finalWriterStride, finalHubOffset, finalPt]

/-- Arithmetic core of the receipt--return chord classifier. -/
private theorem finalReceipt_return_adjacent_values (plane : ℤ) (width : ℕ)
    {p q : Tile.Geometry.Position 3}
    (hp : p ∈ finalReceiptPath plane width)
    (hq : q ∈ finalTypedReturnPath plane width)
    (hadj : Tile.Geometry.Adjacent p q) :
    p 0 = 1 ∧ p 1 = plane + 1 ∧ p 2 = 0 ∧
      q 0 = 1 ∧ q 1 = plane + 1 ∧ q 2 = 1 := by
  have hp' := finalReceiptPath_coordinate_cases plane width hp
  have hq' := finalTypedReturnPath_coordinate_cases plane width hq
  rcases finalAdjacent_coordinate_cases hadj with hc | hc | hc | hc | hc | hc
  all_goals
    rcases hc with ⟨h0, h1, h2⟩
    rcases hp' with hp' | hp' | hp' | hp' | hp' | hp'
    all_goals
      rcases hq' with hq' | hq' | hq' | hq' | hq'
      all_goals omega

/-- Receipt and endpoint-return paths own disjoint lattice cells. -/
theorem finalReceiptPath_ne_returnPath (plane : ℤ) (width : ℕ)
    {p q : Tile.Geometry.Position 3} (hp : p ∈ finalReceiptPath plane width)
    (hq : q ∈ finalTypedReturnPath plane width) : p ≠ q := by
  intro heq
  subst q
  have hp' := finalReceiptPath_coordinate_cases plane width hp
  have hq' := finalTypedReturnPath_coordinate_cases plane width hq
  rcases hp' with hp' | hp' | hp' | hp' | hp' | hp'
  all_goals
    rcases hq' with hq' | hq' | hq' | hq' | hq'
    all_goals omega

/-- The dense selector reference and receipt corridor own disjoint cells. -/
theorem finalDenseTailSelectorFootprint_ne_receipt (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) {p q : Tile.Geometry.Position 3}
    (hp : p ∈ finalDenseTailSelectorFootprint mode plane width)
    (hq : q ∈ finalReceiptPath plane width) : p ≠ q := by
  intro heq
  subst q
  have hpz := finalDenseTailSelectorFootprint_height_le_neg_five mode plane width hp
  have hq' := finalReceiptPath_coordinate_cases plane width hq
  rcases hq' with hq' | hq' | hq' | hq' | hq' | hq' <;> omega

/-- The dense selector reference and fresh rail own disjoint cells. -/
theorem finalDenseTailSelectorFootprint_ne_rail (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) {p q : Tile.Geometry.Position 3}
    (hp : p ∈ finalDenseTailSelectorFootprint mode plane width)
    (hq : q ∈ finalTypedRailPath plane width) : p ≠ q := by
  intro heq
  subst q
  have hpz := finalDenseTailSelectorFootprint_height_le_neg_five mode plane width hp
  obtain ⟨j, -, rfl⟩ := mem_finalTypedRailPath plane width hq
  simp [finalTypedRailCell, finalPt] at hpz

/-- The dense selector reference and endpoint-return corridor own disjoint cells. -/
theorem finalDenseTailSelectorFootprint_ne_return (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) {p q : Tile.Geometry.Position 3}
    (hp : p ∈ finalDenseTailSelectorFootprint mode plane width)
    (hq : q ∈ finalTypedReturnPath plane width) : p ≠ q := by
  intro heq
  subst q
  have hpz := finalDenseTailSelectorFootprint_height_le_neg_five mode plane width hp
  have hq' := finalTypedReturnPath_coordinate_cases plane width hq
  rcases hq' with hq' | hq' | hq' | hq' | hq' <;> omega

/-- The receipt and endpoint return are disjoint.  Their sole face contact is
the blank vertical interface from the receipt-owned forward selector to the
first westward return cell. -/
theorem finalReceipt_return_adjacent_iff (plane : ℤ) (width : ℕ)
    {p q : Tile.Geometry.Position 3} (hp : p ∈ finalReceiptPath plane width)
    (hq : q ∈ finalTypedReturnPath plane width) :
    Tile.Geometry.Adjacent p q ↔
      p = finalRailForwardSelectorCell plane ∧
      q = finalTypedReturnFirstWestCell plane := by
  constructor
  · intro hadj
    obtain ⟨hp0, hp1, hp2, hq0, hq1, hq2⟩ :=
      finalReceipt_return_adjacent_values plane width hp hq hadj
    constructor
    · rw [finalRailForwardSelectorCell]
      ext i
      fin_cases i <;> simp [finalPt] <;> omega
    · rw [finalTypedReturnFirstWestCell]
      ext i
      fin_cases i <;> simp [finalPt] <;> omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨finalUp, ?_⟩
    simp [finalRailForwardSelectorCell, finalTypedReturnFirstWestCell]

/-! ## 6. Exact seam ledger and width-zero regression -/

/-- The receipt contains the EOW forward blocker as its initial cell. -/
theorem finalEowForwardBlocker_mem_receipt (plane : ℤ) (width : ℕ) :
    finalEowForwardBlocker plane ∈ finalReceiptPath plane width := by
  rw [finalReceiptPath]
  cases h : finalReceiptDirections width with
  | nil => simp [finalReceiptDirections] at h
  | cons d ds => simp [finalWalkCells]

/-- The first receipt cell after the blocker is the adjacent lane-one cell. -/
theorem finalReceiptFirstCell_mem (plane : ℤ) (width : ℕ) :
    finalPt 1 (plane + 5) 0 ∈ finalReceiptPath plane width := by
  rw [finalReceiptPath, finalReceiptDirections]
  simp only [List.cons_append, finalEowForwardBlocker,
    finalWalkCells, final_translate_west, List.mem_cons]
  right
  exact finalWalkCells_start_mem _ _

/-- The named EOW terminal, its forward blocker, and the first receipt cell
form an explicit two-edge unit-step seam.  A later atlas must prove that its
tail path actually ends at the named terminal; this firewall layer imports no
legacy tail implementation. -/
theorem finalEowTail_to_receipt_prefix_isChain (plane : ℤ) :
    List.IsChain Tile.Geometry.Adjacent
      [finalEowTailTerminalCell plane, finalEowForwardBlocker plane,
        finalPt 1 (plane + 5) 0] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨finalEowTerminal_adjacent_forwardBlocker plane,
    ⟨finalWest, by simp [finalEowForwardBlocker]⟩⟩

/-- At width zero the fresh rail still has one edge: head lane three to
endpoint lane two.  The receipt head remains a distinct cell below the head. -/
theorem finalTypedRail_width_zero_regression (plane : ℤ) :
    finalTypedRailEndpoint 0 = 1 ∧
    finalTypedRailPath plane 0 = [finalPt 3 (plane + 1) 0, finalPt 2 (plane + 1) 0] ∧
    finalReceiptHeadCell plane 0 = finalPt 3 (plane + 1) (-1) := by
  constructor
  · rfl
  constructor
  · norm_num [finalTypedRailPath, finalTypedRailCell, finalRailHeadLane,
      finalTypedRailEndpoint, finalWalkCells, final_translate_west, finalPt_eq_iff]
  · simp [finalReceiptHeadCell, finalRailHeadLane]

/-- Parameterized clearance contract for writer footprints that live above
this firewall.  The next writer may meet the return only at its first hub,
which is deliberately the last return cell; all other listed contacts are
forbidden.  A later atlas must instantiate this structure from its concrete
writer manifests. -/
structure FinalReturnWriterClearance
    (currentWriter nextWriter : Set (Tile.Geometry.Position 3))
    (plane : ℤ) (width : ℕ) : Prop where
  /-- The current writer does not occupy the receipt corridor. -/
  current_receipt_clear :
    ∀ p, p ∈ finalReceiptPath plane width → p ∉ currentWriter
  /-- The current writer does not occupy the fresh rail. -/
  current_rail_clear :
    ∀ p, p ∈ finalTypedRailPath plane width → p ∉ currentWriter
  /-- The current writer does not occupy the endpoint return. -/
  current_return_clear :
    ∀ p, p ∈ finalTypedReturnPath plane width → p ∉ currentWriter
  /-- The next writer does not occupy the receipt corridor. -/
  next_receipt_clear :
    ∀ p, p ∈ finalReceiptPath plane width → p ∉ nextWriter
  /-- The next writer does not occupy the fresh rail. -/
  next_rail_clear :
    ∀ p, p ∈ finalTypedRailPath plane width → p ∉ nextWriter
  /-- Any next-writer cell on the return is exactly the intended hub overlap. -/
  next_return_only_hub :
    ∀ p, p ∈ finalTypedReturnPath plane width → p ∈ nextWriter →
      p = finalHubCell (finalNextPlane plane) 0
  /-- The intended next hub is present in the next-writer footprint. -/
  next_hub_present : finalHubCell (finalNextPlane plane) 0 ∈ nextWriter

/-- Geometry package consumed by later inventory and dynamics modules.  It
does not claim that the listed cells carry matching glues or are forced. -/
theorem finalTypedReturnGeometry (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (finalReceiptPath plane width) ∧
    (finalReceiptPath plane width).Nodup ∧
    List.IsChain Tile.Geometry.Adjacent (finalTypedRailPath plane width) ∧
    (finalTypedRailPath plane width).Nodup ∧
    List.IsChain Tile.Geometry.Adjacent (finalTypedReturnPath plane width) ∧
    (finalTypedReturnPath plane width).Nodup := by
  exact ⟨finalReceiptPath_isChain plane width,
    finalReceiptPath_nodup plane width,
    finalTypedRailPath_isChain plane width,
    finalTypedRailPath_nodup plane width,
    finalTypedReturnPath_isChain plane width,
    finalTypedReturnPath_nodup plane width⟩

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
