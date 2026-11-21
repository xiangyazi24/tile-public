/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.Layout

/-!
# Sparse period-twenty selectors for the final tail

The final tail crosses one twenty-lane writer block per counter digit.  A dense
row of blockers would require a second width-counting process merely to build
that row.  The sparse design instead lets only one residue class of tail cells
offer the upward turn.  Every ordinary writer preoccupies the turn target in
its own block, while the genuine lane-two endpoint is left open and its lane-one
continuation is occupied.

This file freezes the arithmetic and coordinates of that selector scheme.  It
does not assert that the writer has already placed the blockers, assign tile
faces, or derive an attachment classifier; those are dynamics obligations of
the final writer inventory.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Periodic turn indices -/

/-- The transit index of the first phase-zero tail cell.  The scan-copy and
decrement tails begin in spatial phases seven and eight, respectively. -/
def finalSparseTailTurnOffset (mode : FinalTailMode) : ℕ :=
  7 + mode.index

/-- A westward transit index offers a turn exactly in the one residue class
selected by the tail mode. -/
def finalSparseTailIsTurnIndex (mode : FinalTailMode) (index : ℕ) : Prop :=
  index % 20 = finalSparseTailTurnOffset mode

/-- Both mode-specific turn offsets are genuine residues modulo twenty. -/
theorem finalSparseTailTurnOffset_lt_twenty (mode : FinalTailMode) :
    finalSparseTailTurnOffset mode < 20 := by
  cases mode <;> decide

/-- The turn indices are exactly the mode-dependent arithmetic progression. -/
theorem finalSparseTailIsTurnIndex_iff (mode : FinalTailMode) (index : ℕ) :
    finalSparseTailIsTurnIndex mode index ↔
      ∃ block : ℕ, index = 20 * block + finalSparseTailTurnOffset mode := by
  constructor
  · intro hturn
    refine ⟨index / 20, ?_⟩
    have hdivision := Nat.mod_add_div index 20
    unfold finalSparseTailIsTurnIndex at hturn
    omega
  · rintro ⟨block, rfl⟩
    cases mode <;>
      simp [finalSparseTailIsTurnIndex, finalSparseTailTurnOffset,
        FinalTailMode.index]

/-- Up to the genuine endpoint, every possible turn is either one of the
`width` premature turns or the endpoint itself. -/
theorem finalSparseTailIsTurnIndex_bounded_iff {mode : FinalTailMode}
    {width index : ℕ} (hindex : index ≤ finalTailTransitLength mode width) :
    finalSparseTailIsTurnIndex mode index ↔
      ∃ block ≤ width,
        index = 20 * block + finalSparseTailTurnOffset mode := by
  rw [finalSparseTailIsTurnIndex_iff]
  constructor
  · rintro ⟨block, hblock⟩
    refine ⟨block, ?_, hblock⟩
    rw [hblock] at hindex
    cases mode <;>
      simp [finalTailTransitLength, finalTailTransitLane, finalEowLane,
        finalSparseTailTurnOffset, FinalTailMode.index] at hindex ⊢ <;>
      omega
  · rintro ⟨block, -, hblock⟩
    exact ⟨block, hblock⟩

/-- The genuine tail endpoint is the last turn index. -/
theorem finalSparseTailEndpoint_isTurnIndex (mode : FinalTailMode) (width : ℕ) :
    finalSparseTailIsTurnIndex mode (finalTailTransitLength mode width) := by
  rw [finalSparseTailIsTurnIndex_iff]
  refine ⟨width, ?_⟩
  cases mode <;>
    simp [finalTailTransitLength, finalTailTransitLane, finalEowLane,
      finalSparseTailTurnOffset, FinalTailMode.index]

/-- Reversing the ordinary writer blocks gives the premature turn index owned
by column `column`. -/
def finalSparseTailPrematureIndex (mode : FinalTailMode) (width column : ℕ) : ℕ :=
  20 * (width - column - 1) + finalSparseTailTurnOffset mode

/-- Every ordinary writer's selector lies at a turn phase. -/
theorem finalSparseTailPrematureIndex_isTurn {mode : FinalTailMode}
    {width column : ℕ} :
    finalSparseTailIsTurnIndex mode
      (finalSparseTailPrematureIndex mode width column) := by
  rw [finalSparseTailIsTurnIndex_iff]
  exact ⟨20 * (width - column - 1) / 20, by
    simp [finalSparseTailPrematureIndex]⟩

/-- Every ordinary selector occurs strictly before the genuine endpoint. -/
theorem finalSparseTailPrematureIndex_lt_endpoint {mode : FinalTailMode}
    {width column : ℕ} (hcolumn : column < width) :
    finalSparseTailPrematureIndex mode width column <
      finalTailTransitLength mode width := by
  cases mode <;>
    simp [finalSparseTailPrematureIndex, finalSparseTailTurnOffset,
      finalTailTransitLength, finalTailTransitLane, finalEowLane,
      FinalTailMode.index] <;>
    omega

/-! ## 2. Sparse selector coordinates -/

/-- The selector deposited by ordinary writer `column`, one step above the
premature phase-zero tail cell in that writer block. -/
def finalSparseTailTurnSelectorCell (mode : FinalTailMode) (plane : ℤ)
    (column : ℕ) : Tile.Geometry.Position 3 :=
  finalPt (20 * (column : ℤ) + 22) (plane + 6)
    (finalTailLowerHeight mode + 1)

/-- The sparse tail-selector footprint contains one turn blocker per writer
column and the single lane-one forward blocker. -/
def finalSparseTailSelectorFootprint (mode : FinalTailMode) (plane : ℤ)
    (width : ℕ) : List (Tile.Geometry.Position 3) :=
  (List.range width).map (finalSparseTailTurnSelectorCell mode plane) ++
    [finalTailForwardSelectorCell mode plane]

/-- The reversed premature index lands in local lane `20*column+22`, exactly
under the selector deposited by that writer column. -/
theorem finalSparseTailTransitCell_premature {mode : FinalTailMode}
    {plane : ℤ} {width column : ℕ} (hcolumn : column < width) :
    finalTailTransitCell mode plane width
        (finalSparseTailPrematureIndex mode width column) =
      finalPt (20 * (column : ℤ) + 22) (plane + 6)
        (finalTailLowerHeight mode) := by
  apply finalPt_eq_iff.mpr
  cases mode <;>
    simp [finalSparseTailPrematureIndex,
      finalSparseTailTurnOffset, finalTailTransitLane, finalEowLane,
      FinalTailMode.index] <;>
    omega

/-- Each sparse turn selector is the upper neighbour of its premature tail
cell, so occupancy can suppress that turn without contributing a bond. -/
theorem finalSparseTailTurnSelector_adjacent {mode : FinalTailMode}
    {plane : ℤ} {width column : ℕ} (hcolumn : column < width) :
    Tile.Geometry.Adjacent
      (finalTailTransitCell mode plane width
        (finalSparseTailPrematureIndex mode width column))
      (finalSparseTailTurnSelectorCell mode plane column) := by
  refine ⟨finalUp, ?_⟩
  rw [finalSparseTailTransitCell_premature hcolumn, final_translate_up]
  rfl

/-- The last tail transit cell is always the genuine lane-two endpoint. -/
theorem finalSparseTailTransitCell_endpoint (mode : FinalTailMode) (plane : ℤ)
    (width : ℕ) :
    finalTailTransitCell mode plane width (finalTailTransitLength mode width) =
      finalPt 2 (plane + 6) (finalTailLowerHeight mode) := by
  apply finalPt_eq_iff.mpr
  simp [finalTailTransitLength]
  have hlength : 2 ≤ finalTailTransitLane mode width := by
    cases mode <;>
      simp [finalTailTransitLane, finalEowLane, FinalTailMode.index]
  omega

/-- The lane-one forward selector is the west neighbour of the genuine
lane-two endpoint. -/
theorem finalSparseTailForwardSelector_adjacent_endpoint (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Adjacent
      (finalTailTransitCell mode plane width (finalTailTransitLength mode width))
      (finalTailForwardSelectorCell mode plane) := by
  refine ⟨finalWest, ?_⟩
  rw [finalSparseTailTransitCell_endpoint, final_translate_west]
  rfl

/-- No ordinary turn selector occupies the genuine endpoint turn cell. -/
theorem finalSparseTailTurnSelector_ne_endpoint (mode : FinalTailMode)
    (plane : ℤ) (column : ℕ) :
    finalSparseTailTurnSelectorCell mode plane column ≠
      finalPt 2 (plane + 6) (finalTailLowerHeight mode + 1) := by
  intro equality
  have hx := congrFun equality 0
  simp [finalSparseTailTurnSelectorCell, finalPt] at hx
  omega

/-- The sparse selector list contains no repeated cell. -/
theorem finalSparseTailSelectorFootprint_nodup (mode : FinalTailMode)
    (plane : ℤ) (width : ℕ) :
    (finalSparseTailSelectorFootprint mode plane width).Nodup := by
  rw [finalSparseTailSelectorFootprint, List.nodup_append]
  refine ⟨List.nodup_range.map ?_, by simp, ?_⟩
  · intro first second equality
    have hx := congrFun equality 0
    simp [finalSparseTailTurnSelectorCell, finalPt] at hx
    omega
  · intro selector hselector forward hforward
    simp only [List.mem_singleton] at hforward
    subst forward
    rw [List.mem_map] at hselector
    obtain ⟨column, hcolumn, rfl⟩ := hselector
    intro equality
    have hx := congrFun equality 0
    simp [finalSparseTailTurnSelectorCell, finalTailForwardSelectorCell,
      finalPt] at hx
    omega

/-- At width zero there are no ordinary turn blockers; only the endpoint's
lane-one forward selector remains. -/
@[simp]
theorem finalSparseTailSelectorFootprint_zero (mode : FinalTailMode) (plane : ℤ) :
    finalSparseTailSelectorFootprint mode plane 0 =
      [finalTailForwardSelectorCell mode plane] := by
  rfl

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
