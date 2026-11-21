/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnGeometry

/-!
# Occupancy selectors for the width-dependent receipt transit

The receipt contains an eastward segment of length `20 * width + 2`.  A fixed
finite tile alphabet cannot count that distance.  Instead, only phase two of a
period-twenty transit exposes a downward turn.  The frame occupies the turn
cell at every earlier phase-two occurrence and leaves the genuine endpoint
open; a preoccupied frame selector fills the cell immediately east of the
endpoint, closing the forward continuation.

This module certifies only the selector coordinates and their separation from
the dynamic route.  Tile faces and exact candidate dynamics belong to the
following inventory layer.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-- Period-twenty phase of an eastward receipt-transit index. -/
def finalReceiptTransitPhase (index : ℕ) : Fin 20 :=
  ⟨index % 20, Nat.mod_lt _ (by omega)⟩

/-- Phase two is the unique receipt-turn phase. -/
def finalReceiptTurnPhase : Fin 20 := ⟨2, by omega⟩

/-- Eastward receipt-transit cell at index `j`; index zero is lane one and the
genuine endpoint has index `20 * width + 2`. -/
def finalReceiptTransitCell (plane : ℤ) (j : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (1 + (j : ℤ)) (plane - 1) 0

/-- Candidate downward turn cell below receipt-transit index `j`. -/
def finalReceiptTurnCell (plane : ℤ) (j : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (1 + (j : ℤ)) (plane - 1) (-1)

/-- Index of the genuine receipt turn. -/
def finalReceiptEndpointIndex (width : ℕ) : ℕ := 20 * width + 2

/-- The cell immediately east of the receipt endpoint, occupied to suppress
forward transit once the genuine turn becomes available. -/
def finalReceiptForwardSelectorCell (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Position 3 :=
  finalPt (20 * (width : ℤ) + 4) (plane - 1) 0

/-- Turn blockers for all earlier phase-two occurrences, followed by the
single forward blocker beyond the genuine endpoint. -/
def finalReceiptSelectorFootprint (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  ((List.range width).map fun (i : ℕ) =>
      finalPt (20 * (i : ℤ) + 3) (plane - 1) (-1)) ++
    [finalReceiptForwardSelectorCell plane width]

/-- The genuine endpoint always has receipt turn phase two. -/
@[simp]
theorem finalReceiptEndpoint_phase (width : ℕ) :
    finalReceiptTransitPhase (finalReceiptEndpointIndex width) =
      finalReceiptTurnPhase := by
  apply Fin.ext
  simp [finalReceiptTransitPhase, finalReceiptEndpointIndex,
    finalReceiptTurnPhase]

/-- Every earlier selector index also has phase two. -/
theorem finalReceiptSelector_phase (i : ℕ) :
    finalReceiptTransitPhase (20 * i + 2) = finalReceiptTurnPhase := by
  apply Fin.ext
  simp [finalReceiptTransitPhase, finalReceiptTurnPhase]

/-- The phase-two indices are exactly the integers congruent to two modulo
twenty.  This is the arithmetic inversion used by the occupancy selector. -/
theorem finalReceiptTransitPhase_eq_turn_iff (j : ℕ) :
    finalReceiptTransitPhase j = finalReceiptTurnPhase ↔
      ∃ i : ℕ, j = 20 * i + 2 := by
  constructor
  · intro equality
    have hmod : j % 20 = 2 := congrArg Fin.val equality
    refine ⟨j / 20, ?_⟩
    have hdivision := Nat.mod_add_div j 20
    omega
  · rintro ⟨i, rfl⟩
    exact finalReceiptSelector_phase i

/-- Up to the genuine endpoint, every phase-two occurrence is either one of
the `width` blocked sites or the endpoint itself. -/
theorem finalReceiptTurnPhase_bounded_iff {width j : ℕ}
    (hj : j ≤ finalReceiptEndpointIndex width) :
    finalReceiptTransitPhase j = finalReceiptTurnPhase ↔
      ∃ i ≤ width, j = 20 * i + 2 := by
  rw [finalReceiptTransitPhase_eq_turn_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    simp [finalReceiptEndpointIndex] at hj
    omega
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩

/-- The genuine endpoint index is strictly after every earlier selector. -/
theorem finalReceiptSelectorIndex_lt_endpoint {width i : ℕ} (hi : i < width) :
    20 * i + 2 < finalReceiptEndpointIndex width := by
  simp [finalReceiptEndpointIndex]
  omega

/-- The phase-one rail indices are exactly the integers congruent to one
modulo twenty. -/
theorem finalTypedRailPhase_eq_stop_iff (j : ℕ) :
    finalTypedRailPhase j = finalTypedRailStopPhase ↔
      ∃ i : ℕ, j = 20 * i + 1 := by
  constructor
  · intro equality
    have hmod : j % 20 = 1 := congrArg Fin.val equality
    refine ⟨j / 20, ?_⟩
    have hdivision := Nat.mod_add_div j 20
    omega
  · rintro ⟨i, rfl⟩
    exact finalTypedRailPhase_twenty_mul_add_one i

/-- Up to the final rail endpoint, every stop phase is one of the width-many
ordinary selector sites or the endpoint itself. -/
theorem finalTypedRailStopPhase_bounded_iff {width j : ℕ}
    (hj : j ≤ finalTypedRailEndpoint width) :
    finalTypedRailPhase j = finalTypedRailStopPhase ↔
      ∃ i ≤ width, j = 20 * i + 1 := by
  rw [finalTypedRailPhase_eq_stop_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_, rfl⟩
    simp [finalTypedRailEndpoint] at hj
    omega
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩

/-- At width zero the fresh rail still has two distinct track cells: the head
at index zero and the phase-one endpoint at index one. -/
theorem finalTypedRailEndpoint_zero : finalTypedRailEndpoint 0 = 1 := by
  rfl

/-- The width-zero rail endpoint, rather than the head, carries the unique
stop phase. -/
theorem finalTypedRailEndpoint_zero_phase :
    finalTypedRailPhase (finalTypedRailEndpoint 0) =
      finalTypedRailStopPhase := by
  exact finalTypedRailPhase_endpoint 0

/-- The named receipt endpoint cell agrees with the last horizontal-transit
cell. -/
theorem finalReceiptTransitCell_endpoint (plane : ℤ) (width : ℕ) :
    finalReceiptTransitCell plane (finalReceiptEndpointIndex width) =
      finalPt (finalRailHeadLane width) (plane - 1) 0 := by
  apply finalPt_eq_iff.mpr
  simp [finalReceiptEndpointIndex, finalRailHeadLane]
  omega

/-- A turn selector is one downward step from its phase-two transit cell. -/
theorem finalReceiptTurnCell_adjacent (plane : ℤ) (j : ℕ) :
    Tile.Geometry.Adjacent (finalReceiptTransitCell plane j)
      (finalReceiptTurnCell plane j) := by
  refine ⟨finalDown, ?_⟩
  simp [finalReceiptTransitCell, finalReceiptTurnCell]

/-- The forward selector is one eastward step beyond the endpoint transit
cell. -/
theorem finalReceiptForwardSelector_adjacent_endpoint (plane : ℤ)
    (width : ℕ) :
    Tile.Geometry.Adjacent
      (finalReceiptTransitCell plane (finalReceiptEndpointIndex width))
      (finalReceiptForwardSelectorCell plane width) := by
  refine ⟨finalEast, ?_⟩
  rw [finalReceiptTransitCell, final_translate_east]
  apply finalPt_eq_iff.mpr
  simp [finalReceiptEndpointIndex]
  omega

/-- The receipt-selector footprint has no repeated cell. -/
theorem finalReceiptSelectorFootprint_nodup (plane : ℤ) (width : ℕ) :
    (finalReceiptSelectorFootprint plane width).Nodup := by
  rw [finalReceiptSelectorFootprint, List.nodup_append]
  refine ⟨List.nodup_range.map ?_, by simp, ?_⟩
  · intro i j equality
    have hx := congrFun equality 0
    simp [finalPt] at hx
    omega
  · intro p hp q hq
    simp only [List.mem_singleton] at hq
    subst q
    rw [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    intro equality
    have hx := congrFun equality 0
    have hi' := List.mem_range.mp hi
    simp [finalReceiptForwardSelectorCell, finalPt] at hx
    omega

/-- No earlier turn blocker occupies the genuine endpoint turn cell. -/
theorem finalReceiptSelectorFootprint_ne_endpointTurn (plane : ℤ)
    (width : ℕ) {p : Tile.Geometry.Position 3}
    (hp : p ∈ finalReceiptSelectorFootprint plane width) :
    p ≠ finalReceiptTurnCell plane (finalReceiptEndpointIndex width) := by
  rw [finalReceiptSelectorFootprint, List.mem_append] at hp
  rcases hp with hp | hp
  · rw [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    intro equality
    have hx := congrFun equality 0
    have hi' := List.mem_range.mp hi
    simp [finalReceiptTurnCell, finalReceiptEndpointIndex, finalPt] at hx
    omega
  · simp only [List.mem_singleton] at hp
    subst p
    intro equality
    have hz := congrFun equality 2
    simp [finalReceiptForwardSelectorCell, finalReceiptTurnCell, finalPt] at hz

/-- Every receipt selector lies outside the dynamic receipt route. -/
theorem finalReceiptSelectorFootprint_ne_receipt (plane : ℤ) (width : ℕ)
    {selector dynamic : Tile.Geometry.Position 3}
    (hselector : selector ∈ finalReceiptSelectorFootprint plane width)
    (hdynamic : dynamic ∈ finalReceiptPath plane width) :
    selector ≠ dynamic := by
  rw [finalReceiptSelectorFootprint, List.mem_append] at hselector
  rcases hselector with hturn | hforward
  · rw [List.mem_map] at hturn
    obtain ⟨i, hi, rfl⟩ := hturn
    have hi' := List.mem_range.mp hi
    rcases finalReceiptPath_mem_cases plane width hdynamic with
      hentry | hhorizontal | hdrop | houtOne | houtTwo
    · rcases hentry with hblocker | hinward
      · intro equality
        rw [hblocker] at equality
        have hz := congrFun equality 2
        simp [finalEowForwardBlocker, finalPt] at hz
      · intro equality
        have hz := congrFun equality 2
        have hdz := hinward.2.1
        simp [finalPt] at hz
        omega
    · intro equality
      have hz := congrFun equality 2
      have hdz := hhorizontal.2.1
      simp [finalPt] at hz
      omega
    · intro equality
      rw [hdrop] at equality
      have hx := congrFun equality 0
      simp [finalPt] at hx
      omega
    · intro equality
      rw [houtOne] at equality
      have hy := congrFun equality 1
      simp [finalPt] at hy
    · intro equality
      rw [houtTwo] at equality
      have hy := congrFun equality 1
      simp [finalReceiptHeadCell, finalPt] at hy
      omega
  · simp only [List.mem_singleton] at hforward
    subst selector
    rcases finalReceiptPath_mem_cases plane width hdynamic with
      hentry | hhorizontal | hdrop | houtOne | houtTwo
    · rcases hentry with hblocker | hinward
      · intro equality
        rw [hblocker] at equality
        have hx := congrFun equality 0
        simp [finalReceiptForwardSelectorCell, finalEowForwardBlocker, finalPt] at hx
        omega
      · intro equality
        have hx := congrFun equality 0
        simp [finalReceiptForwardSelectorCell, finalPt] at hx
        omega
    · intro equality
      have hx := congrFun equality 0
      have hdx := hhorizontal.2.2.2
      simp [finalReceiptForwardSelectorCell, finalPt] at hx
      omega
    · intro equality
      rw [hdrop] at equality
      have hx := congrFun equality 0
      simp [finalReceiptForwardSelectorCell, finalPt] at hx
    · intro equality
      rw [houtOne] at equality
      have hx := congrFun equality 0
      simp [finalReceiptForwardSelectorCell, finalPt] at hx
    · intro equality
      rw [houtTwo] at equality
      have hx := congrFun equality 0
      simp [finalReceiptForwardSelectorCell, finalReceiptHeadCell,
        finalRailHeadLane, finalPt] at hx

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
