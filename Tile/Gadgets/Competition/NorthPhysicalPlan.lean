/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.NorthProbePlan

/-!
# Continuation-based north plan and its geometric envelope

For a positive initial value, ordinary rows use the full cycle once and its
continuation thereafter. The final decrement uses its body and zeroBranch's
tail; zeroBranch already includes routePrefix and the stem. Initial zero is
not implemented here. The whole-list Nodup and prefix-vacancy gates remain
open at the previous-body/next-route seam recorded in the task report.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.NorthPhysicalPlan

open Tile.Geometry Tile.ATAM
open Tile.Gadgets.CounterProbe
open Tile.Gadgets.CounterProbe.GeneratedRow
open Tile.Gadgets.CounterProbe.EowComposition

/-- Endpoint-bearing row contribution. At the final decrement the zero branch
replaces the ordinary EOW return; its first cell is the body exit, hence tail. -/
def physicalRowPiece (L : Layout.Data) (r : ℕ) : List (Position 3) :=
  if r + 1 < L.initial then Frame.placedCounterCycle L r
  else Frame.placedRow L r (counterRowIn L.width L.initial r)
      (counterRowOut L.width L.initial r) ++ (Frame.zeroBranch L r).tail

/-- Later rows omit the hub already occupied by the preceding return. The
ordinary-row branch uses the tree's named placedCycleTail interface. -/
def physicalRowSegment (L : Layout.Data) (r : ℕ) : List (Position 3) :=
  if r = 0 then physicalRowPiece L r
  else if r + 1 < L.initial then
    Frame.placedCycleTail L r (counterRowIn L.width L.initial r)
      (counterRowOut L.width L.initial r)
  else (physicalRowPiece L r).tail

/-- Candidate positive-initial-value placement list from launch through the tip.
The zero-initial prescan is outside this definition: at initial zero it is empty.
No physical execution or whole-list self-avoidance is asserted by this name. -/
def physicalPlan (L : Layout.Data) : List (Position 3) :=
  (List.range L.initial).flatMap (physicalRowSegment L)

/-- With the all-row cut, the required separation is exactly the proposed
padding inequality. Layout.room supplies the span identity used by omega. -/
theorem separation_iff (L : Layout.Data) :
    (4 * (L.width : ℤ) + 6 ≤ (L.span : ℤ) - 2 * (L.initial : ℤ) ∧
      -(-2 : ℤ) + 2 ≤ (L.span : ℤ) - 2 * (L.initial : ℤ)) ↔
      4 * L.width + 2 ≤ L.spatialPadding := by
  have hsum := L.bodyDepth_add_spatialPadding
  have hspan := L.one_le_span
  have hw := L.one_le_width
  have hb : Layout.bodyDepth L.initial = 2 * L.initial + 3 := by
    simp [Layout.bodyDepth, Layout.scaffoldDepth, Layout.planesPerRow]
    omega
  omega

/-- Every route-prefix position is already a position of the full cycle: index
zero is its body's last exit, and positive indices belong to the EOW tail. -/
theorem routePrefix_subset_cycle (L : Layout.Data) (r : ℕ) :
    ∀ p ∈ Frame.routePrefix L r, p ∈ Frame.placedCounterCycle L r := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hj9 : j < 9 := by simp at hj; omega
  apply List.mem_map.mpr
  refine ⟨_, ?_, rfl⟩
  apply (mem_rowCycle_iff L.width r _ _).mpr
  by_cases hz : j = 0
  · subst j
    obtain ⟨m, hm⟩ : ∃ m, L.width = m + 1 :=
      ⟨L.width - 1, by have := L.one_le_width; omega⟩
    apply Or.inl
    rw [hm, Frame.routeCell_zero m r
      (counterRowIn L.width L.initial r m) (counterRowOut L.width L.initial r m)]
    exact columnCell_mem_generatedRow r _ _ (by omega) 25
  · apply Or.inr
    exact (mem_tail_eowRoute_iff L.width r _).mpr
      ⟨j, by omega, Frame.route_index_lt L hj9, rfl⟩

/-- Every physical segment position is either in its full cycle's geometry or
in the dedicated zero-result suffix. This is containment, not a Nodup claim. -/
theorem segment_mem_cycle_or_zeroSuffix (L : Layout.Data) (r : ℕ) :
    ∀ p ∈ physicalRowSegment L r,
      p ∈ Frame.placedCounterCycle L r ∨ p ∈ Frame.zeroSuffix L := by
  have hpiece : ∀ p ∈ physicalRowPiece L r,
      p ∈ Frame.placedCounterCycle L r ∨ p ∈ Frame.zeroSuffix L := by
    intro p hp
    unfold physicalRowPiece at hp
    split_ifs at hp with hr
    · exact Or.inl hp
    · rcases List.mem_append.mp hp with hb | hz
      · apply Or.inl
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        exact List.mem_map.mpr ⟨q,
          (mem_rowCycle_iff L.width r _ _).mpr (Or.inl hq), rfl⟩
      · have hz' := List.mem_of_mem_tail hz
        rcases List.mem_append.mp hz' with hpref | hsuf
        · exact Or.inl (routePrefix_subset_cycle L r p hpref)
        · exact Or.inr hsuf
  intro p hp
  unfold physicalRowSegment at hp
  split_ifs at hp with hz hr
  · exact hpiece p hp
  · apply Or.inl
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨q, List.mem_of_mem_tail hq, rfl⟩
  · exact hpiece p (List.mem_of_mem_tail hp)

/-- An inward point beyond every row's body depth, before the centre, lies in
the all-row stem. This is the coordinate bridge for the two zero markers. -/
theorem inwardPoint_mem_planStem (L : Layout.Data) (d : ℕ)
    (hd : 2 * L.initial < d) (hs : d < L.span) :
    Layout.inwardPoint L.anchor d ∈ Pinwheel.Stem L.center 0
      ((L.span : ℤ) - 2 * (L.initial : ℤ)) := by
  refine ⟨(L.span : ℤ) - (d : ℤ), by omega, by omega, ?_, ?_⟩
  · simp [Layout.Data.center, Layout.inwardPoint, Position.translate,
      Pinwheel.outward, Layout.pt_zero]
  · simp [Layout.Data.center, Layout.inwardPoint, Position.translate,
      Pinwheel.outward, Layout.pt_one]
    omega

/-- Both zero markers and the whole terminal stem lie in the punctured stem
of the all-row envelope, including its radius-one tip. -/
theorem zeroSuffix_subset_planStem (L : Layout.Data) :
    ∀ p ∈ Frame.zeroSuffix L, p ∈ Pinwheel.Stem L.center 0
      ((L.span : ℤ) - 2 * (L.initial : ℤ)) := by
  intro p hp
  have hroom := L.room
  have hb : Layout.bodyDepth L.initial = 2 * L.initial + 3 := by
    simp [Layout.bodyDepth, Layout.scaffoldDepth, Layout.planesPerRow]
    omega
  rcases List.mem_cons.mp hp with rfl | hp
  · rw [Frame.frameEmbed_markerCell]
    exact inwardPoint_mem_planStem L _ (by omega) (by omega)
  · rcases List.mem_cons.mp hp with rfl | hp
    · rw [Frame.frameEmbed_markerConnector]
      exact inwardPoint_mem_planStem L _ (by omega) (by omega)
    · exact NorthProbePlan.stem_subset_planStem L L.initial (le_refl _) p hp

/-- All candidate physical positions fit the all-row pre-claim envelope. No
separation premise is needed for containment itself. -/
theorem physicalPlan_subset_preClaim (L : Layout.Data) :
    ∀ p ∈ physicalPlan L,
      p ∈ Pinwheel.PreClaim L.center 0 (-2)
        ((L.span : ℤ) - 2 * (L.initial : ℤ))
        (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro p hp
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hp
  rcases segment_mem_cycle_or_zeroSuffix L r p hp with hc | hz
  · apply NorthProbePlan.northPlan_subset_preClaim L L.initial (le_refl _)
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hc⟩)
  · exact Or.inr (zeroSuffix_subset_planStem L p hz)

/-- The coarse previous-body and next-route windows actually overlap. This
witness is not claimed to be in either route; it explains why these bounds
alone cannot close the missing cross-piece disjointness proof. -/
theorem previous_body_next_route_window_overlap (width r : ℕ) (hw : 1 ≤ width) :
    ∃ x y z : ℤ,
      0 ≤ x ∧ x ≤ 4 * (width : ℤ) - 1 ∧
      -2 * (r : ℤ) - 2 ≤ y ∧ y ≤ -2 * (r : ℤ) ∧ -3 ≤ z ∧ z ≤ 3 ∧
      -2 ≤ x ∧ x ≤ 4 * (width : ℤ) + 5 ∧
      -2 * ((r : ℤ) + 1) - 2 ≤ y ∧ y ≤ -2 * ((r : ℤ) + 1) + 1 ∧
      -3 ≤ z ∧ z ≤ 5 := by
  exact ⟨4 * (width : ℤ) - 1, -2 * (r : ℤ) - 2, 0, by omega⟩

#print axioms separation_iff
#print axioms routePrefix_subset_cycle
#print axioms segment_mem_cycle_or_zeroSuffix
#print axioms inwardPoint_mem_planStem
#print axioms zeroSuffix_subset_planStem
#print axioms physicalPlan_subset_preClaim
#print axioms previous_body_next_route_window_overlap

end Tile.Gadgets.Competition.NorthPhysicalPlan
