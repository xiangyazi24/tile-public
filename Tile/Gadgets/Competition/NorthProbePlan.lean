/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.NorthOnlyStart

/-!
# Audit of the proposed concatenation of full counter cycles

This is the literal position list requested: full arithmetic cycles followed
by the stem. It has the correct bit handoff and a bounded pre-claim envelope,
but it is NOT a physical placement plan. Consecutive full cycles repeat their
shared hub. We certify that obstruction instead of asserting false Nodup or
remaining-route vacancy. Final zero-branch chronology is also separate.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.NorthProbePlan

open Tile.Geometry Tile.ATAM
open Tile.Gadgets.CounterProbe

/-- Literal full-cycle concatenation with the existing arithmetic bit family.
This audit object deliberately retains the shared endpoints of each cycle. -/
def northPlan (L : Layout.Data) (rows : ℕ) : List (Position 3) :=
  (List.range rows).flatMap (Frame.placedCounterCycle L) ++ Frame.stem L

/-- The plan's row output and next input are the same arithmetic bit function. -/
theorem northPlan_handoff (L : Layout.Data) (r : ℕ) :
    GeneratedRow.counterRowOut L.width L.initial r =
      GeneratedRow.counterRowIn L.width L.initial (r + 1) :=
  Frame.placedCounterCycle_handoff L r

/-- All stem cells lie on the punctured axis below the body envelope. The row
bound is necessary to compare this fixed terminal stem with the row family. -/
theorem stem_subset_planStem (L : Layout.Data) (rows : ℕ) (hr : rows ≤ L.initial) :
    ∀ p ∈ Frame.stem L, p ∈ Pinwheel.Stem L.center 0
      ((L.span : ℤ) - 2 * (rows : ℤ)) := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hj' : j < L.spatialPadding + 1 := List.mem_range.mp hj
  have hsum := L.bodyDepth_add_spatialPadding
  have hbody : Layout.bodyDepth L.initial = 2 * L.initial + 3 := by
    simp [Layout.bodyDepth, Layout.scaffoldDepth, Layout.planesPerRow]
    omega
  refine ⟨(L.span : ℤ) - (Layout.bodyDepth L.initial + j : ℕ), ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · simp [Frame.stemCell, Layout.Data.center, Layout.inwardPoint,
      Position.translate, Pinwheel.outward, Layout.pt_zero]
  · simp [Frame.stemCell, Layout.Data.center, Layout.inwardPoint,
      Position.translate, Pinwheel.outward, Layout.pt_one]
    omega

/-- The union is contained with a radial lower bound for ALL rows, not the
row-zero-only bound span-2. This does not make the list self-avoiding. -/
theorem northPlan_subset_preClaim (L : Layout.Data) (rows : ℕ)
    (hr : rows ≤ L.initial) :
    ∀ p ∈ northPlan L rows,
      p ∈ Pinwheel.PreClaim L.center 0 (-2)
        ((L.span : ℤ) - 2 * (rows : ℤ))
        (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro p hp
  rcases List.mem_append.mp hp with hc | hs
  · obtain ⟨r, hrange, hp⟩ := List.mem_flatMap.mp hc
    have hrr : r < rows := List.mem_range.mp hrange
    have hb := CounterBand.placedCycle_subset_band L r
      (GeneratedRow.counterRowIn L.width L.initial r)
      (GeneratedRow.counterRowOut L.width L.initial r) L.one_le_width p hp
    obtain ⟨a, b, ha, hah, hb0, hbw, hx, hy⟩ := hb
    apply Or.inl
    refine ⟨a, b, ?_, ?_, hb0, hbw, hx, hy⟩ <;>
      simp only [Geometry.sweepPlane] at ha hah <;> omega
  · exact Or.inr (stem_subset_planStem L rows hr p hs)

/-- The same hub occurs in both consecutive full cycles, regardless of bits. -/
theorem cycle_boundary_mem (L : Layout.Data) (r : ℕ) :
    Frame.frameEmbed L (Geometry.armCell 0 (r + 1)) ∈ Frame.placedCounterCycle L r ∧
    Frame.frameEmbed L (Geometry.armCell 0 (r + 1)) ∈ Frame.placedCounterCycle L (r + 1) := by
  constructor
  · exact List.mem_of_mem_getLast? (Frame.getLast?_placedCycle L r _ _)
  · obtain ⟨n, hn⟩ : ∃ n, L.width = n + 1 :=
      ⟨L.width - 1, by have := L.one_le_width; omega⟩
    exact List.mem_of_mem_head? (Frame.head?_placedCycle L (r + 1) _ _ hn)

/-- Two rows expand to two full cycles followed by the terminal stem. -/
theorem northPlan_two (L : Layout.Data) :
    northPlan L 2 = Frame.placedCounterCycle L 0 ++
      (Frame.placedCounterCycle L 1 ++ Frame.stem L) := by
  simp [northPlan, List.range_succ, List.append_assoc]

/-- The requested universal Nodup statement is false for every layout at two
rows: the first row's last hub is the next row's first hub. -/
theorem northPlan_not_nodup (L : Layout.Data) : ¬ (northPlan L 2).Nodup := by
  rw [northPlan_two]
  intro hn
  have hc := cycle_boundary_mem L 0
  have hd := (List.nodup_append.mp hn).2.2
  exact hd _ hc.1 _ (List.mem_append_left _ hc.2) rfl

/-- The same raw-prefix construction as task 012, now for the proposed whole
list. This is an audit configuration, not a legal assembly run. -/
noncomputable def northState (L : Layout.Data) (rows : ℕ)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) (n : ℕ) :
    RawAssembly 3 (GluePort Inventory.Glue) := by
  classical
  exact (Seed.rawSeed L).runPlacements
    (((northPlan L rows).take n).map (fun p => ⟨p, tileAt p⟩))

/-- At the first cycle boundary the next planned hub is already occupied.
Thus the requested remaining-route vacancy is false for every tile assignment,
not merely unavailable from the pinwheel theorem. -/
theorem northPlan_remaining_impossible (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) :
    ¬ ∀ n, ∀ p ∈ (northPlan L 2).drop n, northState L 2 tileAt n p = none := by
  intro hv
  let n := (Frame.placedCounterCycle L 0).length
  let p := Frame.frameEmbed L (Geometry.armCell 0 1)
  have hc := cycle_boundary_mem L 0
  have ht : p ∈ (northPlan L 2).take n := by
    simpa [northPlan_two, n, p] using hc.1
  have hd : p ∈ (northPlan L 2).drop n := by
    simpa [northPlan_two, n, p] using
      (List.mem_append_left (Frame.stem L) hc.2)
  have hs : p ∈ (northState L 2 tileAt n).support := by
    change p ∈ ((Seed.rawSeed L).runPlacements
      (((northPlan L 2).take n).map (fun q => ⟨q, tileAt q⟩))).support
    rw [NorthOnlyStart.runPositions_support]
    exact Or.inr ht
  exact hs (hv n p hd)

#print axioms northPlan_handoff
#print axioms stem_subset_planStem
#print axioms northPlan_subset_preClaim
#print axioms cycle_boundary_mem
#print axioms northPlan_two
#print axioms northPlan_not_nodup
#print axioms northPlan_remaining_impossible

end Tile.Gadgets.Competition.NorthProbePlan
