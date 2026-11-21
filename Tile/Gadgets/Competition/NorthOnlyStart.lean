/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.CounterBand
import Tile.Gadgets.Competition.CounterSeedBand

/-!
# A north-only seed and cycle prefix instantiate pinwheel vacancy

Only the north side owns cells. The raw prefix configuration is formed with
the existing runPlacements operation and an explicit tile assignment: the
geometric cycle supplies positions, not a physical placement plan. This file
proves exact support and remaining-route vacancy, not legal attachment or
reachability. The last proof consumes foreign_free_of_pinwheel directly.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.NorthOnlyStart

open Tile.Geometry Tile.ATAM
open Tile.Gadgets.CounterProbe

/-- North owns its inherited seed support and its already placed prefix. -/
def placedNorth (L : Layout.Data) (bIn bOut : ℕ → Bool) (n : ℕ) : Set (Position 3) :=
  (Seed.rawSeed L).support ∪ {q | q ∈ (Frame.placedCycle L 0 bIn bOut).take n}

/-- The three absent sides own no cells. -/
def placed4 (L : Layout.Data) (bIn bOut : ℕ → Bool) (n : ℕ)
    (s : Fin 4) : Set (Position 3) :=
  if s = 0 then placedNorth L bIn bOut n else ∅

/-- Every side's owned set lies in its pre-claim envelope. This containment
needs no span separation or input agreement; those are used for vacancy. -/
theorem placed4_inside (L : Layout.Data) (bIn bOut : ℕ → Bool) (n : ℕ) :
    ∀ s, placed4 L bIn bOut n s ⊆
      Pinwheel.PreClaim L.center s (-2) ((L.span : ℤ) - 2)
        (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro s p hp
  by_cases hs : s = 0
  · subst s
    change p ∈ (Seed.rawSeed L).support ∪
      {q | q ∈ (Frame.placedCycle L 0 bIn bOut).take n} at hp
    apply Or.inl
    rcases hp with hseed | hprefix
    · exact CounterSeedBand.rawSeed_support_subset_band L p hseed
    · simpa only [Geometry.sweepPlane, Nat.cast_zero, mul_zero, sub_zero, add_zero] using
        CounterBand.placedCycle_subset_band L 0 bIn bOut L.one_le_width p
          (List.mem_of_mem_take hprefix)
  · simp only [placed4, if_neg hs, Set.mem_empty_iff_false] at hp

/-- Run the geometric prefix with explicitly supplied tiles. No canonical
inventory membership or enabledness of tileAt is asserted by this definition. -/
noncomputable def state (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) (n : ℕ) :
    RawAssembly 3 (GluePort Inventory.Glue) := by
  classical
  exact (Seed.rawSeed L).runPlacements
    (((Frame.placedCycle L 0 bIn bOut).take n).map
      (fun p => ⟨p, tileAt p⟩))

/-- Raw staged writes add exactly their positions to the previous support.
The tile values are irrelevant to support; overwriting cannot delete a cell. -/
theorem runPositions_support {α : Type*} (cfg : Configuration (Position 3) α)
    (tileAt : Position 3 → α) (positions : List (Position 3)) :
    (cfg.runPlacements (positions.map (fun p => ⟨p, tileAt p⟩))).support =
      cfg.support ∪ {p | p ∈ positions} := by
  classical
  induction positions generalizing cfg with
  | nil => simp
  | cons p ps ih =>
      rw [List.map_cons, Configuration.runPlacements_cons, ih, Configuration.support_place]
      ext q
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_cons]
      tauto

/-- The raw prefix has exactly the north-owned support, not just an upper bound. -/
theorem state_support (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) (n : ℕ) :
    (state L bIn bOut tileAt n).support = placedNorth L bIn bOut n := by
  exact runPositions_support (Seed.rawSeed L) tileAt _

/-- The race-region cover for the raw prefix. In this north-only scenario the
stronger global cover holds, so no geometric condition is needed in the proof. -/
theorem start_cover (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) (n : ℕ) :
    ∀ p ∈ Pinwheel.contestedRegion L.center (-2) ((L.span : ℤ) - 2)
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2),
      state L bIn bOut tileAt n p ≠ none → ∃ s, p ∈ placed4 L bIn bOut n s := by
  intro p _ hp
  refine ⟨0, ?_⟩
  change p ∈ placedNorth L bIn bOut n
  rw [← state_support L bIn bOut tileAt n, Configuration.mem_support]
  exact hp

/-- End-to-end pinwheel instantiation: the remaining cycle suffix is vacant in
the seed plus prefix configuration. The proof uses the real cover, envelope,
and own-route hypotheses; it does not assume the desired vacancy. -/
theorem remaining_route_vacant (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue))
    (hspan : 4 * L.width + 8 ≤ L.span)
    (hbits : ∀ i, i < L.width → bIn i = Seed.bit L i) (n : ℕ) :
    ∀ p ∈ (Frame.placedCycle L 0 bIn bOut).drop n,
      state L bIn bOut tileAt n p = none := by
  intro p hp
  have hsep := (CounterSeedBand.cycle_band_separation_iff L).mpr hspan
  apply Pinwheel.foreign_free_of_pinwheel L.center hsep.1
    (placed4 L bIn bOut n) (placed4_inside L bIn bOut n)
    (state L bIn bOut tileAt n) (start_cover L bIn bOut tileAt n) 0
    (R := {q | q ∈ (Frame.placedCycle L 0 bIn bOut).drop n}) _ _ hp
  · intro q hq
    apply Or.inl
    simpa only [Geometry.sweepPlane, Nat.cast_zero, mul_zero, sub_zero, add_zero] using
      CounterBand.placedCycle_subset_band L 0 bIn bOut L.one_le_width q
        (List.mem_of_mem_drop hq)
  · intro q hq
    exact CounterSeedBand.remaining_route_hown L bIn bOut hbits n q hq

#print axioms placed4_inside
#print axioms runPositions_support
#print axioms state_support
#print axioms start_cover
#print axioms remaining_route_vacant

end Tile.Gadgets.Competition.NorthOnlyStart
