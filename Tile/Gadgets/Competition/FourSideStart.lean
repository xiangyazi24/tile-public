/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.CounterBandTransport
import Tile.Gadgets.Competition.NorthPhysicalPlanNodup
import Tile.ATAM.QuarterTurnDynamics
import Tile.Assembly.GridConfiguration

/-!
# Four rotated counter seeds and independent prefixes

The raw start configuration overlays the four genuinely rotated canonical
seeds, including rotation of tile faces, and writes the four geometric
prefixes with an explicit tile assignment. Separation makes the seed overlay
lossless. Exact support and all-side remaining vacancy are proved below;
physical enabledness and a common inventory are separate obligations.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.FourSideStart

open Tile.Geometry Tile.ATAM
open Tile.Gadgets.CounterProbe
open CounterTransport CounterBandTransport NorthPhysicalPlan

/-- The position plan for one side, about the common centre. -/
def sidePlan (c : Position 3) (L : Layout.Data) (side : Tile.Construction.Orientation.Side4) :
    List (Position 3) :=
  (physicalPlan L).map (frameMap c L side)

/-- The support of one transported canonical seed. -/
def sideSeed (c : Position 3) (L : Layout.Data) (side : Tile.Construction.Orientation.Side4) :
    Set (Position 3) :=
  frameMap c L side '' (Seed.rawSeed L).support

/-- The compass adapter identifies no two sides. -/
theorem sideIndex_injective : Function.Injective sideIndex := by
  intro s t h
  cases s <;> cases t <;> simp_all [sideIndex]

/-- Inverse adapter, retaining the actual rotation convention. -/
def sideOfIndex (s : Fin 4) : Tile.Construction.Orientation.Side4 :=
    ![.north, .west, .south, .east] s

@[simp] theorem sideOfIndex_sideIndex (side : Tile.Construction.Orientation.Side4) :
    sideOfIndex (sideIndex side) = side := by cases side <;> rfl

@[simp] theorem sideIndex_sideOfIndex (s : Fin 4) :
    sideIndex (sideOfIndex s) = s := by fin_cases s <;> rfl

/-- Rotation preserves the complete plan's self-avoidance. -/
theorem sidePlan_nodup (c : Position 3) (L : Layout.Data) (h1 : 1 ≤ L.initial)
    (side : Tile.Construction.Orientation.Side4) : (sidePlan c L side).Nodup :=
  nodup_map_frameMap c L side (physicalPlan_nodup L h1)

/-- The entire side plan fits the all-row envelope. -/
theorem sidePlan_subset_preClaim (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4) :
    ∀ p ∈ sidePlan c L side, p ∈ Pinwheel.PreClaim c (sideIndex side) (-2)
      ((L.span : ℤ) - 2 * (L.initial : ℤ))
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (preClaim_frameMap c L side q _ _ _ _).mpr
    (physicalPlan_subset_preClaim L q hq)

/-- The seed itself already fits the tighter row-zero band. -/
theorem sideSeed_subset_band (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4) :
    sideSeed c L side ⊆ Pinwheel.Band c (sideIndex side) (-2)
      ((L.span : ℤ) - 2) (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  rintro p ⟨q, hq, rfl⟩
  exact rawSeed_support_band_frameMap c L side q hq

/-- Widening the radial cut includes the seed in the all-row envelope. -/
theorem sideSeed_subset_preClaim (c : Position 3) (L : Layout.Data)
    (h1 : 1 ≤ L.initial) (side : Tile.Construction.Orientation.Side4) :
    sideSeed c L side ⊆ Pinwheel.PreClaim c (sideIndex side) (-2)
      ((L.span : ℤ) - 2 * (L.initial : ℤ))
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro p hp
  obtain ⟨a, b, ha, hah, hb, hbw, hx, hy⟩ := sideSeed_subset_band c L side hp
  exact Or.inl ⟨a, b, by omega, hah, hb, hbw, hx, hy⟩

/-- Seed and whole plan are a useful common footprint for cross-side queries. -/
def sideFootprint (c : Position 3) (L : Layout.Data) (side : Tile.Construction.Orientation.Side4) :
    Set (Position 3) :=
  sideSeed c L side ∪ {p | p ∈ sidePlan c L side}

/-- The combined footprint stays in its side's envelope. -/
theorem sideFootprint_subset_preClaim (c : Position 3) (L : Layout.Data)
    (h1 : 1 ≤ L.initial) (side : Tile.Construction.Orientation.Side4) :
    sideFootprint c L side ⊆ Pinwheel.PreClaim c (sideIndex side) (-2)
      ((L.span : ℤ) - 2 * (L.initial : ℤ))
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro p hp
  rcases hp with hs | hp
  · exact sideSeed_subset_preClaim c L h1 side hs
  · exact sidePlan_subset_preClaim c L side p hp

/-- This one disjointness theorem includes all four seed/plan pairings. -/
theorem sideFootprint_disjoint (c : Position 3) (L : Layout.Data)
    (h1 : 1 ≤ L.initial) (hpad : 4 * L.width + 2 ≤ L.spatialPadding)
    {s t : Tile.Construction.Orientation.Side4} (hst : s ≠ t) :
    Disjoint (sideFootprint c L s) (sideFootprint c L t) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Pinwheel.preClaim_disjoint c (fun h => hst (sideIndex_injective h))
    ((separation_iff L).mpr hpad).1
    (sideFootprint_subset_preClaim c L h1 s hp)
    (sideFootprint_subset_preClaim c L h1 t hq)

/-- One side's plan avoids its own seed, without a geometric separation premise. -/
theorem sidePlan_avoids_seed (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    {p : Position 3} (hp : p ∈ sidePlan c L side) : p ∉ sideSeed c L side := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rintro ⟨a, ha, he⟩
  have heq := frameMap_injective c L side he
  subst a
  exact ha (plan_seed_vacant L hq)

/-- Actual raw seed transport, rotating tile faces as well as positions. -/
noncomputable def sideSeedConfig (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4) :
    RawAssembly 3 (GluePort Inventory.Glue) :=
  Configuration.translate c
    (rotateRawAssembly side.turn (Configuration.translate (-L.center) (Seed.rawSeed L)))

/-- Translation has the expected exact support image for any tile payload. -/
theorem translate_support_image {α : Type*} (v : Position 3)
    (cfg : Configuration (Position 3) α) :
    (Configuration.translate v cfg).support = (fun p => v + p) '' cfg.support := by
  ext p
  constructor
  · intro hp
    exact ⟨p - v, hp, by abel_nf⟩
  · rintro ⟨q, hq, rfl⟩
    change cfg (v + q - v) ≠ none
    simpa using hq

/-- The rotated raw seed realizes precisely the requested support image. -/
theorem sideSeedConfig_support (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4) :
    (sideSeedConfig c L side).support = sideSeed c L side := by
  rw [sideSeedConfig, translate_support_image, QuarterTurnDynamics.support_rotate,
      translate_support_image,
    Set.image_image, Set.image_image]
  congr 1
  funext p
  simp only [frameMap, neg_add_eq_sub]

/-- A raw left overlay; the two equal first arguments preserve every base value. -/
theorem overlay_support {α : Type*} (a b : Configuration (Position 3) α) :
    (Configuration.baseOverlay a a b).support = a.support ∪ b.support := by
  ext p
  change (match a p with | some _ => a p | none => b p) ≠ none ↔
    a p ≠ none ∨ b p ≠ none
  cases ha : a p <;> simp

/-- Four raw seed copies, using the tree's existing overlay operation.
The separation theorem below ensures that no copy masks another's tile. -/
noncomputable def seedUnion (c : Position 3) (L : Layout.Data) :
    RawAssembly 3 (GluePort Inventory.Glue) :=
  let a := sideSeedConfig c L .north
  let b := sideSeedConfig c L .east
  let d := sideSeedConfig c L .south
  let e := sideSeedConfig c L .west
  Configuration.baseOverlay a a (Configuration.baseOverlay b b
    (Configuration.baseOverlay d d e))

/-- The overlay has exactly the union of all four seed supports. -/
theorem seedUnion_support (c : Position 3) (L : Layout.Data) (p : Position 3) :
    p ∈ (seedUnion c L).support ↔ ∃ side, p ∈ sideSeed c L side := by
  simp only [seedUnion, overlay_support, sideSeedConfig_support, Set.mem_union]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨.north, h⟩
    · exact ⟨.east, h⟩
    · exact ⟨.south, h⟩
    · exact ⟨.west, h⟩
  · rintro ⟨side, h⟩
    cases side <;> tauto

/-- Under separation, the overlay preserves each seed's actual tile values. -/
theorem seedUnion_preserves (c : Position 3) (L : Layout.Data)
    (h1 : 1 ≤ L.initial) (hpad : 4 * L.width + 2 ≤ L.spatialPadding)
    (side : Tile.Construction.Orientation.Side4) {p : Position 3}
        {tile : TileType 3 (GluePort Inventory.Glue)}
    (htile : sideSeedConfig c L side p = some tile) :
    seedUnion c L p = some tile := by
  have hp : p ∈ sideSeed c L side := by
    rw [← sideSeedConfig_support, Configuration.mem_support, htile]
    exact Option.some_ne_none _
  have hn : ∀ t : Tile.Construction.Orientation.Side4, t ≠ side → sideSeedConfig c L t p =
      none := by
    intro t ht
    by_contra hne
    have hp' : p ∈ sideSeed c L t := by
      rw [← sideSeedConfig_support]
      exact hne
    exact (Set.disjoint_left.mp (sideFootprint_disjoint c L h1 hpad ht))
      (Or.inl hp') (Or.inl hp)
  cases side <;> simp_all [seedUnion, Configuration.baseOverlay]

/-- The fixed enumeration only determines the order of raw prefix writes. -/
def sides : List Tile.Construction.Orientation.Side4 := [.north, .east, .south, .west]

@[simp] theorem mem_sides (side : Tile.Construction.Orientation.Side4) : side ∈ sides := by
  cases side <;> simp [sides]

/-- All four independently chosen prefixes, in fixed side order. -/
def prefixPositions (c : Position 3) (L : Layout.Data)
    (n : Tile.Construction.Orientation.Side4 → ℕ) :
    List (Position 3) :=
  sides.flatMap (fun side => (sidePlan c L side).take (n side))

/-- The raw four-side state begins with the actual seed union. -/
noncomputable def fourState (c : Position 3) (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue))
        (n : Tile.Construction.Orientation.Side4 → ℕ) :
    RawAssembly 3 (GluePort Inventory.Glue) := by
  classical
  exact (seedUnion c L).runPlacements
    ((prefixPositions c L n).map (fun p => ⟨p, tileAt p⟩))

/-- Ownership indexed by pinwheel compass coordinates. -/
def placed4 (c : Position 3) (L : Layout.Data) (n : Tile.Construction.Orientation.Side4 → ℕ)
    (s : Fin 4) : Set (Position 3) :=
  sideSeed c L (sideOfIndex s) ∪
    {p | p ∈ (sidePlan c L (sideOfIndex s)).take (n (sideOfIndex s))}

/-- Exact support, before converting the side witness to a compass index. -/
theorem fourState_support_iff (c : Position 3) (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue))
        (n : Tile.Construction.Orientation.Side4 → ℕ)
    (p : Position 3) :
    p ∈ (fourState c L tileAt n).support ↔
      ∃ side, p ∈ sideSeed c L side ∨
        p ∈ (sidePlan c L side).take (n side) := by
  rw [fourState, NorthOnlyStart.runPositions_support]
  simp only [Set.mem_union, seedUnion_support, Set.mem_setOf_eq,
    prefixPositions, List.mem_flatMap, mem_sides, true_and, exists_or]

/-- The state contains exactly the four owned sets, with no additional family. -/
theorem fourState_support (c : Position 3) (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue))
        (n : Tile.Construction.Orientation.Side4 → ℕ) :
    (fourState c L tileAt n).support = ⋃ s, placed4 c L n s := by
  ext p
  rw [fourState_support_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨side, hp⟩
    exact ⟨sideIndex side, by simpa only [placed4, sideOfIndex_sideIndex, Set.mem_union,
                                Set.mem_setOf_eq] using hp⟩
  · rintro ⟨s, hp⟩
    exact ⟨sideOfIndex s, hp⟩

/-- Every side's seed and prefix fit its own all-row pre-claim envelope. -/
theorem placed4_inside (c : Position 3) (L : Layout.Data) (h1 : 1 ≤ L.initial)
    (n : Tile.Construction.Orientation.Side4 → ℕ) :
    ∀ s, placed4 c L n s ⊆ Pinwheel.PreClaim c s (-2)
      ((L.span : ℤ) - 2 * (L.initial : ℤ))
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro s p hp
  have hmem : p ∈ sideFootprint c L (sideOfIndex s) := by
    rcases hp with hs | hp
    · exact Or.inl hs
    · exact Or.inr (List.mem_of_mem_take hp)
  simpa only [sideIndex_sideOfIndex] using
    sideFootprint_subset_preClaim c L h1 (sideOfIndex s) hmem

/-- The exact support provides a concrete cover of the contested region. -/
theorem start_cover (c : Position 3) (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue))
        (n : Tile.Construction.Orientation.Side4 → ℕ) :
    ∀ p ∈ Pinwheel.contestedRegion c (-2)
      ((L.span : ℤ) - 2 * (L.initial : ℤ))
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2),
      fourState c L tileAt n p ≠ none → ∃ s, p ∈ placed4 c L n s := by
  intro p _ hp
  have hm : p ∈ (fourState c L tileAt n).support := hp
  rwa [fourState_support, Set.mem_iUnion] at hm

/-- Every side's remaining route avoids its own seed and prefix. -/
theorem remaining_avoids_own (c : Position 3) (L : Layout.Data)
    (h1 : 1 ≤ L.initial) (n : Tile.Construction.Orientation.Side4 → ℕ)
        (side : Tile.Construction.Orientation.Side4) :
    ∀ p ∈ (sidePlan c L side).drop (n side), p ∉ placed4 c L n (sideIndex side) := by
  intro p hp hown
  simp only [placed4, sideOfIndex_sideIndex] at hown
  rcases hown with hs | hpre
  · exact sidePlan_avoids_seed c L side (List.mem_of_mem_drop hp) hs
  · have hn : ((sidePlan c L side).take (n side) ++
        (sidePlan c L side).drop (n side)).Nodup := by
      simpa only [List.take_append_drop] using sidePlan_nodup c L h1 side
    exact (List.nodup_append.mp hn).2.2 p hpre p hp rfl

/-- All four counters may have independent prefixes: every remaining position
is vacant in the shared raw configuration. The proof consumes pinwheel's
foreign-free theorem with the concrete four-side cover and own-vacancy. -/
theorem remaining_route_vacant_all_sides (c : Position 3) (L : Layout.Data)
    (h1 : 1 ≤ L.initial) (hpad : 4 * L.width + 2 ≤ L.spatialPadding)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue))
        (n : Tile.Construction.Orientation.Side4 → ℕ) :
    ∀ side, ∀ p ∈ (sidePlan c L side).drop (n side), fourState c L tileAt n p = none := by
  intro side p hp
  apply Pinwheel.foreign_free_of_pinwheel c ((separation_iff L).mpr hpad).1
    (placed4 c L n) (placed4_inside c L h1 n)
    (fourState c L tileAt n) (start_cover c L tileAt n) (sideIndex side)
    (R := {q | q ∈ (sidePlan c L side).drop (n side)}) _ _ hp
  · intro q hq
    exact sidePlan_subset_preClaim c L side q (List.mem_of_mem_drop hq)
  · exact remaining_avoids_own c L h1 n side

#print axioms sideIndex_injective
#print axioms sidePlan_nodup
#print axioms sidePlan_subset_preClaim
#print axioms sideSeed_subset_band
#print axioms sideFootprint_disjoint
#print axioms sidePlan_avoids_seed
#print axioms sideSeedConfig_support
#print axioms seedUnion_support
#print axioms seedUnion_preserves
#print axioms fourState_support
#print axioms placed4_inside
#print axioms start_cover
#print axioms remaining_route_vacant_all_sides

end Tile.Gadgets.Competition.FourSideStart
