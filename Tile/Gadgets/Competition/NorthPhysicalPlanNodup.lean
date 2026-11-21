/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.NorthPhysicalPlan

set_option autoImplicit false

namespace Tile.Gadgets.Competition.NorthPhysicalPlan

open Tile.Geometry Tile.ATAM
open Tile.Gadgets.CounterProbe
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence
open Tile.Gadgets.CounterProbe.GeneratedRow
open Tile.Gadgets.CounterProbe.EowRoute
open Tile.Gadgets.CounterProbe.EowContact
open Tile.Gadgets.CounterProbe.EowComposition

/-- Removing the exit hub leaves the head wholly beyond the ordinary columns. -/
theorem headTail_x_lower (width r : ℕ) {p : Position 3}
    (hp : p ∈ (eowHead width r).tail) : columnBase width ≤ p 0 := by
  change p ∈ (eowHeadOffsets.map (placeOffset width r)).tail at hp
  rw [← List.map_tail] at hp
  obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := List.mem_map.mp hp
  simp only [eowHeadOffsets, List.tail_cons, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_zero]
  omega

/-- Phase decomposition of the continuation; only the head loses a cell. -/
theorem route_tail_phases (width r : ℕ) :
    (eowRoute width r).tail =
      (eowHead width r).tail ++ eowRail width r ++ eowTailBlock r := by
  simp only [eowRoute, eowHead, eowHeadOffsets, List.map_cons,
    List.cons_append, List.tail_cons]

/-- Any earlier body misses a later EOW continuation: the head is outside its
lane window; the rail and arrival are below its entire plane window. -/
theorem body_ne_later_route (width r s i : ℕ) (bI bO : Bool) (k : Fin 26)
    (hi : i < width) (hrs : r < s) {p : Position 3}
    (hp : p ∈ (eowRoute width s).tail) : columnCell i r bI bO k ≠ p := by
  intro heq
  have hx := columnPath_x_bounds i r bI bO (columnCell_mem i r bI bO k)
  have hy := columnPath_y_bounds i r bI bO (columnCell_mem i r bI bO k)
  rw [heq] at hx hy
  rw [route_tail_phases] at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hh | hr
    · have hl := headTail_x_lower width s hh
      simp only [columnBase] at hx hl
      omega
    · have hl := (rail_plane _ _ _ hr).1
      simp only [sweepPlane] at hy hl
      omega
  · obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := List.mem_map.mp hp
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht
    simp only [placeOffset, Layout.pt_one, sweepPlane] at hy
    omega

/-- Two distinct counter cycles can share only the later launch hub. -/
theorem cycle_intersection_hub (L : Layout.Data) {r s : ℕ} (hrs : r < s)
    {p : Position 3} (hp : p ∈ Frame.placedCounterCycle L r)
    (hq : p ∈ Frame.placedCounterCycle L s) :
    r + 1 = s ∧ p = Frame.frameEmbed L (armCell 0 s) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  obtain ⟨b, hb, hab⟩ := List.mem_map.mp hq
  have heq := Frame.frameEmbed_injective L hab
  subst b
  rcases (mem_rowCycle_iff L.width r _ _).mp ha with ha | ha
  · rcases (mem_rowCycle_iff L.width s _ _).mp hb with hb | hb
    · exfalso
      by_cases hs : s = r + 1
      · subst s
        obtain ⟨i, hi, k, rfl⟩ := (mem_generatedRow_iff r _ _ L.width a).mp ha
        obtain ⟨j, hj, l, h⟩ := (mem_generatedRow_iff (r+1) _ _ L.width _).mp hb
        exact generatedRow_disjoint_next r _ _ _ _ (fun _ => rfl) i j k l h.symm
      · have hy := generatedRow_y_bounds r _ _ L.width ha
        have hz := generatedRow_y_bounds s _ _ L.width hb
        simp only [sweepPlane] at hy hz
        omega
    · exfalso
      obtain ⟨i, hi, k, rfl⟩ := (mem_generatedRow_iff r _ _ L.width a).mp ha
      exact body_ne_later_route L.width r s i _ _ k hi hrs hb rfl
  · rcases (mem_rowCycle_iff L.width s _ _).mp hb with hb | hb
    · have hs : s = r + 1 := by
        have hy := EowContact.eowRoute_y_bounds (List.mem_of_mem_tail ha)
        have hz := generatedRow_y_bounds s _ _ L.width hb
        simp only [sweepPlane] at hy hz
        omega
      subst s
      obtain ⟨i, hi, k, rfl⟩ := (mem_generatedRow_iff (r+1) _ _ L.width a).mp hb
      obtain ⟨t, ht1, ht2, he⟩ := (mem_tail_eowRoute_iff L.width r _).mp ha
      have hh := (route_nextRow_eq_iff L.one_le_width ht2 hi _ _ k).mp he.symm
      have hi0 := hh.2.1
      have hk0 : k = 0 := Fin.ext hh.2.2
      subst i
      subst k
      exact ⟨rfl, congrArg (Frame.frameEmbed L) (columnCell_zero _ _ _ _)⟩
    · exfalso
      by_cases hs : s = r + 1
      · subst s
        exact EowContact.eowRoute_disjoint_succ L.one_le_width
          (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) rfl
      · exact EowContact.eowRoute_disjoint_of_row_gap (by omega)
          (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) rfl

/-- Every cycle through the final decrement stays above the zero-result suffix. -/
theorem cycle_depth_le (L : Layout.Data) {r : ℕ} (hr : r < L.initial)
    {p : Position 3} (hp : p ∈ Frame.placedCounterCycle L r) :
    Layout.inwardDepth L.anchor p ≤ 2 * (L.initial : ℤ) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [Frame.inwardDepth_frameEmbed]
  rcases (mem_rowCycle_iff L.width r _ _).mp hq with hb | he
  · have hy := generatedRow_y_bounds r _ _ L.width hb
    simp only [sweepPlane] at hy
    omega
  · have hy := EowContact.eowRoute_y_bounds (List.mem_of_mem_tail he)
    simp only [sweepPlane] at hy
    omega

/-- The terminal suffix is disjoint from every executed full-cycle geometry. -/
theorem cycle_zeroSuffix_disjoint (L : Layout.Data) {r : ℕ} (hr : r < L.initial) :
    (Frame.placedCounterCycle L r).Disjoint (Frame.zeroSuffix L) := by
  intro p hp hz
  have h1 := cycle_depth_le L hr hp
  have h2 := Frame.zeroSuffix_depth_ge L hz
  omega

/-- Positive prefix indices belong to the ordinary EOW continuation. -/
theorem prefixTail_subset_routeTail (L : Layout.Data) (r : ℕ) :
    ∀ p ∈ (Frame.routePrefix L r).tail,
      p ∈ ((eowRoute L.width r).tail.map (Frame.frameEmbed L)) := by
  intro p hp
  change p ∈ (([0,1,2,3,4,5,6,7,8] : List ℕ).map
    (fun j => Frame.frameEmbed L (routeCell L.width r j))).tail at hp
  rw [← List.map_tail] at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  have hjb : 1 ≤ j ∧ j < 9 := by simp at hj; omega
  exact List.mem_map.mpr ⟨_, (mem_tail_eowRoute_iff L.width r _).mpr
    ⟨j, hjb.1, Frame.route_index_lt L hjb.2, rfl⟩, rfl⟩

/-- An endpoint-bearing physical piece is self-avoiding. -/
theorem piece_nodup (L : Layout.Data) {r : ℕ} (hr : r < L.initial) :
    (physicalRowPiece L r).Nodup := by
  unfold physicalRowPiece
  split_ifs with ho
  · exact Frame.nodup_placedCycle L r _ _
  · have hfinal : r + 1 = L.initial := by omega
    have htail : (Frame.zeroBranch L r).tail =
        (Frame.routePrefix L r).tail ++ Frame.zeroSuffix L := by
      simp only [Frame.zeroBranch, Frame.routePrefix, List.map_cons,
        List.cons_append, List.tail_cons]
    rw [htail, ← List.append_assoc, List.nodup_append]
    have hcycle := Frame.nodup_placedCycle L r
      (counterRowIn L.width L.initial r) (counterRowOut L.width L.initial r)
    rw [Frame.placedCycle, rowCycle, List.map_append] at hcycle
    change ((Frame.placedRow L r _ _) ++
      (eowRoute L.width r).tail.map (Frame.frameEmbed L)).Nodup at hcycle
    have hc := List.nodup_append.mp hcycle
    refine ⟨List.nodup_append.mpr ⟨hc.1,
      (Frame.nodup_routePrefix L r).sublist (List.tail_sublist _), ?_⟩,
      Frame.nodup_zeroSuffix L, ?_⟩
    · intro a ha b hb hab
      exact hc.2.2 a ha b (prefixTail_subset_routeTail L r b hb) hab
    · intro a ha b hb hab
      apply cycle_zeroSuffix_disjoint L hr (a := a) ?_ (hab.symm ▸ hb)
      rcases List.mem_append.mp ha with ha | ha
      · change a ∈ Frame.placedCycle L r _ _
        rw [Frame.placedCycle, rowCycle, List.map_append]
        change a ∈ (Frame.placedRow L r _ _) ++
          (eowRoute L.width r).tail.map (Frame.frameEmbed L)
        exact List.mem_append_left _ ha
      · exact routePrefix_subset_cycle L r a (List.mem_of_mem_tail ha)

/-- Uniform description of the first-row/continuation convention. -/
theorem segment_eq_piece_tail (L : Layout.Data) (r : ℕ) :
    physicalRowSegment L r =
      if r = 0 then physicalRowPiece L r else (physicalRowPiece L r).tail := by
  unfold physicalRowSegment
  split_ifs with hz ho
  · rfl
  · simp only [physicalRowPiece, if_pos ho, Frame.placedCounterCycle,
      Frame.placedCycleTail, rowCycleTail, Frame.placedCycle, List.map_tail]
  · rfl

/-- Omitting a head cannot introduce new positions. -/
theorem segment_subset_piece (L : Layout.Data) (r : ℕ) :
    ∀ p ∈ physicalRowSegment L r, p ∈ physicalRowPiece L r := by
  rw [segment_eq_piece_tail]
  split_ifs
  · exact fun _ hp => hp
  · exact fun _ hp => List.mem_of_mem_tail hp

/-- Every endpoint-bearing piece starts at its row's least significant hub. -/
theorem piece_head (L : Layout.Data) (r : ℕ) :
    (physicalRowPiece L r).head? = some (Frame.frameEmbed L (armCell 0 r)) := by
  obtain ⟨m, hm⟩ : ∃ m, L.width = m + 1 :=
    ⟨L.width - 1, by have := L.one_le_width; omega⟩
  unfold physicalRowPiece
  split_ifs
  · exact Frame.head?_placedCycle L r _ _ hm
  · rw [List.head?_append, Frame.head?_placedRow L r _ _ hm]
    rfl

/-- Every row contribution is self-avoiding. -/
theorem segment_nodup (L : Layout.Data) {r : ℕ} (hr : r < L.initial) :
    (physicalRowSegment L r).Nodup := by
  rw [segment_eq_piece_tail]
  split_ifs
  · exact piece_nodup L hr
  · exact (piece_nodup L hr).sublist (List.tail_sublist _)

/-- A later contribution removes precisely the already occupied launch hub. -/
theorem segment_omits_hub (L : Layout.Data) {r : ℕ}
    (hr : r < L.initial) (hz : r ≠ 0) :
    Frame.frameEmbed L (armCell 0 r) ∉ physicalRowSegment L r := by
  rw [segment_eq_piece_tail, if_neg hz]
  have hh := piece_head L r
  have hn := piece_nodup L hr
  cases he : physicalRowPiece L r with
  | nil => simp
  | cons a as =>
    simp only [he, List.head?_cons, Option.some.injEq] at hh
    simp only [he, List.nodup_cons] at hn
    simpa only [List.tail_cons, ← hh] using hn.1

/-- Different row contributions have no common cell. -/
theorem segment_disjoint (L : Layout.Data) {r s : ℕ}
    (hrs : r < s) (hs : s < L.initial) :
    (physicalRowSegment L r).Disjoint (physicalRowSegment L s) := by
  intro p hp hq
  have ho : r + 1 < L.initial := by omega
  have hp' := segment_subset_piece L r p hp
  simp only [physicalRowPiece, if_pos ho] at hp'
  rcases segment_mem_cycle_or_zeroSuffix L s p hq with hc | hz
  · have hh := (cycle_intersection_hub L hrs hp' hc).2
    exact segment_omits_hub L hs (by omega) (hh ▸ hq)
  · exact cycle_zeroSuffix_disjoint L (by omega) hp' hz

/-- The complete positive-initial plan places no position twice. -/
theorem physicalPlan_nodup (L : Layout.Data) (_h1 : 1 ≤ L.initial) :
    (physicalPlan L).Nodup := by
  have hall : ∀ m : ℕ, m ≤ L.initial →
      ((List.range m).flatMap (physicalRowSegment L)).Nodup := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      apply List.nodup_append.mpr
      refine ⟨ih (by omega), segment_nodup L (by omega), ?_⟩
      intro a ha b hb hab
      obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
      exact segment_disjoint L (List.mem_range.mp hr) (by omega) ha (hab.symm ▸ hb)
  exact hall L.initial (le_refl _)

/-- Row zero reads the seed's actual bits; all later geometry is strictly inward. -/
theorem plan_seed_vacant (L : Layout.Data) {p : Position 3}
    (hp : p ∈ physicalPlan L) : Configuration.Vacant (Seed.rawSeed L) p := by
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.mp hp
  rcases segment_mem_cycle_or_zeroSuffix L r p hp with hc | hz
  · by_cases hr0 : r = 0
    · subst r
      apply CounterSeedVacancy.vacant_cycle_zero L _ _ _ hc
      intro i _
      simp only [counterRowIn, Seed.bit, Seed.word_eq_rowWord]
    · apply Seed.vacant_of_inwardDepth_pos
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      rw [Frame.inwardDepth_frameEmbed]
      rcases (mem_rowCycle_iff L.width r _ _).mp hq with hb | he
      · have hy := generatedRow_y_bounds r _ _ L.width hb
        simp only [sweepPlane] at hy
        omega
      · have hy := EowContact.eowRoute_y_bounds (List.mem_of_mem_tail he)
        simp only [sweepPlane] at hy
        omega
  · apply Seed.vacant_of_inwardDepth_pos
    have hh := Frame.zeroSuffix_depth_ge L hz
    omega

/-- The north side owns the inherited seed and the complete-plan prefix. -/
def physicalPlacedNorth (L : Layout.Data) (n : ℕ) : Set (Position 3) :=
  (Seed.rawSeed L).support ∪ {q | q ∈ (physicalPlan L).take n}

/-- Three sides are absent in this north-only instantiation. -/
def physicalPlaced4 (L : Layout.Data) (n : ℕ) (s : Fin 4) : Set (Position 3) :=
  if s = 0 then physicalPlacedNorth L n else ∅

/-- Raw writes with an explicit tile assignment; enabledness is a separate gate. -/
noncomputable def physicalState (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) (n : ℕ) :
    RawAssembly 3 (GluePort Inventory.Glue) := by
  classical
  exact (Seed.rawSeed L).runPlacements
    (((physicalPlan L).take n).map (fun p => ⟨p, tileAt p⟩))

/-- Exact support of the raw prefix state. -/
theorem physicalState_support (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) (n : ℕ) :
    (physicalState L tileAt n).support = physicalPlacedNorth L n :=
  NorthOnlyStart.runPositions_support (Seed.rawSeed L) tileAt _

/-- Seed and prefix both fit the all-row pre-claim envelope. -/
theorem physicalPlaced4_inside (L : Layout.Data) (n : ℕ) :
    ∀ s, physicalPlaced4 L n s ⊆
      Pinwheel.PreClaim L.center s (-2)
        ((L.span : ℤ) - 2 * (L.initial : ℤ))
        (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro s p hp
  by_cases hs : s = 0
  · subst s
    change p ∈ (Seed.rawSeed L).support ∪ {q | q ∈ (physicalPlan L).take n} at hp
    rcases hp with hseed | hprefix
    · apply Or.inl
      obtain ⟨site, hsite, rfl⟩ := (Seed.rawSeed_ne_none_iff L p).mp hseed
      rw [CounterSeedBand.seed_site_mem_band_iff]
      have hh := CounterSeedBand.seed_site_bounds L site hsite
      omega
    · exact physicalPlan_subset_preClaim L p (List.mem_of_mem_take hprefix)
  · simp only [physicalPlaced4, if_neg hs, Set.mem_empty_iff_false] at hp

/-- Exact support gives the contested-region cover, even globally. -/
theorem physicalStart_cover (L : Layout.Data)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue)) (n : ℕ) :
    ∀ p ∈ Pinwheel.contestedRegion L.center (-2)
      ((L.span : ℤ) - 2 * (L.initial : ℤ))
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2),
      physicalState L tileAt n p ≠ none → ∃ s, p ∈ physicalPlaced4 L n s := by
  intro p _ hp
  refine ⟨0, ?_⟩
  change p ∈ physicalPlacedNorth L n
  rw [← physicalState_support L tileAt n, Configuration.mem_support]
  exact hp

/-- End-to-end pinwheel vacancy for the entire continuation-based plan. No
physical attachment or producibility of the raw writes is assumed or concluded. -/
theorem physicalPlan_remaining_vacant (L : Layout.Data) (h1 : 1 ≤ L.initial)
    (tileAt : Position 3 → TileType 3 (GluePort Inventory.Glue))
    (hpad : 4 * L.width + 2 ≤ L.spatialPadding) (n : ℕ) :
    ∀ p ∈ (physicalPlan L).drop n, physicalState L tileAt n p = none := by
  intro p hp
  have hsep := (separation_iff L).mpr hpad
  apply Pinwheel.foreign_free_of_pinwheel L.center hsep.1
    (physicalPlaced4 L n) (physicalPlaced4_inside L n)
    (physicalState L tileAt n) (physicalStart_cover L tileAt n) 0
    (R := {q | q ∈ (physicalPlan L).drop n}) _ _ hp
  · intro q hq
    exact physicalPlan_subset_preClaim L q (List.mem_of_mem_drop hq)
  · intro q hq hown
    change q ∈ (Seed.rawSeed L).support ∪ {q | q ∈ (physicalPlan L).take n} at hown
    rcases hown with hseed | hprefix
    · exact hseed (plan_seed_vacant L (List.mem_of_mem_drop hq))
    · have hn : ((physicalPlan L).take n ++ (physicalPlan L).drop n).Nodup := by
        simpa only [List.take_append_drop] using physicalPlan_nodup L h1
      exact (List.nodup_append.mp hn).2.2 q hprefix q hq rfl

#print axioms headTail_x_lower
#print axioms route_tail_phases
#print axioms body_ne_later_route
#print axioms cycle_intersection_hub
#print axioms cycle_depth_le
#print axioms cycle_zeroSuffix_disjoint
#print axioms prefixTail_subset_routeTail
#print axioms piece_nodup
#print axioms physicalPlan_nodup
#print axioms plan_seed_vacant
#print axioms physicalState_support
#print axioms physicalPlaced4_inside
#print axioms physicalStart_cover
#print axioms physicalPlan_remaining_vacant

end Tile.Gadgets.Competition.NorthPhysicalPlan
