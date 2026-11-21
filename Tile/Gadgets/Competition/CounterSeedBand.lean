/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.Pinwheel
import Tile.Gadgets.Competition.CounterSeedVacancy

/-!
# Canonical seed containment and remaining-route freshness

The seed occupies a smaller box than the row-zero cycle. Containment is
unconditional; separation requires an additional span-versus-width inequality.
For a fixed separated band we also identify its maximal seed sub-family.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.CounterSeedBand

open Tile.Geometry
open Tile.ATAM
open Tile.Gadgets.CounterProbe
open Tile.Gadgets.CounterProbe.Seed
open Tile.Gadgets.Competition

/-- Exact projected bounds of valid seed sites; both transverse extremes occur
at the launch support and sentinel, and both radial levels are occupied. -/
theorem seed_site_bounds (L : Layout.Data) (s : Site) (hs : s.Valid L) :
    -1 ≤ localPos L s 0 ∧ localPos L s 0 ≤ 4 * (L.width : ℤ) ∧
      0 ≤ localPos L s 1 ∧ localPos L s 1 ≤ 1 := by
  have hw := L.one_le_width
  cases s <;> simp only [Site.Valid] at hs <;>
    simp only [localPos, Layout.pt_zero, Layout.pt_one, Geometry.columnBase] <;>
    omega

/-- The frame translation expresses north-band membership by the site's exact
radial and transverse coordinates. No height restriction is introduced. -/
theorem seed_site_mem_band_iff (L : Layout.Data) (s : Site) (lo k w h : ℤ) :
    sitePos L s ∈ Pinwheel.Band L.center 0 lo k w h ↔
      k ≤ (L.span : ℤ) + localPos L s 1 ∧
      (L.span : ℤ) + localPos L s 1 < h ∧
      lo ≤ 4 * (L.width : ℤ) + 3 - localPos L s 0 ∧
      4 * (L.width : ℤ) + 3 - localPos L s 0 < w := by
  have hx : sitePos L s 0 = L.center 0 + localPos L s 0 -
      (4 * (L.width : ℤ) + 3) := by
    simp [sitePos, Frame.frameEmbed, Frame.frameShift, Frame.localFrameBase,
      Layout.Data.center, Layout.inwardPoint, Position.translate,
      Geometry.columnBase, Layout.pt_zero]
    ring
  have hy : sitePos L s 1 = L.center 1 + (L.span : ℤ) + localPos L s 1 := by
    simp [sitePos, Frame.frameEmbed, Frame.frameShift, Frame.localFrameBase,
      Layout.Data.center, Layout.inwardPoint, Position.translate, Layout.pt_one]
  change (∃ a b : ℤ, k ≤ a ∧ a < h ∧ lo ≤ b ∧ b < w ∧
    sitePos L s 0 = L.center 0 + a * (Pinwheel.outward 0).1 +
      b * (Pinwheel.counterclockwise 0).1 ∧
    sitePos L s 1 = L.center 1 + a * (Pinwheel.outward 0).2 +
      b * (Pinwheel.counterclockwise 0).2) ↔ _
  simp only [Pinwheel.outward, Pinwheel.counterclockwise]
  constructor
  · rintro ⟨a, b, ha, hah, hb, hbw, he0, he1⟩
    omega
  · rintro ⟨ha, hah, hb, hbw⟩
    refine ⟨(L.span : ℤ) + localPos L s 1,
      4 * (L.width : ℤ) + 3 - localPos L s 0, ha, hah, hb, hbw, ?_, ?_⟩ <;>
      omega

/-- All seed cells fit the existing row-zero cycle band, without enlargement. -/
theorem rawSeed_support_subset_band (L : Layout.Data) (p : Position 3)
    (hp : ¬ Configuration.Vacant (rawSeed L) p) :
    p ∈ Pinwheel.Band L.center 0 (-2) ((L.span : ℤ) - 2)
      (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  obtain ⟨s, hs, rfl⟩ := (rawSeed_ne_none_iff L p).mp hp
  rw [seed_site_mem_band_iff]
  have := seed_site_bounds L s hs
  omega

/-- The tight seed-only rectangular band. Its width includes the launch tile,
which is one lane beyond the westernmost ordinary bump. -/
theorem rawSeed_support_subset_tight_band (L : Layout.Data) (p : Position 3)
    (hp : ¬ Configuration.Vacant (rawSeed L) p) :
    p ∈ Pinwheel.Band L.center 0 3 (L.span : ℤ)
      (4 * (L.width : ℤ) + 5) ((L.span : ℤ) + 2) := by
  obtain ⟨s, hs, rfl⟩ := (rawSeed_ne_none_iff L p).mp hp
  rw [seed_site_mem_band_iff]
  have := seed_site_bounds L s hs
  omega

/-- The two requested separation hypotheses for the shared cycle/seed band
hold exactly when span is at least four times width plus eight. -/
theorem cycle_band_separation_iff (L : Layout.Data) :
    (4 * (L.width : ℤ) + 6 ≤ (L.span : ℤ) - 2 ∧
      -(-2 : ℤ) + 2 ≤ (L.span : ℤ) - 2) ↔
      4 * L.width + 8 ≤ L.span := by
  have := L.one_le_width
  omega

/-- Any cell with transverse coordinate at least its radius is excluded from
EVERY band satisfying w ≤ k, independently of its other parameters. -/
theorem site_not_mem_separated_band (L : Layout.Data) (s : Site)
    (hbad : (L.span : ℤ) + localPos L s 1 ≤
      4 * (L.width : ℤ) + 3 - localPos L s 0)
    {lo k w h : ℤ} (hwk : w ≤ k) :
    sitePos L s ∉ Pinwheel.Band L.center 0 lo k w h := by
  rw [seed_site_mem_band_iff]
  omega

/-- In a short layout the occupied launch support prevents containment of the
whole seed in any separated band. This is a geometric obstruction, not a
failure of the loose cycle bounding box. -/
theorem start_not_mem_separated_band (L : Layout.Data)
    (hshort : L.span ≤ 4 * L.width + 4)
    {lo k w h : ℤ} (hwk : w ≤ k) :
    sitePos L .start ∉ Pinwheel.Band L.center 0 lo k w h := by
  apply site_not_mem_separated_band L .start _ hwk
  simp only [localPos, Layout.pt_zero, Layout.pt_one]
  omega

/-- The maximal part of the seed in the fixed common radial band with its
transverse upper bound clipped to k. This definition selects actual support. -/
def seedFamily (L : Layout.Data) : Set (Position 3) :=
  {p | ∃ s, s.Valid L ∧ sitePos L s = p ∧
    4 * (L.width : ℤ) + 3 - localPos L s 0 < (L.span : ℤ) - 2}

/-- The selected seed family fits a band with w = k = span - 2. -/
theorem seedFamily_subset_band (L : Layout.Data) :
    seedFamily L ⊆ Pinwheel.Band L.center 0 (-2) ((L.span : ℤ) - 2)
      ((L.span : ℤ) - 2) ((L.span : ℤ) + 2) := by
  rintro p ⟨s, hs, rfl, hb⟩
  rw [seed_site_mem_band_iff]
  have := seed_site_bounds L s hs
  omega

/-- Exact intersection, so no seed cell that fits this fixed band is omitted. -/
theorem seedFamily_eq_inter (L : Layout.Data) :
    seedFamily L = (rawSeed L).support ∩
      Pinwheel.Band L.center 0 (-2) ((L.span : ℤ) - 2)
        ((L.span : ℤ) - 2) ((L.span : ℤ) + 2) := by
  ext p
  constructor
  · rintro hp
    obtain ⟨s, hs, rfl, hb⟩ := hp
    exact ⟨sitePos_mem_support hs, seedFamily_subset_band L ⟨s, hs, rfl, hb⟩⟩
  · rintro ⟨hp, hb⟩
    rw [Configuration.mem_support] at hp
    obtain ⟨s, hs, rfl⟩ := (rawSeed_ne_none_iff L p).mp hp
    exact ⟨s, hs, rfl, ((seed_site_mem_band_iff L s _ _ _ _).mp hb).2.2.2⟩

/-- Correct input bits make the entire cycle disjoint from the actual seed. -/
theorem cycle_zero_disjoint_seed (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (hbits : ∀ i, i < L.width → bIn i = bit L i) :
    ∀ p ∈ Frame.placedCycle L 0 bIn bOut, p ∉ (rawSeed L).support := by
  intro p hp
  rw [Configuration.mem_support]
  exact fun hn => hn (CounterSeedVacancy.vacant_cycle_zero L bIn bOut hbits hp)

/-- Direct hown for foreign_free_of_pinwheel: the remaining suffix avoids both
initial seed support and this side's already placed prefix. No bound on n is
needed; beyond the end the suffix is empty. -/
theorem remaining_route_hown (L : Layout.Data) (bIn bOut : ℕ → Bool)
    (hbits : ∀ i, i < L.width → bIn i = bit L i) (n : ℕ) :
    ∀ p ∈ (Frame.placedCycle L 0 bIn bOut).drop n,
      p ∉ (rawSeed L).support ∪
        {q | q ∈ (Frame.placedCycle L 0 bIn bOut).take n} := by
  intro p hp hown
  rcases hown with hs | ht
  · exact cycle_zero_disjoint_seed L bIn bOut hbits p (List.mem_of_mem_drop hp) hs
  · have hn := Frame.nodup_placedCycle L 0 bIn bOut
    have ha : ((Frame.placedCycle L 0 bIn bOut).take n ++
        (Frame.placedCycle L 0 bIn bOut).drop n).Nodup := by
      simpa only [List.take_append_drop] using hn
    have hd := (List.nodup_append.mp ha).2.2
    exact hd p ht p hp rfl

#print axioms seed_site_bounds
#print axioms seed_site_mem_band_iff
#print axioms rawSeed_support_subset_band
#print axioms rawSeed_support_subset_tight_band
#print axioms cycle_band_separation_iff
#print axioms site_not_mem_separated_band
#print axioms start_not_mem_separated_band
#print axioms seedFamily_subset_band
#print axioms seedFamily_eq_inter
#print axioms cycle_zero_disjoint_seed
#print axioms remaining_route_hown

end Tile.Gadgets.Competition.CounterSeedBand
