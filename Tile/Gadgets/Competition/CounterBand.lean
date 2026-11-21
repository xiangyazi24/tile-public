/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.Pinwheel
import Tile.Gadgets.Primitives.CounterProbe.Frame

/-!
# The north-frame bounding box of the counter cycle

This module records the coordinate facts that the implemented counter cycle
actually satisfies.  The local cycle has x-range `[-2, 4 * width + 5]`,
y-range `[sweepPlane r - 2, sweepPlane r + 1]`, and micro-height range
`[-3, 5]`.

The extra x overhang is material.  `Frame.frameEmbed` places the local frame
base at `columnBase width + 3`, so after placement the cycle's x-coordinate
relative to `L.center` ranges from `-4 * width - 5` through `2`.  The body
supplies a point on the negative side, while the end-of-word head's phase `37`
supplies a point two units on the positive side.  Consequently the full
implemented cycle is not contained in either one-sided north `Band` or its
mirrored clockwise version, for any band parameters.

This is a source-level geometry result, not a silent handedness correction.
The generalized pinwheel envelope below supplies the needed two-sided
overhang: the north band uses transverse offsets `[-2, 4 * width + 6)`.
The body and route remain independently usable through the coordinate bounds
and the existing `Nodup`/`IsChain` lemmas.
-/

set_option autoImplicit false

namespace Tile
namespace Gadgets
namespace Competition
namespace CounterBand

open Tile.Geometry
open Tile.Gadgets.Competition.Pinwheel
open Tile.Gadgets.CounterProbe
open Tile.Gadgets.CounterProbe.EowComposition
open Tile.Gadgets.CounterProbe.EowContact
open Tile.Gadgets.CounterProbe.EowRoute
open Tile.Gadgets.CounterProbe.Frame
open Tile.Gadgets.CounterProbe.GeneratedRow
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence
open Tile.Gadgets.CounterProbe.Layout

/-! ## Local route windows -/

private theorem eowHead_coord0_bounds {width r : ℕ}
    {p : Position 3} (hp : p ∈ eowHead width r) :
    columnBase width - 1 ≤ p 0 ∧ p 0 ≤ columnBase width + 5 := by
  simp only [eowHead, List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  obtain ⟨a, b, c⟩ := t
  simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at ht
  simp only [placeOffset, Layout.pt_zero]
  omega

private theorem eowRoute_coord0_bounds {width r : ℕ}
    {p : Position 3} (hp : p ∈ eowRoute width r) :
    -2 ≤ p 0 ∧ p 0 ≤ columnBase width + 5 := by
  simp only [eowRoute, List.mem_append] at hp
  rcases hp with (hh | hr) | ht
  · have hhead := eowHead_coord0_bounds hh
    simp only [columnBase] at hhead ⊢
    omega
  · have hrail := rail_x_bounds (columnBase width + 4)
      (sweepPlane r - 2) (4 * width + 7) (by simpa [eowRail] using hr)
    simp only [columnBase] at hrail ⊢
    omega
  · simp only [eowTailBlock, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    obtain ⟨a, b, c⟩ := t
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht
    simp only [placeOffset, Layout.pt_zero, columnBase]
    omega

private theorem eowRoute_coord2_bounds {width r : ℕ}
    {p : Position 3} (hp : p ∈ eowRoute width r) :
    -2 ≤ p 2 ∧ p 2 ≤ 5 := by
  simp only [eowRoute, List.mem_append] at hp
  rcases hp with (hh | hr) | ht
  · simp only [eowHead, List.mem_map] at hh
    obtain ⟨t, ht, rfl⟩ := hh
    obtain ⟨a, b, c⟩ := t
    simp only [eowHeadOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht
    simp only [placeOffset, Layout.pt_two]
    omega
  · have hrail := rail_plane (columnBase width + 4) (sweepPlane r - 2)
      (4 * width + 7) (by simpa [eowRail] using hr)
    omega
  · simp only [eowTailBlock, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    obtain ⟨a, b, c⟩ := t
    simp only [eowTailOffsets, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht
    simp only [placeOffset, Layout.pt_two]
    omega

/-! ## The requested local bounding-box theorems -/

/-- Every cell of a generated cycle has local x-coordinate between the west
overhang of the return rail and the east overhang of the end-of-word head. -/
theorem rowCycle_coord0_bounds (width r : ℕ) (bIn bOut : ℕ → Bool)
    {p : Position 3} (hp : p ∈ rowCycle width r bIn bOut) :
    -2 ≤ p 0 ∧ p 0 ≤ 4 * (width : ℤ) + 5 := by
  rcases (mem_rowCycle_iff width r bIn bOut).mp hp with hb | ht
  · obtain ⟨i, hi, k, rfl⟩ :=
      (mem_generatedRow_iff r bIn bOut width _).mp hb
    have hlow := (columnCell_x_window i r (bIn i) (bOut i) k).1
    have hupp := columnCell_x_upper hi r (bIn i) (bOut i) k
    simp only [columnBase] at hlow hupp ⊢
    omega
  · exact eowRoute_coord0_bounds (mem_eowRoute_of_mem_tail ht)

/-- Every cell of a generated cycle lies in the four implemented y-planes of
its body/return route: the row's two body planes and the one outward head plane. -/
theorem rowCycle_coord1_bounds (width r : ℕ) (bIn bOut : ℕ → Bool)
    {p : Position 3} (hp : p ∈ rowCycle width r bIn bOut) :
    sweepPlane r - 2 ≤ p 1 ∧ p 1 ≤ sweepPlane r + 1 := by
  rcases (mem_rowCycle_iff width r bIn bOut).mp hp with hb | ht
  · have hy := generatedRow_y_bounds r bIn bOut width hb
    exact ⟨hy.1, by omega⟩
  · exact eowRoute_y_bounds (mem_eowRoute_of_mem_tail ht)

/-- Every cell of a generated cycle has the exact uniform micro-height window
`[-3, 5]`: body cells contribute `[-3,3]`, and the route contributes `[-2,5]`. -/
theorem placedCycle_third_coord_bounds (width r : ℕ) (bIn bOut : ℕ → Bool)
    {p : Position 3} (hp : p ∈ rowCycle width r bIn bOut) :
    -3 ≤ p 2 ∧ p 2 ≤ 5 := by
  rcases (mem_rowCycle_iff width r bIn bOut).mp hp with hb | ht
  · obtain ⟨i, hi, k, rfl⟩ :=
      (mem_generatedRow_iff r bIn bOut width _).mp hb
    have hz := columnCell_z_window i r (bIn i) (bOut i) k
    exact ⟨hz.1, by omega⟩
  · have hroute := eowRoute_coord2_bounds (mem_eowRoute_of_mem_tail ht)
    omega

/-! ## Placement into the supplied frame -/

private theorem frameEmbed_coord0 (L : Layout.Data) (p : Position 3) :
    frameEmbed L p 0 =
      L.center 0 + p 0 - (4 * (L.width : ℤ) + 3) := by
  have hcenter : L.center 0 = L.anchor 0 := by
    simp [Layout.Data.center, Layout.inwardPoint, Position.translate,
      Layout.pt_zero]
  rw [frameEmbed, frameShift, Position.translate_apply]
  simp only [localFrameBase, Layout.pt_zero, columnBase, Pi.sub_apply]
  rw [hcenter]
  ring

private theorem frameEmbed_coord1 (L : Layout.Data) (p : Position 3) :
    frameEmbed L p 1 =
      L.center 1 + (L.span : ℤ) + p 1 := by
  have hcenter : L.center 1 = L.anchor 1 - (L.span : ℤ) := by
    simp [Layout.Data.center, Layout.inwardPoint, Position.translate,
      Layout.pt_one]
    ring
  rw [frameEmbed, frameShift, Position.translate_apply]
  simp only [localFrameBase, Layout.pt_one, Pi.sub_apply]
  rw [hcenter]
  ring

private theorem placedCycle_contains_west (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) :
    ∃ p, p ∈ placedCycle L r bIn bOut ∧
      p 0 = L.center 0 - (4 * (L.width : ℤ) + 3) := by
  have hw := L.one_le_width
  let k : Fin 26 := ⟨0, by simp⟩
  have hcell : armCell 0 r ∈ generatedRow r bIn bOut L.width := by
    rw [← columnCell_zero 0 r (bIn 0) (bOut 0)]
    exact columnCell_mem_generatedRow (r := r) (bIn := bIn) (bOut := bOut)
      (width := L.width) (i := 0) (by omega) k
  have hrow : armCell 0 r ∈ rowCycle L.width r bIn bOut := by
    exact (mem_rowCycle_iff L.width r bIn bOut).mpr (Or.inl hcell)
  refine ⟨frameEmbed L (armCell 0 r), ?_, ?_⟩
  · rw [placedCycle]
    exact List.mem_map.mpr ⟨armCell 0 r, hrow, rfl⟩
  · rw [frameEmbed_coord0]
    simp [armCell, columnBase]

private theorem placedCycle_contains_east (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) :
    ∃ p, p ∈ placedCycle L r bIn bOut ∧ p 0 = L.center 0 + 2 := by
  have hw := L.one_le_width
  have h37 : 37 < 38 := by omega
  let k : Fin 38 := ⟨37, h37⟩
  have htail : headCell L.width r k ∈ (eowRoute L.width r).tail := by
    apply (mem_tail_eowRoute_iff L.width r (headCell L.width r k)).mpr
    refine ⟨37, by omega, by omega, ?_⟩
    exact (routeCell_head L.width r h37).symm
  have hrow : headCell L.width r k ∈ rowCycle L.width r bIn bOut := by
    exact (mem_rowCycle_iff L.width r bIn bOut).mpr (Or.inr htail)
  refine ⟨frameEmbed L (headCell L.width r k), ?_, ?_⟩
  · rw [placedCycle]
    exact List.mem_map.mpr ⟨headCell L.width r k, hrow, rfl⟩
  · rw [frameEmbed_coord0]
    simp [k, headCell, headOffset, eowHeadOffsets,
      placeOffset, columnBase]
    ring

/-! ## Handedness and the failed one-sided containment -/

/-- The clockwise mirror of `Pinwheel.Band`.  It is included to make the
handedness check explicit rather than changing a sign inside `Band`. -/
def BandCW (centre : Position 3) (s : Fin 4) (k w h : ℤ) : Set (Position 3) :=
  {p | ∃ a b : ℤ, k ≤ a ∧ a < h ∧ 0 ≤ b ∧ b < w ∧
        p 0 = centre 0 + a * (outward s).1 - b * (counterclockwise s).1 ∧
        p 1 = centre 1 + a * (outward s).2 - b * (counterclockwise s).2}

/-- The east overhang at head phase `37` rules out containment in the
counterclockwise north band, independently of all band parameters. -/
theorem placedCycle_not_subset_band (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) (k w h : ℤ) :
    ¬ (∀ p ∈ placedCycle L r bIn bOut,
      p ∈ Pinwheel.Band L.center 0 0 k w h) := by
  intro hsubset
  obtain ⟨p, hp, hpx⟩ := placedCycle_contains_east L r bIn bOut
  have hband := hsubset p hp
  change ∃ a b : ℤ, k ≤ a ∧ a < h ∧ 0 ≤ b ∧ b < w ∧
    p 0 = L.center 0 + a * (outward 0).1 + b * (counterclockwise 0).1 ∧
    p 1 = L.center 1 + a * (outward 0).2 + b * (counterclockwise 0).2 at hband
  rcases hband with ⟨a, b, hka, hah, hb0, hbw, hx, hy⟩
  simp only [outward, counterclockwise] at hx hy
  rw [hpx] at hx
  omega

/-- The west body cell rules out containment in the clockwise mirror as well:
the implemented cycle straddles the local frame axis rather than having one
uniform handedness. -/
theorem placedCycle_not_subset_bandCW (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) (k w h : ℤ) :
    ¬ (∀ p ∈ placedCycle L r bIn bOut,
      p ∈ BandCW L.center 0 k w h) := by
  intro hsubset
  obtain ⟨p, hp, hpx⟩ := placedCycle_contains_west L r bIn bOut
  have hband := hsubset p hp
  change ∃ a b : ℤ, k ≤ a ∧ a < h ∧ 0 ≤ b ∧ b < w ∧
    p 0 = L.center 0 + a * (outward 0).1 - b * (counterclockwise 0).1 ∧
    p 1 = L.center 1 + a * (outward 0).2 - b * (counterclockwise 0).2 at hband
  rcases hband with ⟨a, b, hka, hah, hb0, hbw, hx, hy⟩
  simp only [outward, counterclockwise] at hx hy
  rw [hpx] at hx
  omega

/-! ## Generalized containment -/

/-- The complete placed counter cycle fits in the north pinwheel band once its
transverse interval is allowed to overhang the axis by two cells.  The radial
interval is derived directly from `rowCycle_coord1_bounds` and the frame
translation: it is `[span + sweepPlane r - 2, span + sweepPlane r + 2)`.
-/
theorem placedCycle_subset_band (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) (hw : 1 ≤ L.width) :
    ∀ p ∈ placedCycle L r bIn bOut,
      p ∈ Pinwheel.Band L.center 0 (-2)
        ((L.span : ℤ) + sweepPlane r - 2)
        ((4 : ℤ) * (L.width : ℤ) + 6)
        ((L.span : ℤ) + sweepPlane r + 2) := by
  intro p hp
  have hwidth : 1 ≤ L.width := hw
  rcases List.mem_map.mp (by simpa [placedCycle] using hp) with ⟨q, hq, rfl⟩
  have hx := rowCycle_coord0_bounds L.width r bIn bOut hq
  have hy := rowCycle_coord1_bounds L.width r bIn bOut hq
  change ∃ a b : ℤ,
    (L.span : ℤ) + sweepPlane r - 2 ≤ a ∧
      a < (L.span : ℤ) + sweepPlane r + 2 ∧
      (-2 : ℤ) ≤ b ∧
      b < (4 : ℤ) * (L.width : ℤ) + 6 ∧
      (frameEmbed L q) 0 =
        L.center 0 + a * (outward 0).1 + b * (counterclockwise 0).1 ∧
      (frameEmbed L q) 1 =
        L.center 1 + a * (outward 0).2 + b * (counterclockwise 0).2
  refine ⟨(L.span : ℤ) + q 1,
    (4 : ℤ) * (L.width : ℤ) + 3 - q 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · simp only [outward, counterclockwise]
    rw [frameEmbed_coord0]
    ring
  · simp only [outward, counterclockwise]
    rw [frameEmbed_coord1]
    ring

end CounterBand
end Competition
end Gadgets
end Tile

namespace Tile.Gadgets.Competition.CounterBand
#check rowCycle_coord0_bounds
#check placedCycle_not_subset_band
#check placedCycle_not_subset_bandCW
#check placedCycle_subset_band

#print axioms frameEmbed_coord1
#print axioms rowCycle_coord0_bounds
#print axioms rowCycle_coord1_bounds
#print axioms placedCycle_third_coord_bounds
#print axioms placedCycle_not_subset_band
#print axioms placedCycle_not_subset_bandCW
#print axioms placedCycle_subset_band
end Tile.Gadgets.Competition.CounterBand
