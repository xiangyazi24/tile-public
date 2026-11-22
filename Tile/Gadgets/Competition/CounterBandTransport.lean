/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Competition.CounterTransport
import Tile.Gadgets.Competition.CounterSeedBand

/-!
# Pinwheel equivariance for the counter's affine frame map

Side4 names enumerate counterclockwise quarter turns, whereas Pinwheel's
compass indices enumerate clockwise outward directions. The index adapter
below records that difference without changing either convention. Bands,
stems, their unions, and the complete contested region are preserved and
reflected. Seed containment then transports without geometric new premises.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition.CounterBandTransport

open Tile.Geometry Tile.ATAM
open Tile.Gadgets.CounterProbe
open Tile.Gadgets.Competition.CounterTransport

/-- Pinwheel index of the rotated north outward vector, not the ordinal of the
Side4 constructor: the named east turn actually rotates +y to -x. -/
def sideIndex : Tile.Construction.Orientation.Side4 → Fin 4
  | .north => 0
  | .east => 3
  | .south => 2
  | .west => 1

/-- The adapter respects both basis vectors: rotated +y is outward, and
rotated +x is the negative of the counterclockwise transverse vector. -/
theorem orientation_basis (side : Tile.Construction.Orientation.Side4) :
    side.turn.rotatePosition (![0, 1, 0] : Position 3) =
      ![(Pinwheel.outward (sideIndex side)).1,
        (Pinwheel.outward (sideIndex side)).2, 0] ∧
    side.turn.rotatePosition (![1, 0, 0] : Position 3) =
      ![-(Pinwheel.counterclockwise (sideIndex side)).1,
        -(Pinwheel.counterclockwise (sideIndex side)).2, 0] := by
  cases side <;> constructor <;> rfl

/-- Rotation carries any source band to the correspondingly shifted compass
index. The same radial/transverse witnesses work in both directions. -/
theorem band_frameMap_index (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (s : Fin 4) (p : Position 3) (lo k w h : ℤ) :
    frameMap c L side p ∈ Pinwheel.Band c (s + sideIndex side) lo k w h ↔
      p ∈ Pinwheel.Band L.center s lo k w h := by
  cases side <;> fin_cases s <;>
    simp only [frameMap, Tile.Construction.Orientation.Side4.turn, QuarterTurn.rotatePosition,
        sideIndex,
      Pinwheel.Band, Pinwheel.outward, Pinwheel.counterclockwise,
      Fin.add_def, Pi.add_apply, Pi.sub_apply, Set.mem_setOf_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> rintro ⟨a, b, ha, hah, hb, hbw, hx, hy⟩ <;>
    refine ⟨a, b, ha, hah, hb, hbw, ?_, ?_⟩ <;> omega

/-- Axis stems have the same equivariance, including reflection of membership. -/
theorem stem_frameMap_index (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (s : Fin 4) (p : Position 3) (k : ℤ) :
    frameMap c L side p ∈ Pinwheel.Stem c (s + sideIndex side) k ↔
      p ∈ Pinwheel.Stem L.center s k := by
  cases side <;> fin_cases s <;>
    simp only [frameMap, Tile.Construction.Orientation.Side4.turn, QuarterTurn.rotatePosition,
        sideIndex,
      Pinwheel.Stem, Pinwheel.outward,
      Fin.add_def, Pi.add_apply, Pi.sub_apply, Set.mem_setOf_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> rintro ⟨a, ha, hak, hx, hy⟩ <;>
    refine ⟨a, ha, hak, ?_, ?_⟩ <;> omega

/-- The union of body and stem rotates with its side index. -/
theorem preClaim_frameMap_index (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (s : Fin 4) (p : Position 3) (lo k w h : ℤ) :
    frameMap c L side p ∈ Pinwheel.PreClaim c (s + sideIndex side) lo k w h ↔
      p ∈ Pinwheel.PreClaim L.center s lo k w h := by
  simp only [Pinwheel.PreClaim, Set.mem_union, band_frameMap_index,
    stem_frameMap_index]

/-- North-band equivariance, with the forward implication available by .mpr. -/
theorem band_frameMap (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (p : Position 3) (lo k w h : ℤ) :
    frameMap c L side p ∈ Pinwheel.Band c (sideIndex side) lo k w h ↔
      p ∈ Pinwheel.Band L.center 0 lo k w h := by
  simpa only [zero_add] using band_frameMap_index c L side 0 p lo k w h

/-- North-stem equivariance in both directions. -/
theorem stem_frameMap (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (p : Position 3) (k : ℤ) :
    frameMap c L side p ∈ Pinwheel.Stem c (sideIndex side) k ↔
      p ∈ Pinwheel.Stem L.center 0 k := by
  simpa only [zero_add] using stem_frameMap_index c L side 0 p k

/-- North pre-claim footprint equivariance in both directions. -/
theorem preClaim_frameMap (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (p : Position 3) (lo k w h : ℤ) :
    frameMap c L side p ∈ Pinwheel.PreClaim c (sideIndex side) lo k w h ↔
      p ∈ Pinwheel.PreClaim L.center 0 lo k w h := by
  simpa only [zero_add] using preClaim_frameMap_index c L side 0 p lo k w h

/-- The whole contested region is invariant up to recentering. Subtraction
of the finite side index supplies the inverse permutation of the four bands. -/
theorem contestedRegion_frameMap (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (p : Position 3) (lo k w h : ℤ) :
    frameMap c L side p ∈ Pinwheel.contestedRegion c lo k w h ↔
      p ∈ Pinwheel.contestedRegion L.center lo k w h := by
  simp only [Pinwheel.contestedRegion, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s - sideIndex side, ?_⟩
    apply (preClaim_frameMap_index c L side (s - sideIndex side) p lo k w h).mp
    simpa only [sub_add_cancel] using hs
  · rintro ⟨s, hs⟩
    exact ⟨s + sideIndex side,
      (preClaim_frameMap_index c L side s p lo k w h).mpr hs⟩

/-- Every transported canonical seed cell is in its rotated row-zero band.
This is geometric support transport, with no common-system assertion. -/
theorem rawSeed_support_band_frameMap (c : Position 3) (L : Layout.Data) :
    ∀ side : Tile.Construction.Orientation.Side4, ∀ p :
        Position 3, ¬ Configuration.Vacant (Seed.rawSeed L) p →
      frameMap c L side p ∈ Pinwheel.Band c (sideIndex side) (-2)
        ((L.span : ℤ) - 2) (4 * (L.width : ℤ) + 6) ((L.span : ℤ) + 2) := by
  intro side p hp
  exact (band_frameMap c L side p _ _ _ _).mpr
    (CounterSeedBand.rawSeed_support_subset_band L p hp)

#print axioms orientation_basis
#print axioms band_frameMap_index
#print axioms stem_frameMap_index
#print axioms preClaim_frameMap_index
#print axioms band_frameMap
#print axioms stem_frameMap
#print axioms preClaim_frameMap
#print axioms contestedRegion_frameMap
#print axioms rawSeed_support_band_frameMap

end Tile.Gadgets.Competition.CounterBandTransport
