/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Frame
import Tile.Geometry.QuarterTurn
import Tile.Construction.Orientation

/-!
# Counter position transport to a common centre

The affine map subtracts the canonical layout's centre, rotates the resulting
vector, and adds the supplied common centre. It preserves adjacency and list
self-avoidance. A row cycle is first placed using the existing `frameEmbed`;
only then is this affine map applied. Thus the original frame translation is
retained, and the north copy is exactly the placed cycle recentered.

This transports positions, adjacency, and Nodup only. It does not supply tiles
paired with positions as `S.Placement`, a common `System`, the stem, the claim,
or cross-side occupancy disjointness. The row cycle is not a complete probe.
-/

namespace Tile.Gadgets.Competition.CounterTransport

open Tile.Geometry
open Tile.Gadgets.CounterProbe

/-- Rotate a placed point about its layout centre and move that centre to the
supplied common centre. Positions are integer-valued functions, so the vector
operations are pointwise. -/
def frameMap (commonCenter : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (p : Position 3) : Position 3 :=
  commonCenter + side.turn.rotatePosition (p - L.center)

/-- All four affine maps send the canonical centre to the supplied centre. -/
@[simp] theorem frameMap_center (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4) :
    frameMap c L side L.center = c := by
  have hz : side.turn.rotatePosition (0 : Position 3) = 0 := by
    cases side <;> ext i <;> fin_cases i <;> rfl
  simp [frameMap, hz]

/-- The affine map is injective: cancel translation, rotation, and subtraction
in that order. This is the self-avoidance transport used below. -/
theorem frameMap_injective (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4) :
    Function.Injective (frameMap c L side) := by
  intro p q h
  have hrot : side.turn.rotatePosition (p - L.center) =
      side.turn.rotatePosition (q - L.center) := add_left_cancel h
  have hsub := QuarterTurn.rotatePosition_injective side.turn hrot
  simpa using congrArg (fun v : Position 3 => v + L.center) hsub

/-- Both translations and the quarter turn preserve and reflect grid adjacency. -/
theorem frameMap_adjacent_iff (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    (p q : Position 3) :
    Adjacent (frameMap c L side p) (frameMap c L side q) ↔ Adjacent p q := by
  change Adjacent
    (Position.translate c (side.turn.rotatePosition (p - L.center)))
    (Position.translate c (side.turn.rotatePosition (q - L.center))) ↔ _
  rw [Adjacent.translate_iff, QuarterTurn.adjacent_rotate_iff]
  simpa only [Position.translate, sub_eq_add_neg, add_comm] using
    (Adjacent.translate_iff (-L.center) p q)

/-- Mapping a self-avoiding position list introduces no repeated cell. -/
theorem nodup_map_frameMap (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4)
    {l : List (Position 3)} (h : l.Nodup) :
    (l.map (frameMap c L side)).Nodup :=
  h.map (frameMap_injective c L side)

/-- Every consecutive pair of a grid path remains adjacent under the affine map. -/
theorem isChain_adjacent_map_frameMap (c : Position 3) (L : Layout.Data)
    (side : Tile.Construction.Orientation.Side4) {l : List (Position 3)} (h : l.IsChain Adjacent) :
    (l.map (frameMap c L side)).IsChain Adjacent := by
  rw [List.isChain_map]
  exact h.imp fun p q hpq => (frameMap_adjacent_iff c L side p q).mpr hpq

/-- One already-placed canonical row cycle, rotated and recentered onto a side.
Using `Frame.placedCycle` retains its required local-to-layout translation. -/
def counterPositions (c : Position 3) (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) (side : Tile.Construction.Orientation.Side4) : List (Position 3) :=
  (Frame.placedCycle L r bIn bOut).map (frameMap c L side)

/-- North has zero rotation, so its position list is exactly the original placed
cycle translated from the layout centre to the supplied common centre. -/
@[simp] theorem counterPositions_north (c : Position 3) (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) :
    counterPositions c L r bIn bOut .north =
      (Frame.placedCycle L r bIn bOut).map (fun p => c + (p - L.center)) := by
  simp [counterPositions, frameMap, Tile.Construction.Orientation.Side4.turn]

/-- The existing row-cycle self-avoidance theorem survives affine transport. -/
theorem nodup_counterPositions (c : Position 3) (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) (side : Tile.Construction.Orientation.Side4) :
    (counterPositions c L r bIn bOut side).Nodup :=
  nodup_map_frameMap c L side (Frame.nodup_placedCycle L r bIn bOut)

/-- The existing positive-width row-cycle path remains a grid path on every side.
The successor-width premise is obtained from the layout's own width bound. -/
theorem isChain_counterPositions (c : Position 3) (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) (side : Tile.Construction.Orientation.Side4) :
    (counterPositions c L r bIn bOut side).IsChain Adjacent := by
  obtain ⟨n, hn⟩ : ∃ n, L.width = n + 1 := ⟨L.width - 1, by have := L.one_le_width; omega⟩
  exact isChain_adjacent_map_frameMap c L side
    (Frame.isChain_placedCycle L r bIn bOut hn)

#print axioms frameMap_center
#print axioms frameMap_injective
#print axioms frameMap_adjacent_iff
#print axioms nodup_map_frameMap
#print axioms isChain_adjacent_map_frameMap
#print axioms counterPositions_north
#print axioms nodup_counterPositions
#print axioms isChain_counterPositions

end Tile.Gadgets.Competition.CounterTransport
