/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.QuarterTurn

@[expose] public section


/-!
# Pinwheel quadrants for four rotated probes

Four probes racing to one centre cell are the four quarter-turn rotations of
one probe.  Their footprints can meet only if the probe reaches past its own
tip.  This file records the geometric condition that excludes every such
meeting, in coordinates relative to the centre:

`InQuadrant v`  :=  `v 0 ≤ 0 ∧ v 1 ≤ -1`.

A probe whose every cell (seed, runtime, bridge; any height `z`) lies in this
quadrant approaches the centre from the south with its tip at `(0,-1,z)`.
The four rotations of the quadrant are pairwise disjoint and none contains the
centre column `x = y = 0`, so

* distinct probes never occupy the same cell,
* the winner's climb over the centre column never meets a probe cell.

The C4-3 R1 counter run with its current terminal bridge violates the quadrant
(its footprint reaches up to fifteen rows north of the port, and one column
east of it once there are two passes); the census `c43_competition_census.py`
finds collisions of the rotated copies from two passes on, and the `apex` bridge that routes the
tip to the north-east corner of the probe footprint satisfies the quadrant by construction.
-/

set_option autoImplicit false

namespace Tile
namespace Gadgets
namespace Competition
namespace PinwheelQuadrant

open Tile.Geometry

/-- Relative position `v` (centre at the origin) lies in the south probe's
quadrant. -/
def InQuadrant (v : Position 3) : Prop := v 0 ≤ 0 ∧ v 1 ≤ -1

/-- Two distinct quarter turns send quadrant points to distinct cells. -/
theorem rotate_ne_of_ne {q q' : QuarterTurn} (hq : q ≠ q')
    {v v' : Position 3} (hv : InQuadrant v) (hv' : InQuadrant v') :
    QuarterTurn.rotatePosition q v ≠ QuarterTurn.rotatePosition q' v' := by
  obtain ⟨hv0, hv1⟩ := hv
  obtain ⟨hv0', hv1'⟩ := hv'
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases q <;> cases q' <;>
    simp [QuarterTurn.rotatePosition] at h0 h1 hq <;> omega

/-- No rotated quadrant point lies on the centre column. -/
theorem rotate_not_centre_column (q : QuarterTurn) {v : Position 3}
    (hv : InQuadrant v) :
    ¬ (QuarterTurn.rotatePosition q v 0 = 0 ∧
        QuarterTurn.rotatePosition q v 1 = 0) := by
  obtain ⟨hv0, hv1⟩ := hv
  rintro ⟨h0, h1⟩
  cases q <;> simp [QuarterTurn.rotatePosition] at h0 h1 <;> omega

/-- The south tip `(0,-1,z)` is in the quadrant, so every rotated tip is a
centre neighbour owned by exactly one probe. -/
theorem tip_inQuadrant (z : ℤ) : InQuadrant ![0, -1, z] := by
  simp [InQuadrant]

end PinwheelQuadrant
end Competition
end Gadgets
end Tile

#print axioms Tile.Gadgets.Competition.PinwheelQuadrant.rotate_ne_of_ne
#print axioms Tile.Gadgets.Competition.PinwheelQuadrant.rotate_not_centre_column
#print axioms Tile.Gadgets.Competition.PinwheelQuadrant.tip_inQuadrant
