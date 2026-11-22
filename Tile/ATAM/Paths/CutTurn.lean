/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Priority
import Tile.Geometry.Planar.TwoEndedCutContact

/-!
# The `TurnBeats` corollary of G1.17 (MRW20 group W: G1.17-TB)

PLAN v10 §5.11.3, P10-2 §3 B3 row G1.17: the geometric turn-order theorem of
`Geometry/Planar/TwoEndedCutContact` (`TwoEndedCut.g1_17_positional`, the `outgoingTurnOrder`
form) is spelled with the ATAM-layer `TurnBeats` here, downstream of Geometry (no
Geometry → ATAM import).  `TurnBeats ε u x y z` is by definition the existential
`outgoingTurnOrder` form, so the corollary reproves nothing about the cut.

## Exported declarations

* `Tile.ATAM.Paths.g1_17_turnBeats` — **G1.17-TB**.
-/

namespace Tile
namespace ATAM
namespace Paths

open Geometry Geometry.Planar

/-- **G1.17-TB (`TurnBeats` corollary of G1.17).**  With `pt = Point.ofPosition`, let
`pt u → pt x` and `pt x → pt y` be consecutive cut steps of `κ`, `x → z` an adjacent step and
`pt z` off the cut.  Then `pt z` is strictly right iff `z` beats `y` after the edge `u → x`
(`TurnBeats .positive u x y z`), and strictly left iff `y` beats `z`
(`TurnBeats .positive u x z y`). -/
theorem g1_17_turnBeats (κ : TwoEndedCut) {u x y z : Position 2}
    (h1 : κ.IsCutStep (Point.ofPosition u) (Point.ofPosition x))
    (h2 : κ.IsCutStep (Point.ofPosition x) (Point.ofPosition y))
    (hxz : Adjacent x z) (hoff : ¬κ.OnCut (Point.ofPosition z)) :
    (κ.StrictRight (Point.ofPosition z) ↔ TurnBeats .positive u x y z) ∧
      (κ.StrictLeft (Point.ofPosition z) ↔ TurnBeats .positive u x z y) := by
  have hux : Adjacent u x := unitStep_ofPosition_iff.mp h1.unitStep
  have hxy : Adjacent x y := unitStep_ofPosition_iff.mp h2.unitStep
  have key := κ.g1_17_positional hux hxy hxz h1 h2 hoff
  refine ⟨key.1.trans ⟨fun h => ⟨hux, hxy, hxz, h⟩, ?_⟩,
      key.2.trans ⟨fun h => ⟨hux, hxz, hxy, h⟩, ?_⟩⟩
  · rintro ⟨hux', hxy', hxz', h⟩
    exact h
  · rintro ⟨hux', hxz', hxy', h⟩
    exact h

end Paths
end ATAM
end Tile
