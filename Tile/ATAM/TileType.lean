/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Glue
public import Tile.Geometry.Direction

@[expose] public section


/-!
# Fixed-orientation faced tile types

The standard aTAM uses square or cubic tile types whose face assignments do
not rotate at placement time (Meunier et al., Section 2.2, paper p. 9).  The
port-state carrier and interaction law remain parameters here; standard glues
instantiate them in `Glue.lean`.
-/

namespace Tile
namespace ATAM

/-- A fixed-orientation tile type assigns one port state to every direction. -/
abbrev TileType (d : ℕ) (PortState : Type*) :=
  Geometry.Direction d → PortState

/-- Strength formed by a candidate face and the opposite face of its neighbor. -/
def bondStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile neighbor : TileType d PortState) (e : Geometry.Direction d) : ℕ :=
  law.strength (tile e) (neighbor e.opposite)

/-- Reading the same physical bond from the other tile gives the same weight. -/
theorem bondStrength_reverse {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile neighbor : TileType d PortState) (e : Geometry.Direction d) :
    bondStrength law neighbor tile e.opposite =
      bondStrength law tile neighbor e := by
  simp [bondStrength, law.symmetric]

end ATAM
end Tile
