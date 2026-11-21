/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SocketPatchOfConfined

/-!
# The face being added is blank, for free

A socket patch adds a face where the tile had none.  For a tile of a confined
glue class that hypothesis need not be checked against the tile table at all: a
tile of the class cannot carry a glue toward a cell the seed leaves vacant,
because the seed presents every face of the class at an occupied cell.  So it
is enough to point the new face at a cell the seed leaves empty, which is
exactly where the scaffold root is going to sit.

`SocketPatch.ofConfinedVacant` is the constructor that uses this: the caller
supplies the seed value, the vacancy above it, the freshness of the new glue,
the temperature, and the purity of the replaced tile, and nothing else.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A confined tile is blank toward a vacant seed cell.** -/
theorem SocketPatch.blank_of_confined {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G) {cell : Geometry.Position d}
    {base : TileType d (GluePort Label)} (hseed : S.seed cell = some base)
    (hpure : PureGlue G base) {dir : Geometry.Direction d}
    (hvac : S.seed (nbr cell dir) = none) : base dir = none := by
  cases hb : base dir with
  | none => rfl
  | some g =>
    exact absurd hvac (C.seed_saturated cell base hseed dir g hb (hpure dir g hb))

/-- **A socket patch from static censuses and one vacancy.** -/
def SocketPatch.ofConfinedVacant {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G)
    (cell : Geometry.Position d) (base : TileType d (GluePort Label))
    (dir : Geometry.Direction d) (glue : Label)
    (seed_at : S.seed cell = some base)
    (above_vacant : S.seed (nbr cell dir) = none)
    (glue_fresh : ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some glue)
    (temp_one : S.temperature = 1)
    (base_pure : PureGlue G base) : SocketPatch S :=
  SocketPatch.ofConfined C cell base dir glue seed_at
    (SocketPatch.blank_of_confined C seed_at base_pure above_vacant)
    glue_fresh temp_one base_pure

theorem SocketPatch.ofConfinedVacant_cell {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G) (cell : Geometry.Position d)
    (base : TileType d (GluePort Label)) (dir : Geometry.Direction d) (glue : Label)
    (h1 : S.seed cell = some base) (h2 : S.seed (nbr cell dir) = none)
    (h3 : ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some glue)
    (h4 : S.temperature = 1) (h5 : PureGlue G base) :
    (SocketPatch.ofConfinedVacant C cell base dir glue h1 h2 h3 h4 h5).cell = cell := rfl

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms SocketPatch.blank_of_confined
#print axioms SocketPatch.ofConfinedVacant
#print axioms SocketPatch.ofConfinedVacant_cell
end Tile.ATAM.System
