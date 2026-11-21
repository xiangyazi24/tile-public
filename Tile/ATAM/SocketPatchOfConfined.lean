/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.GlueConfined

/-!
# Building a socket patch out of censuses alone

A socket patch asks for one dynamic fact, that the tile it replaces is never
enabled at a vacant cell of a production.  When the replaced tile belongs to a
confined class of glues that fact is automatic, so the whole patch can be built
from static data:

* the cell is a seed cell carrying the tile, and the face being added is blank
  there;
* no inventory tile carries the new glue;
* the temperature is one;
* the replaced tile carries only glues of the confined class.

`SocketPatch.ofConfined` is that constructor.  Everything else about the patch
was already discharged once and for all.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A socket patch from static censuses.** -/
def SocketPatch.ofConfined {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G)
    (cell : Geometry.Position d) (base : TileType d (GluePort Label))
    (dir : Geometry.Direction d) (glue : Label)
    (seed_at : S.seed cell = some base)
    (base_blank : base dir = none)
    (glue_fresh : ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some glue)
    (temp_one : S.temperature = 1)
    (base_pure : PureGlue G base) : SocketPatch S where
  cell := cell
  base := base
  dir := dir
  glue := glue
  seed_at := seed_at
  base_blank := base_blank
  glue_fresh := glue_fresh
  temp_one := temp_one
  base_not_enabled := by
    intro A hA p hvac
    rw [C.not_enabled_of_produces hA hvac base_pure, temp_one]
    exact Nat.zero_lt_one

theorem SocketPatch.ofConfined_cell {S : System d Label} {G : Label → Prop}
    (C : GlueConfinement S G) (cell : Geometry.Position d)
    (base : TileType d (GluePort Label)) (dir : Geometry.Direction d) (glue : Label)
    (h1 : S.seed cell = some base) (h2 : base dir = none)
    (h3 : ∀ t ∈ S.tileSet, ∀ e : Geometry.Direction d, t e ≠ some glue)
    (h4 : S.temperature = 1) (h5 : PureGlue G base) :
    (SocketPatch.ofConfined C cell base dir glue h1 h2 h3 h4 h5).cell = cell := rfl

end System
end ATAM
end Tile

namespace Tile.ATAM.System
#print axioms SocketPatch.ofConfined
#print axioms SocketPatch.ofConfined_cell
end Tile.ATAM.System
