/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Glue

@[expose] public section

/-!
# The R5 glue physics

`glue`, moved out of `Tile.Construction.Platform.TileNumbering` (same namespace, same full name) so
that the link vocabulary of delivery lists need not import the installed inventory.
-/

set_option autoImplicit false

namespace Tile.Construction.Platform.TileNumbering

open Tile.ATAM

/-- Unit-strength standard glue physics used by the R5 construction. -/
def glue : GluePhysics String where
  strength := fun _ => 1

end Tile.Construction.Platform.TileNumbering
