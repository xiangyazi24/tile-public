/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.Source

/-!
# The decoder centre of a receiver context

The decoder centre `ReceiverContext.centre` of a receiver is the prime layout centre of its block:
the cell at offset `Tile.Construction.Model.Repr.centerOff n` of the block
`Tile.Construction.Encoding.GridLayout.slice.embed receiver` at the native scale
`Tile.Construction.Model.Repr.blockScale n` (`n` the number of tiles of the target code).  The scale
and centre of the fixed code data are those of
`Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry`, so the identity holds by unfolding
the definitions.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReceiverCentre

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The receiver's decoder centre is the prime layout centre of its block. -/
theorem context_centre (context : ReceiverContext code) :
    context.centre hcode hseed =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length) := rfl

end Tile.Construction.Prefix.ReceiverCentre

#print axioms Tile.Construction.Prefix.ReceiverCentre.context_centre
