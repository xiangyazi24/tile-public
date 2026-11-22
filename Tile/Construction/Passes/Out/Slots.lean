/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.OutgoingSource
public import Tile.Construction.Family.SelectStock

@[expose] public section


/-!
# The CBP station shapes do not depend on the side

`cbpData side odd` is the even SELECT data of the side, or the elbowed odd SELECT data of the
side.  The side data of one parity differ only in their machine tables
(`Tile.Construction.Family.SelectStock`), and the elbow rewrites only the shapes of its input, so
the station shapes of `cbpData side odd` are those of `cbpData 0 odd` (`cbpData_slots`).  A check
that reads only the shapes is decided on side `0` alone.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource


theorem cbpData_slots (side : Fin 4) (odd : Bool) :
    (cbpData side odd).slots = (cbpData 0 odd).slots := by
  cases odd
  · show (Tile.Construction.Family.Select.evenData side).slots =
      (Tile.Construction.Family.Select.evenData 0).slots
    rw [Tile.Construction.Family.Select.evenData_slots side,
        Tile.Construction.Family.Select.evenData_slots 0]
  · show (fun b bp => Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData side).slots b bp)) =
      fun b bp => Tile.Construction.Passes.Cbp.Elbow.elbowSlots
          ((Tile.Construction.Family.Select.oddData 0).slots b bp)
    rw [Tile.Construction.Family.Select.oddData_slots side,
        Tile.Construction.Family.Select.oddData_slots 0]

end Tile.Construction.Passes.Out.OutgoingSource

#print axioms Tile.Construction.Passes.Out.OutgoingSource.cbpData_slots
