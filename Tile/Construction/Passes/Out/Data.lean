/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Select

@[expose] public section

/-!
# The CBP station data

`cbpData`, moved out of `Tile.Construction.Passes.Out.OutgoingSource` (same namespace, so the same
full name) so that the CBP grid levels (`Tile.Construction.Passes.Cbp.Level`) need not import the
whole outgoing-source hub. `Tile.Construction.Passes.Out.OutgoingSource` imports this module.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource


/-- Installed odd stations use the elbowed data, including its actual
slots.  OUT and the receiver's SELECT/ALIGN/PACE vocabulary share this
evaluator; their distinct source traces are not identified. -/
def cbpData (side : Fin 4) (odd : Bool) : Tile.Construction.Select.Select.Data :=
  if odd then (Tile.Construction.Family.Select.oddData side).elbow else
                  Tile.Construction.Family.Select.evenData side

end Tile.Construction.Passes.Out.OutgoingSource
