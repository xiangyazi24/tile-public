/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Closure
import Tile.Construction.Orientation.Launch
import Tile.Construction.Orientation.GateChild

/-!
# The unconditional headline orientation certificate

The extended closure discharges the even HEAD LN0 child through Q6E.
The committed launch and ORIGIN gate-child producers discharge its two
remaining exact classes.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Certificate

theorem orientation : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate :=
  Tile.Construction.Orientation.Closure.existsCertificate_of_open
    Tile.Construction.Orientation.Launch.launchOpen
    Tile.Construction.Orientation.GateChild.gateChildOpen

#print axioms orientation

end Tile.Construction.Orientation.Certificate
