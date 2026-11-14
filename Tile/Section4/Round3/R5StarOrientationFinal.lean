/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationClosure
import Tile.Section4.Round3.R5StarOrientationLaunch
import Tile.Section4.Round3.R5StarOrientationGateChild

/-!
# The unconditional headline orientation certificate

The extended closure discharges the even HEAD LN0 child through Q6E.
The committed launch and ORIGIN gate-child producers discharge its two
remaining exact classes.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationFinal

theorem orientation : R5StarOutgoingSource.PaperStatic.ExistsCertificate :=
  R5StarOrientationClosure.existsCertificate_of_open
    R5StarOrientationLaunch.launchOpen
    R5StarOrientationGateChild.gateChildOpen

#print axioms orientation

end Tile.Section4.Round3.R5StarOrientationFinal
