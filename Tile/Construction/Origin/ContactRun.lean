/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Origin.Contact

/-!
# ORIGIN: the one kernel run of the contact checker

`originCheck` is evaluated once by the kernel: it checks all 18,037 installed rows against
the explicit sender-mask candidate in `Tile.Construction.Origin.OrientLit`, including the seal/gate
directions. Soundness is `Tile.Construction.Origin.Contact.core`. This whole-stock Boolean certificate
remains; it asserts no equality between the candidate and the DFS walk.
-/

set_option autoImplicit false

namespace Tile.Construction.Origin.ContactRun

/-- **The one kernel run of the ORIGIN contact checker.** -/
theorem originCheck_true : Tile.Construction.Origin.Contact.originCheck = true := by decide +kernel

end Tile.Construction.Origin.ContactRun

#print axioms Tile.Construction.Origin.ContactRun.originCheck_true
