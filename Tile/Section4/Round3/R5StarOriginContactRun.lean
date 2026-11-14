/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOriginContact

/-!
# ORIGIN: the one kernel run of the contact checker

`originCheck` is evaluated once by the kernel: it checks all 18,037 installed rows against
the explicit sender-mask candidate in `R5StarOriginOrientLit`, including the seal/gate
directions. Soundness is `R5StarOriginContact.core`. This whole-stock Boolean certificate
remains; it asserts no equality between the candidate and the DFS walk.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOriginContactRun

/-- **The one kernel run of the ORIGIN contact checker.** -/
theorem originCheck_true : R5StarOriginContact.originCheck = true := by decide +kernel

end Tile.Section4.Round3.R5StarOriginContactRun

#print axioms Tile.Section4.Round3.R5StarOriginContactRun.originCheck_true
