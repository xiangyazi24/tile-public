/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarFupCheck
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated

@[expose] public section


/-!
# FUP: the one kernel run of the contact checker

`fupCheck_true` evaluates `R5StarFupCheck.fupCheck` once in the kernel; its soundness is
`R5StarFupCheck.child_input`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFupCheckRun

open Tile.Section4.Round3.R5StarFupCheck

/-- The one kernel run of the checker. -/
theorem fupCheck_true : fupCheck = true := by decide +kernel

end Tile.Section4.Round3.R5StarFupCheckRun

#print axioms Tile.Section4.Round3.R5StarFupCheckRun.fupCheck_true
