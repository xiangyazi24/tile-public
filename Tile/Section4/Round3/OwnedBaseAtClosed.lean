/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedBaseAt
import Tile.Section4.Round3.OwnedSpellInjNoAt

/-!
# `BaseOddNoAt`, the owner family and `G2Inst`, unconditionally

`OwnedBaseAt` with `OddNoAt` discharged by `OwnedSpellInjNoAt.oddNoAt`
(no typed Q6SER station label spelling contains `@`). No hypothesis remains.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedBaseAtClosed

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedG2
open Tile.Section4.Round3.OwnedBaseAt

/-- **The weak base fact holds.** -/
theorem baseOddNoAt_closed : BaseOddNoAt :=
  baseOddNoAt OwnedSpellInjNoAt.oddNoAt

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- **The owner family of the G2 instance**, every frame, no hypothesis. -/
theorem z10b_fam_closed (j' : Fin 4) : G2Fam D (.z10b j') :=
  z10b_fam_of_noAt D OwnedSpellInjNoAt.oddNoAt j'

/-- **`G2Inst`**, no hypothesis. -/
theorem g2Inst_closed : G2Inst D :=
  g2Inst_of_noAt D OwnedSpellInjNoAt.oddNoAt

end Tile.Section4.Round3.OwnedBaseAtClosed

#print axioms Tile.Section4.Round3.OwnedBaseAtClosed.baseOddNoAt_closed
#print axioms Tile.Section4.Round3.OwnedBaseAtClosed.z10b_fam_closed
#print axioms Tile.Section4.Round3.OwnedBaseAtClosed.g2Inst_closed
