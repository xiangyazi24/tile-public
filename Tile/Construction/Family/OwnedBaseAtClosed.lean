/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedBaseAt
import Tile.Construction.Family.OwnedSpellInjNoAt

/-!
# `BaseOddNoAt`, the owner family and `G2Inst`, unconditionally

`Tile.Construction.Family.OwnedBaseAt` with `OddNoAt` discharged by
`Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt` (no typed Q6SER station label spelling contains
`@`). No hypothesis remains.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.Owned
open Tile.Construction.Family.OwnedBaseAt

/-- **The weak base fact holds.** -/
theorem baseOddNoAt_closed : BaseOddNoAt :=
  baseOddNoAt Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedBaseAtClosed

#print axioms Tile.Construction.Family.OwnedBaseAtClosed.baseOddNoAt_closed
