/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.RetRows
public import Tile.Section4.Round3.R5NativeBoardS

@[expose] public section


/-!
# the source analysis (6/7): the RET installation fact (table fact 2)

`R5GateFibre4.RetInstalled s (Ret.Xe s)`: off the (empty) exception mask, the
native spelling `fS 2 s t` of every source receiver `t` of every RET template face is in
the installed stock.  A source receiver is a stock row bonding a template face; by the row
classes of `RetRows` it is a RET_START row, the AIN row, a repaired walk/C/D row or
the claim row `72` (the 17 seed-link rows carry only the centre and seed-link labels,
which no template face carries), and each of those is installed: the first two and the
claim as framed RACE55 tiles (`race55` frame 2), the repaired rows through
`R5CdInstalledRepair.installed_repaired`.  Survival of the six-key fork repair is the
frame-2 suffix of the spelled bond face (`not_delete6_of_frame2`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.RetInstalled

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverReturnGenerated (Label inventoryTileAt startT Entry)
open Tile.Section4.Round3.R5RetNativeJ (retRows rotD fN refRet)
open Tile.Section4.Round3.R5RetResidue (fS)
open Tile.Section4.Round3.RetLabels
open Tile.Section4.Round3.RetRows

attribute [local irreducible] Inventory.stock

theorem realCD_ne_ain0 : ∀ i ∈ realC ++ realD, i.val ≠ 199 := by decide +kernel

end Tile.Section4.Round3.RetInstalled
