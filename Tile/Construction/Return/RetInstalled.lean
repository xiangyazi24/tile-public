/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.RetRows
public import Tile.Construction.Native.BoardS

@[expose] public section


/-!
# the source analysis (6/7): the RET installation fact (table fact 2)

`Tile.Construction.Native.GateFibre4.RetInstalled s (Ret.Xe s)`: off the (empty) exception mask, the
native spelling `fS 2 s t` of every source receiver `t` of every RET template face is in
the installed stock.  A source receiver is a stock row bonding a template face; by the row
classes of `Tile.Construction.Return.RetRows` it is a RET_START row, the AIN row, a repaired
walk/C/D row or the claim row `72` (the 17 seed-link rows carry only the centre and seed-link
labels, which no template face carries), and each of those is installed: the first two and the
claim as framed RACE55 tiles (`race55` frame 2), the repaired rows through
`Tile.Construction.Return.CdInstalledRepair.installed_repaired`.  Survival of the six-key fork
repair is the frame-2 suffix of the spelled bond face (`not_delete6_of_frame2`).
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetInstalled

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)
open Tile.Construction.Return.RetNativeJ (retRows rotD fN refRet)
open Tile.Construction.Return.RetResidue (fS)
open Tile.Construction.Return.RetLabels
open Tile.Construction.Return.RetRows

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem realCD_ne_ain0 : ∀ i ∈ realC ++ realD, i.val ≠ 199 := by decide +kernel

end Tile.Construction.Return.RetInstalled
