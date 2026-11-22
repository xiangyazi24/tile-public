/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Return.RetContact

/-!
# RET and RET_SIDE: whole-U* contact of every repaired RET row

One kernel evaluation of the linear checker `Tile.Construction.Return.RetContact.retCheck`;
soundness is `Tile.Construction.Return.RetContact.ret_contact`.  The result `ret_positive_contact`
covers every repaired RET row (`w11 ++ realC ++ realD`, row `199` excluded), every outer frame `j`
and every side `s` (side `0` is the RET family, sides `1 … 3` RET_SIDE).
-/

set_option autoImplicit false

namespace Tile.Construction.Return.RetContactRun

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Return.Generated (inventoryTileAt)
open Tile.Construction.Return.RetNativeJ (rotD fN)
open Tile.Construction.Return.RetRows (w11 realC realD)
open Tile.Construction.Race.Labels (raceTile theta)
open Tile.Construction.Return.RetContact
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositCatalogForeign

/-- The one kernel run of the checker. -/
theorem retCheck_true : retCheck = true := by decide +kernel

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] E N starInventory retCheck

end Tile.Construction.Return.RetContactRun

#print axioms Tile.Construction.Return.RetContactRun.retCheck_true
