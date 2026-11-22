/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.BgateExclusion

@[expose] public section


/-! All FUP source labels retain the FUP or FAN namespace, independently of
numeric tail lookup. This excludes the actual family without scanning rows. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.FupExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.FrameExclusion
open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.InventoryWrappers Tile.Construction.Passes.Delay.OriginExclusion
open Tile.Construction.Passes.Delay.OriginBoundary Tile.Construction.Passes.Delay.BgateExclusion

/-- The two shared FAN launches and every private FUP label share this
namespace discriminant; the arbitrary numeric tail is never unfolded. -/
theorem labelName_namespace (side : Fin 4) (i : Fin 7888) :
    (Tile.Construction.Passes.Fup.String.labelName side i).toList[7]? = some 'F' := by
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs <;> simp [Tile.Construction.Passes.Fup.String.fanEven,
      Tile.Construction.Passes.Fup.String.fanOdd,Tile.Construction.Passes.Fup.String.fanPrefix,
    Tile.Construction.Passes.Fup.String.fupPrefix,String.toList_append]

#print axioms labelName_namespace
end Tile.Construction.Passes.Delay.FupExclusion
