/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.InventoryWrappers

@[expose] public section


/-! Fixed origin wrappers preserve a namespace prefix through every frame.
This excludes their large source families without inspecting any numeric rows.
The resulting theorem is consumed in the actual inventory receiver reduction. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.OriginExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.FrameExclusion
open Tile.Construction.Passes.Delay.Core Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.InventoryWrappers

/-- The two bulk origin source classes share the same physical wrapper. -/
inductive Bulk where
  | probeRace | retCd

def bulkId : Bulk → Fin 4 → Fam
  | .probeRace,j => .originProbeRace j
  | .retCd,j => .originRetCd j

def bulkSource : Bulk → Tile.Construction.Family.Family String
  | .probeRace => Tile.Construction.Family.OriginE.nativeFamily
  | .retCd => Tile.Construction.Family.OriginERetCDData.nativeFamily

/-- The source wrapper is exactly the installed inventory component. -/
theorem bulk_family_eq (k : Bulk) (j : Fin 4) :
    r5Inventory.family (bulkId k j) =
      ((bulkSource k).map (GlueLift.liftTile Tile.Construction.Family.OriginE.tag)).map
          (Tile.Construction.Family.OriginE.rotate j) := by
  cases k
  · change Tile.Construction.Family.OriginE.probeRace j = _
    rw [Tile.Construction.Family.OriginE.probeRace_eq]
    rfl
  · change Tile.Construction.Family.OriginE.retCd j = _
    exact Tile.Construction.Family.OriginE.retCd_eq j

#print axioms bulk_family_eq
end Tile.Construction.Passes.Delay.OriginExclusion
