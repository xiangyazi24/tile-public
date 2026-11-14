/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralBgateExclusion

@[expose] public section


/-! All FUP source labels retain the FUP or FAN namespace, independently of
numeric tail lookup. This excludes the actual family without scanning rows. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralFupExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.R5Inventory
open DelayStructuralCore DelayStructuralSpelling DelayStructuralFrameExclusion
open DelayStructuralCore DelayStructuralSpelling
open DelayStructuralInventoryWrappers DelayStructuralOriginExclusion
open DelayStructuralOriginBoundary DelayStructuralBgateExclusion

/-- The two shared FAN launches and every private FUP label share this
namespace discriminant; the arbitrary numeric tail is never unfolded. -/
theorem labelName_namespace (side : Fin 4) (i : Fin 7888) :
    (FupString.labelName side i).toList[7]? = some 'F' := by
  unfold FupString.labelName
  split_ifs <;> simp [FupString.fanEven,FupString.fanOdd,FupString.fanPrefix,
    FupString.fupPrefix,String.toList_append]

def OutsideFup : Fam → Prop
  | .fup _ => False
  | _ => True

#print axioms labelName_namespace
end Tile.Section4.U4.DelayStructuralFupExclusion
