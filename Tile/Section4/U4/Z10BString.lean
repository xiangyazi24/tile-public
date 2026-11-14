/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6serGen.Stock
public import Tile.Section4.U4.Z10BLabelData
public import Tile.Section4.U4.Q6InventoryRepair

@[expose] public section


/-!
The repaired Z10B source fixture contributes 107,199 sorted physical rows.
The generated Lean stock adds 17 local instance seed rows afterward; the
String codebook is generated from that fixture and its seed-link spelling.
The v7g family removes the obsolete PROBE6 terminal bridge and replaces the
two untagged terminal forks with race side-zero handoff forms.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.Z10BString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.Q6InventoryRepair

/-- Source-sorted spelling of a generated numeric glue code. -/
def labelName (i : Tile.Section4.Round3.Q6serGen.Label) : String :=
  Z10BLabelData.labelAt i.val

/-- The source fixture before its 17 local instance seed support rows. -/
def fixture : Family String where
  Index := Fin 107199
  gen := fun i => GlueLift.liftTile labelName
    (Tile.Section4.Round3.Q6serGen.stock.tileAt i.val)

/-- Retain the repaired source roles other than the obsolete bridge and old
terminal fork.  The matching side-zero fork is installed below. -/
def kept : Family String :=
  fixture.restrict fun i =>
    legacyBridge (fixture.gen i) = false ∧
    terminalFork (fixture.gen i) = false

/-- Frame-zero Z10B, with its two source-shaped fork replacements. -/
def base : Family String :=
  kept.union (forkReplacement fixture)

/-- The ordinary v7g frame action is applied directly to frame zero. -/
def family (j : Fin 4) : Family String :=
  FrozenFrames.family j base

#print axioms base
#print axioms family

end Tile.Section4.U4.Z10BString
