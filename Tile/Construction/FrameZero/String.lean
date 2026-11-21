/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderStock
public import Tile.Construction.FrameZero.LabelData
public import Tile.Construction.Prefix.InventoryRepair

@[expose] public section


/-!
The repaired Z10B source fixture contributes 107,199 sorted physical rows.
The generated Lean stock adds 17 local instance seed rows afterward; the
String codebook is generated from that fixture and its seed-link spelling.
The v7g family removes the obsolete PROBE6 terminal bridge and replaces the
two untagged terminal forks with race side-zero handoff forms.
-/

set_option autoImplicit false

namespace Tile.Construction.FrameZero.String

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.InventoryRepair

/-- Source-sorted spelling of a generated numeric glue code. -/
noncomputable def labelName (i : Tile.Construction.Prefix.Q6serGen.Label) : String :=
  Tile.Construction.FrameZero.LabelData.labelAt i.val

/-- The source fixture before its 17 local instance seed support rows. -/
noncomputable def fixture : Tile.Construction.Family.Family String where
  Index := Fin 107199
  gen := fun i => GlueLift.liftTile labelName
    (Tile.Construction.Prefix.Q6serGen.stock.tileAt i.val)

/-- Retain the repaired source roles other than the obsolete bridge and old
terminal fork.  The matching side-zero fork is installed below. -/
noncomputable def kept : Tile.Construction.Family.Family String :=
  fixture.restrict fun i =>
    legacyBridge (fixture.gen i) = false ∧
    terminalFork (fixture.gen i) = false

/-- Frame-zero Z10B, with its two source-shaped fork replacements. -/
noncomputable def base : Tile.Construction.Family.Family String :=
  kept.union (forkReplacement fixture)

#print axioms base

end Tile.Construction.FrameZero.String
