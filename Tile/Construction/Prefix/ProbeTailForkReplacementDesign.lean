/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.InventoryRepair
public import Tile.Construction.Race.Race55SourcePorts

@[expose] public section


/-! Source pin: bf0dd9e79be9c8e774440648a94639b4de716109.
The intended specialization is j = opp s. The source-role fork below still
requires equality with the actual generated P5 terminal fork and stock census.
No stock membership, recv, run, C2 obstruction, or model acceptance is claimed.
-/
set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Source-role spelling, deliberately without a global change to fPN. -/
def sourceFork (p : Bool) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Race.Race55Source.baseSpell
      (Tile.Construction.Race.Race55Source.nativeTile (.fork p))

/-- The existing side-zero repaired fork in physical frame j. -/
def oldFork (j : Fin 4) (p : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.InventoryRepair.sideZeroFork
      (sourceFork p))

def outputDir (j : Fin 4) : Direction 3 :=
  Tile.Construction.Race.Race55Source.rot j Tile.Construction.Race.Race55Source.yp

/-- Already a PHYSICAL label: do not frame it again with j. -/
def seamLabel (s : Fin 4) (p : Bool) : String :=
  Tile.Construction.Frames.Frozen.label 2 (Tile.Construction.Race.Race55Source.spell
      (s, .resetTerminal p))

/-- Replace precisely the physical outward face; retain all five other faces.
The installed specialization must use j = opp s, not j = s. -/
def newFork (j s : Fin 4) (p : Bool) : PhysicalTile 3 String :=
  fun d => if d = outputDir j then some (seamLabel s p) else oldFork j p d

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign

#print axioms Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork_output
#print axioms Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork_off_output
