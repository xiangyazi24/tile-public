/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Q6InventoryRepair
public import Tile.Section4.U4.Race55SourcePorts

@[expose] public section


/-! Source pin: bf0dd9e79be9c8e774440648a94639b4de716109.
The intended specialization is j = opp s. The source-role fork below still
requires equality with the actual generated P5 terminal fork and stock census.
No stock membership, recv, run, C2 obstruction, or model acceptance is claimed.
-/
set_option autoImplicit false

namespace Tile.Section4.U4.P5ForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Source-role spelling, deliberately without a global change to fPN. -/
def sourceFork (p : Bool) : PhysicalTile 3 String :=
  GlueLift.liftTile Race55Source.baseSpell (Race55Source.nativeTile (.fork p))

/-- The existing side-zero repaired fork in physical frame j. -/
def oldFork (j : Fin 4) (p : Bool) : PhysicalTile 3 String :=
  FrozenFrames.tile j (Q6InventoryRepair.sideZeroFork (sourceFork p))

def outputDir (j : Fin 4) : Direction 3 :=
  Race55Source.rot j Race55Source.yp

/-- Already a PHYSICAL label: do not frame it again with j. -/
def seamLabel (s : Fin 4) (p : Bool) : String :=
  FrozenFrames.label 2 (Race55Source.spell (s, .resetTerminal p))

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

/-- In particular, the guide input is not retagged. This is face equality,
not a proof of uniqueness in the full installed receiver fibre. -/
theorem newFork_guide (j s : Fin 4) (p : Bool) :
    newFork j s p (Race55Source.rot j Race55Source.xm) =
      oldFork j p (Race55Source.rot j Race55Source.xm) := by
  apply newFork_off_output
  intro h
  have he : Race55Source.xm = Race55Source.yp :=
    (Race55Source.rot j).injective h
  have hn : Race55Source.xm ≠ Race55Source.yp := by decide
  exact hn he

end Tile.Section4.U4.P5ForkReplacementDesign

#print axioms Tile.Section4.U4.P5ForkReplacementDesign.newFork_output
#print axioms Tile.Section4.U4.P5ForkReplacementDesign.newFork_off_output
#print axioms Tile.Section4.U4.P5ForkReplacementDesign.newFork_guide
