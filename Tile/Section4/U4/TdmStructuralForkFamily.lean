/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TdmStructuralGuideFamily
public import Tile.Section4.U4.TdmStructuralNorth

@[expose] public section


/-!
The source-native decision fork at the end of each TDM station.

`c43_r1_r2_seam.native_and_guide` gives this tile three live faces: the
incoming guide-fork connector, the launch label of the same copy state, and
the keyed reset-start connector.  `design-round4/B/lift.mode_tile` then adds
the selected mode suffix to all three.  The read bit does not occur in any of
these labels, so one tile is generated for each pass, mode, and parity.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.TdmStructuralForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.TdmStructuralCore
open Tile.Section4.U4.FamilyF0TdmStructural
open Tile.Section4.U4.TdmStructuralNorth

abbrev Params := Pass × Mode × Parity

/-- The final guide point is `(31,1,0)` and its predecessor is `(30,1,0)`,
so the fork receives the guide on its `xm` face. -/
def incomingDir : Direction 3 :=
  Tile.Section4.U4.FanStructuralGuide.toward
    (Tile.Section4.U4.FanStructuralGuide.sourcePoint ⟨64, by decide⟩)
    (Tile.Section4.U4.FanStructuralGuide.sourcePoint ⟨63, by decide⟩)

theorem incomingDir_eq_xm : incomingDir = xm := by decide

def guideForkSpelling (j : Pass) (mu : Mode) (p : Parity) : String :=
  modeSpell mu (guidePortSpell j p .fork)

/-- The source's `launch_label(TDM,p,"TDM.j")`, after `mode_tile`.  The LU
receiver is the first native tile, whose `zm` face is the state's `lo[3]`.
-/
def stationLaunchSpelling (j : Pass) (mu : Mode) (p : Parity) : String :=
  lo j mu p 3

def resetStartForkSpelling (j : Pass) (mu : Mode) (p : Parity) : String :=
  modeSpell mu
    ("c43-r1-reset-start[" ++ parityName p ++ ",TDM" ++
      toString (j.val + 1) ++ "]")

/-- Exact six-face tile produced by `native_and_guide`, then `mode_tile`. -/
def forkTile (j : Pass) (mu : Mode) (p : Parity) : PhysicalTile 3 String :=
  tile3 incomingDir (guideForkSpelling j mu p)
    zp (stationLaunchSpelling j mu p)
    yp (resetStartForkSpelling j mu p)

def forkFamily : Family String where
  Index := Params
  fintype := inferInstance
  gen q := forkTile q.1 q.2.1 q.2.2

theorem forkTile_incoming (j : Pass) (mu : Mode) (p : Parity) :
    forkTile j mu p incomingDir = some (guideForkSpelling j mu p) := by
  simp [forkTile, tile3, incomingDir_eq_xm, xm]

theorem forkTile_launch (j : Pass) (mu : Mode) (p : Parity) :
    forkTile j mu p zp = some (stationLaunchSpelling j mu p) := by
  simp [forkTile, tile3, incomingDir_eq_xm, xm, zp]

theorem forkTile_reset (j : Pass) (mu : Mode) (p : Parity) :
    forkTile j mu p yp = some (resetStartForkSpelling j mu p) := by
  simp [forkTile, tile3, incomingDir_eq_xm, xm, zp, yp]

#print axioms incomingDir_eq_xm
#print axioms forkTile_incoming
#print axioms forkTile_launch
#print axioms forkTile_reset

end Tile.Section4.U4.TdmStructuralForkFamily
