/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdm.Core
public import Tile.Construction.Passes.Fan.Station
public import Tile.ATAM.GlueLift

@[expose] public section


/-!
The 63 interior guide tiles of each TDM station, from
`c43_r1_r2_seam.py:313-329` and
`c43_r1_restart_concrete.py:128-153`. The geometric path reuses
`Tile.Construction.Passes.Fan.StructuralGuide.guidePoints`, not a physical tile table. The source
uses one incoming connector, 62 indexed serial connectors, and one fork
connector, with no dependence on the read bit.

This is the pre-shear guide subfamily. The full TDM family must compose it
with native cells, fork, return route, and the source shear operation.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.GuideFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Tdm.Core
open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint nextPoint)

def inputPort (k : Fin 63) : GuidePort :=
  if k.val = 0 then .entrance else .edge ⟨k.val - 1, by omega⟩

def outputPort (k : Fin 63) : GuidePort :=
  if h : k.val + 1 < 63 then .edge ⟨k.val, by omega⟩ else .fork

/-- The source `serial_tiles` constructor on the guide's 63 interior points.
Only the two path faces are nonblank. -/
def baseTile (k : Fin 63) : PhysicalTile 3 GuidePort := fun e =>
  if e = toward (thisPoint k) (prevPoint k) then some (inputPort k)
  else if e = toward (thisPoint k) (nextPoint k) then some (outputPort k)
  else none

def baseFamily : Tile.Construction.Family.Family GuidePort where
  Index := Fin 63
  fintype := inferInstance
  gen := baseTile

abbrev Params := Pass × Mode × Parity

end Tile.Construction.Passes.Tdm.GuideFamily
