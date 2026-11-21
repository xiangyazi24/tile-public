/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdn.Core
public import Tile.Construction.Passes.Tdm.GuideFamily
public import Tile.Construction.Passes.Tdm.North

@[expose] public section


/-!
The source-native 63-cell guide and decision fork shared by each TDN pass.
The geometry is the already verified generic guide path; only the String
spelling changes from TDM.  TDN has twelve passes, two parities, and no mode.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.GuideFork

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Tdn.Core

abbrev GuidePort := Tile.Construction.Passes.Tdm.Core.GuidePort
abbrev Params := Pass × Parity

def guideRelabel (q : Params) : GuidePort → String
  | .entrance => guideIn q.1 q.2
  | .edge k => guideEdge q.1 q.2 k
  | .fork => guideFork q.1 q.2

/-- The generic source guide geometry, instantiated for all TDN passes. -/
def guideFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.product Params
    (fun q t => GlueLift.liftTile (guideRelabel q) t)

theorem guideFamily_stock :
    guideFamily.stock = Finset.univ.biUnion fun q : Params =>
      Tile.Construction.Passes.Tdm.GuideFamily.baseFamily.stock.image
        (GlueLift.liftTile (guideRelabel q)) := by
  exact Tile.Construction.Family.Family.stock_product Params
    (fun q t => GlueLift.liftTile (guideRelabel q) t)
    Tile.Construction.Passes.Tdm.GuideFamily.baseFamily

/-- The source fork receives the guide on `xm`, launches the same station on
`zp`, and exposes the keyed reset-start connector on `yp`. -/
def forkTile (j : Pass) (p : Parity) : PhysicalTile 3 String :=
  Tile.Construction.Passes.Tdm.North.tile3
    xm (guideFork j p) zp (lo j p 3) yp (resetStart j p)

def forkFamily : Tile.Construction.Family.Family String where
  Index := Params
  fintype := inferInstance
  gen q := forkTile q.1 q.2

theorem forkTile_launch (j : Pass) (p : Parity) :
    forkTile j p zp = some (lo j p 3) := by
  simp [forkTile, Tile.Construction.Passes.Tdm.North.tile3, xm, zp]

theorem forkTile_reset (j : Pass) (p : Parity) :
    forkTile j p yp = some (resetStart j p) := by
  simp [forkTile, Tile.Construction.Passes.Tdm.North.tile3, xm, yp, zp]

#print axioms guideFamily_stock
#print axioms forkTile_launch
#print axioms forkTile_reset

end Tile.Construction.Passes.Tdn.GuideFork
