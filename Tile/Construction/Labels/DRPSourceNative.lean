/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeStation
public import Tile.Construction.Family.Inventory
public import Tile.ATAM.GlueLift

@[expose] public section


/-!
The source `drp.stock` calls `seam.native_and_guide` with a one-state
identity-copy driver.  The existing structural PROBE station supplies the
same `north.pitch17_path` native role geometry: its `.bad` state writes the
read bit and stays `.bad`.  This module changes only the source state name
and applies `PF.relabel(_, "DRP")` to those native labels.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.DRPSourceNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeReader

def nativeLabel (g : Label) : String :=
  ((labelSpell g).replace "PROBE6.BAD" "DRP.c").replace
    "c43-r1-" "c43-r1-DRP:"

def nativePiece (p b : Bool) :
    List (Position 3 × PhysicalTile 3 String) :=
  (Tile.Construction.Prefix.ProbeStation.nativePiece p .bad b).map
    fun (q, t) => (q, GlueLift.liftTile nativeLabel t)

def nativeTiles (p b : Bool) : List (PhysicalTile 3 String) :=
  (nativePiece p b).map Prod.snd

end Tile.Construction.Labels.DRPSourceNative
