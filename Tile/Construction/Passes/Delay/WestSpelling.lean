/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.West

@[expose] public section


/-!
Source serialization for the keyed DELAY west-chain glue.  The semantic
family uses `WestLabel`; this function is only the exact spelling of the
source's `serial_tiles` west port, followed by `suffix` and `dly_lab`.
No route occurrence or column number enters the glue.

Only continuing reset keys enter `allWestFamily`. `keySpell .dormant` is a
placeholder outside that family and is not claimed to serialize a source
dormant route.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.WestSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.West

def modeSpell : Mode → String
  | .D => "D"
  | .T => "T"

def paritySpell : Parity → String
  | .even => "e"
  | .odd => "o"

def bitSpell (b : Bool) : String := if b then "1" else "0"

def keySpell : DKey → String
  | .idle phase => "DLYi" ++ toString phase
  | .deposit phase bit first final =>
      "DLYd" ++ toString phase ++ "b" ++ bitSpell bit ++
        (if first then "F" else "") ++ (if final then "Z" else "")
  | .dormant => "DLYdormant"

def portSpell (p : Parity) : WestPort → String
  | .entrance => "c43-r1-reset-west-in[" ++ paritySpell p ++ "]"
  | .edge i => "c43-r1-edge[west," ++ paritySpell p ++ "," ++
      toString i.val ++ "]"
  | .arrive => "c43-r1-reset-arrive[" ++ paritySpell p ++ "]"

def spell (g : WestLabel) : String :=
  portSpell g.parity g.port ++ "#" ++ keySpell g.key ++ "~" ++ modeSpell g.mode

end Tile.Construction.Passes.Delay.WestSpelling
