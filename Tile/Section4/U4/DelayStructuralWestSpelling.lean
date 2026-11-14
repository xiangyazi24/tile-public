/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralWest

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

namespace Tile.Section4.U4.DelayStructuralWestSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralWest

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

def spellTile (t : PhysicalTile 3 WestLabel) : PhysicalTile 3 String :=
  fun e => (t e).map spell

/-- The physical west edge remains one glue after exact source spelling. -/
theorem spelled_west_edge_matches (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) (hi : i.val + 1 < 30) :
    spellTile (westTile μ p k i) xm =
      spellTile (westTile μ p k ⟨i.val + 1, hi⟩) xp := by
  simp only [spellTile]
  rw [west_edge_matches μ p k i hi]

end Tile.Section4.U4.DelayStructuralWestSpelling
