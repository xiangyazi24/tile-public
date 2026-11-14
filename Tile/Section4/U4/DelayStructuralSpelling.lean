/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralInventory
public import Tile.Section4.U4.DelayStructuralNorthSpelling

@[expose] public section


/-!
Exact source spelling on the operational DELAY label image.  The reset
route's private ports first acquire `#key`, then the source mode suffix.
The two terminal gate ports are mode-specific TRV launch labels rotated to
frame one; they do not receive an additional DELAY mode suffix.

`Label.excursion` is an unused draft constructor outside `delayFamily`;
its fallback spelling is not part of the operational stock comparison.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralWestSpelling

def routePortSpell (p : Parity) : RoutePort → String
  | .tailEdge i => "c43-r1-edge[tail," ++ paritySpell p ++ "," ++
      toString i ++ "]"
  | .tailFork => "c43-r1-reset-tail-fork[" ++ paritySpell p ++ "]"
  | .lowerStart first => "c43-r1-reset-lower[" ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "]"
  | .upperStart => "c43-r1-reset-upper[" ++ paritySpell p ++ "]"
  | .lowerEdge first i => "c43-r1-edge[lower," ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "," ++
      toString i ++ "]"
  | .headEdge i => "c43-r1-edge[head," ++ paritySpell p ++ "," ++
      toString i ++ "]"
  | .excursionEdge i => "c43-r1-edge[dlyx," ++ paritySpell p ++
      "," ++ toString i ++ "]"

def routeSpell (μ : Mode) (p : Parity) (k : DKey)
    (port : RoutePort) : String :=
  routePortSpell p port ++ "#" ++ keySpell k ++ "~" ++ modeSpell μ

/-- Designed UNIFORM turn gate: the selected TRAVEL launch parity in frame one.
This source change requires a separate frozen-stock census and repin. -/
def gateSpell (μ : Mode) (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++
    ":kTRV.H" ++ modeSpell μ ++
    ",3]]]@F1"

def spell : DelayStructuralCore.Label → String
  | .north μ port => DelayStructuralNorthSpelling.spell μ port
  | .guide μ p next port =>
      DelayStructuralNorthSpelling.guidePortSpell μ p next port
  | .excursion _ _ _ _ => "UNUSED-EXCURSION-LABEL"
  | .resetStart μ p token =>
      DelayStructuralNorthSpelling.resetStartSpell μ p token
  | .west g => DelayStructuralWestSpelling.spell g
  | .route μ p k port => routeSpell μ p k port
  | .gate μ p => gateSpell μ p

def spellTile (t : PhysicalTile 3 DelayStructuralCore.Label) :
    PhysicalTile 3 String :=
  fun e => (t e).map spell

end Tile.Section4.U4.DelayStructuralSpelling
