/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.Station
public import Tile.Construction.Passes.Fan.Core
public import Std.Data.String.ToNat

@[expose] public section


/-!
Source spelling of the structured FAN glue algebra. The typed `Label` is the
primary Lean glue; this serialization is used for an external source diff and
for the eventual common-platform relabel. Blank faces remain `none` under
`Option.map` and the two BF0 launch wires retain their shared source names.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Spelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fan.Core

def sourceTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ stateSourceName tr.parity tr.current ++ "," ++
    bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++ "," ++
    stateSourceName tr.parity tr.next

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

def northBase (raw : String) : String :=
  "c43-r1-FAN0:north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "," ++ toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "," ++ toString n.val ++ "]"
  | .bi p s => northBase <| "bi[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .cp p s => northBase <| "cp[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .branch p s b => northBase <| "branch[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <| "q[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <| "d[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <| "sa[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ sourceTuple tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ sourceTuple tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ sourceTuple tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-FAN0:north[north17[bridge," ++ sourceTuple tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def guidePortSpell (p : Parity) (s : State) : GuidePort → String
  | .entrance => "c43-r1-FAN0:guide-in[" ++ paritySpell p ++ "," ++ stateName s ++ "]"
  | .edge i => "c43-r1-FAN0:edge[guide," ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-FAN0:guide-fork[" ++ paritySpell p ++ "," ++ stateName s ++ "]"

def excursionPortSpell (p : Parity) (s : State) (b : Bool) : ExcursionPort → String
  | .entrance => "c43-r1-FAN0:fanx-in[" ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "]"
  | .edge i => "c43-r1-FAN0:edge[fanx," ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "," ++ toString i ++ "]"
  | .exit => "c43-r1-FAN0:fanx-out[" ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "]"

def resetKeySpell : ResetKey → String
  | .live => "FAN0.OUT"
  | .dormant s => "dormant-" ++ stateName s

def routePortSpell (p : Parity) : RoutePort → String
  | .tailEdge i => "c43-r1-FAN0:edge[tail," ++ paritySpell p ++ "," ++
      toString i ++ "]#FAN0.OUT"
  | .tailFork => "c43-r1-FAN0:reset-tail-fork[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .lowerStart first => "c43-r1-FAN0:reset-lower[" ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "]#FAN0.OUT"
  | .upperStart => "c43-r1-FAN0:reset-upper[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .lowerEdge first i => "c43-r1-FAN0:edge[fanlower," ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "," ++
      toString i ++ "]#FAN0.OUT"
  | .headEdge i => "c43-r1-FAN0:edge[fanhead," ++ paritySpell p ++
      "," ++ toString i ++ "]#FAN0.OUT"

def spell : Label → String
  | .north g => northPortSpell g
  | .guide p s g => guidePortSpell p s g
  | .excursion p s b g => excursionPortSpell p s b g
  | .resetStart p key => "c43-r1-FAN0:reset-start[" ++ paritySpell p ++
      "," ++ resetKeySpell key ++ "]"
  | .west p g => westPortSpell p g
  | .route p g => routePortSpell p g
  | .gateWire p k => gateWireSpell p k
  | .bfLaunch p => "c43-r1-BF0:north[north17[base,lo[" ++
      paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,3]]]"
  | .bfReaderStart p => "c43-r1-BF0:north[north17[base,ln[" ++
      paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,0]]]"

end Tile.Construction.Passes.Fan.Spelling

/-!
The source west connector uses three disjoint spelling forms: reset entry,
indexed interior edge, and reset arrival. This file recovers the semantic
parity and port from an equal physical String label without enumerating the
29 edge indices. It supports transport of structural west receiver fibres.
-/

set_option autoImplicit false
