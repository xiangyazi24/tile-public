/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Reader
public import Tile.Construction.Passes.Delay.StateView

@[expose] public section


/-!
Exact source spelling of operational DELAY north17 station ports.  A native
row label is wrapped by `north17[base,...]`, then `c43-r1-north[...]`, then
the DELAY `~mode` suffix.  Bridge labels use north17's bridge constructor.
The spelling is formulaic in state and transition fields; it contains no
numeric stock row or station occurrence.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.NorthSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.WestSpelling (modeSpell paritySpell bitSpell)

def transitionTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ sourceStateName tr.parity tr.current ++
    "," ++ bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++
    "," ++ sourceStateName tr.parity tr.next

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def portSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        toString n.val ++ "]"
  | .bi p s => northBase <|
      "bi[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .cp p s => northBase <|
      "cp[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ sourceStateName p s ++
        "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionTuple tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionTuple tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionTuple tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionTuple tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def spell (μ : Mode) (g : NorthPort) : String :=
  portSpell g ++ "~" ++ modeSpell μ

/-- Source `drv.key_of_final` has 19 distinct dormant strings. The generated
station family constructs `.dormant s` only when `keyOf s = .dormant`;
the non-dormant fallback below is outside that image. -/
def resetTokenSpell : ResetToken → String
  | .live key => Tile.Construction.Passes.Delay.WestSpelling.keySpell key
  | .dormant state =>
      match Tile.Construction.Passes.Delay.StateView.view state with
      | .output phase first held false =>
          if held then "DLYdormantFZ"
          else "DLYdormant" ++ toString phase.val ++
            (if first then "F" else "")
      | _ => "INVALID-DORMANT-STATE"

def resetStartSpell (μ : Mode) (p : Parity) (key : ResetToken) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++
    resetTokenSpell key ++ "]~" ++ modeSpell μ

def guidePortSpell (μ : Mode) (p : Parity) (next : DState) :
    GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.StateView.stateName next ++ "]~" ++ modeSpell μ
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.StateView.stateName next ++ "," ++ toString i.val ++
      "]~" ++ modeSpell μ
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Delay.StateView.stateName next ++ "]~" ++ modeSpell μ

end Tile.Construction.Passes.Delay.NorthSpelling
