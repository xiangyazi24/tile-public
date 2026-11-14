/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralStation

@[expose] public section


/-!
# Source String spelling for typed Q6SER station ports

This serialization follows `row.lab`, `restart.private_label`,
`north.pitch17_path`, `downlabel`, and the Q6SER private route labels.
It is a boundary for source comparison and eventual common-platform lift;
the typed label remains the primary station identity.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader

def paritySpell (p : Parity) : String := if p then "o" else "e"
def bitSpell (b : Bool) : String := if b then "1" else "0"
def stateSpell (p : Parity) (s : State) : String :=
  paritySpell p ++ ":k" ++ sourceName s

def transitionSpell (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ stateSpell tr.parity tr.current ++ "," ++
    bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++ "," ++
    stateSpell tr.parity tr.next

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ toString n.val ++ "]"
  | .bi p s => northBase <| "bi[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .cp p s => northBase <| "cp[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "]"
  | .branch p s b => northBase <|
      "branch[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ stateSpell p s ++ "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ transitionSpell tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ transitionSpell tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ transitionSpell tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-north[north17[bridge," ++ transitionSpell tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def guidePortSpell (p : Parity) (s : State) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]"
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      sourceName s ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]"

def resetKeySpell : ResetKey → String
  | .complete => "Q6SER-complete"
  | .dormant s => "dormant-" ++ sourceName s

def labelSpell : Label → String
  | .north g => northPortSpell g
  | .downDown g => "z9-down[z9-down[" ++ labelSpell g ++ "]]"
  | .entryRoute => "c43-r1-Q6SER[entry-route]"
  | .guide p s port => guidePortSpell p s port
  | .resetStart p key => "c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      resetKeySpell key ++ "]"
  | .doubleIn p s b => "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++
      sourceName s ++ "," ++ bitSpell b ++ "]"
  | .doubleOut p s b => "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++
      sourceName s ++ "," ++ bitSpell b ++ "]"
  | .doubleEdge p s b i => "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++
      "," ++ sourceName s ++ "," ++ bitSpell b ++ "," ++ toString i.val ++ "]"
  | .markIn p s => "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance ++ "]"
  | .markEdge p s i => "c43-r1-edge[Q6SEAL,mark," ++
      guidePortSpell p s .entrance ++ "," ++ toString i ++ "]"
  | .backwriteIn => "c43-r1-Q6SER[backwrite,o,in]"
  | .backwriteEdge i => "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]"
  | .backwriteResume => "c43-r1-Q6SER[backwrite,o,resume]"

def physicalSpell (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  fun e => (t e).map labelSpell

theorem physicalSpell_blank (t : PhysicalTile 3 Label) (e : Direction 3)
    (h : t e = none) : physicalSpell t e = none := by
  simp [physicalSpell, h]

end Tile.Section4.Round3.Q6StructuralSpelling

#check Tile.Section4.Round3.Q6StructuralSpelling.physicalSpell_blank
#print axioms Tile.Section4.Round3.Q6StructuralSpelling.physicalSpell_blank
