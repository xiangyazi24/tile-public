/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lft1Control
public import Tile.Construction.Passes.Delay.Control

@[expose] public section


/-!
Formulaic source spelling for the unmutated 161-state R5 LIFT_1 machine.

The semantic control row supplies the written bit and target state.  This
module serializes the finite source fields used by the north17 station,
guide, fork, and reset boundary. The names stay identical to the Python
minimizer because the frozen R5 labels contain them. No physical-stock
ordinal or generated glue registry occurs here.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Control

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

def paritySpell : Parity → String
  | .even => "e"
  | .odd => "o"

def bitSpell (b : Bool) : String := if b then "1" else "0"

structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq, Repr

def transitionOf (p : Parity) (s : State) (b : Bool) : Transition where
  parity := p
  current := s
  readBit := b
  writtenBit := written s b
  next := step s b

@[simp] theorem transitionOf_parity (p : Parity) (s : State) (b : Bool) :
    (transitionOf p s b).parity = p := rfl

@[simp] theorem transitionOf_current (p : Parity) (s : State) (b : Bool) :
    (transitionOf p s b).current = s := rfl

@[simp] theorem transitionOf_readBit (p : Parity) (s : State) (b : Bool) :
    (transitionOf p s b).readBit = b := rfl

@[simp] theorem transitionOf_writtenBit (p : Parity) (s : State) (b : Bool) :
    (transitionOf p s b).writtenBit = written s b := rfl

@[simp] theorem transitionOf_next (p : Parity) (s : State) (b : Bool) :
    (transitionOf p s b).next = step s b := rfl

/-- The state token passed to `c3_row_repair`: parity is part of the private
station state, while the bounded control name remains the source LFT1 name. -/
def sourceStateName (p : Parity) (s : State) : String :=
  paritySpell p ++ ":k" ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s

def transitionTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ sourceStateName tr.parity tr.current ++
    "," ++ bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++
    "," ++ sourceStateName tr.parity tr.next

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq, Repr

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

inductive NorthPort where
  | lo (parity : Parity) (state : State) (level : Nat)
  | ln (parity : Parity) (state : State) (edge : Fin 2)
  | bi (parity : Parity) (state : State)
  | cp (parity : Parity) (state : State)
  | branch (parity : Parity) (state : State) (bit : Bool)
  | q (parity : Parity) (state : State) (bit : Bool)
  | d (parity : Parity) (state : State) (bit : Bool)
  | sa (parity : Parity) (state : State) (readBit : Bool)
  | store (transition : Transition) (edge : StoreEdge)
  | northPath (transition : Transition) (edge : Nat)
  | evenJog (transition : Transition) (edge : Fin 2)
  | evenDrop (transition : Transition) (edge : Fin 2)
  | oddRepair (transition : Transition) (edge : Nat)
  | returnPath (transition : Transition) (edge : Nat)
  | bridge (transition : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq, Repr

def northBase (raw : String) : String :=
  "c43-r1-north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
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
      "branch[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .q p s b => northBase <|
      "q[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .d p s b => northBase <|
      "d[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
  | .sa p s b => northBase <|
      "sa[" ++ paritySpell p ++ "," ++ sourceStateName p s ++ "," ++
        bitSpell b ++ "]"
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

inductive GuidePort where
  | entrance | edge (i : Fin 62) | fork
  deriving DecidableEq, Repr

/-- Guide spellings use the target driver's unprefixed LFT1 state name, as in
`native_and_guide`; the parity-private `e:k`/`o:k` token is confined to the
north17 station. -/
def guidePortSpell (p : Parity) (next : State) : GuidePort → String
  | .entrance => "c43-r1-guide-in[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName next ++ "]"
  | .edge i => "c43-r1-edge[guide," ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName next ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++
      Tile.Construction.Passes.Lift.Lft1Control.sourceStateName next ++ "]"

def resetTokenSpell (s : State) : String :=
  match finalKey s with
  | some .D => "LFT1D"
  | some .T => "LFT1T"
  | some .dormantBad => "dormant-bad"
  | none => "dormant-" ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s

def resetStartSpell (p : Parity) (s : State) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetTokenSpell s ++ "]"

@[simp] theorem sourceStateName_initial_even :
    sourceStateName .even initial = "e:kLFT1.H" := by decide

@[simp] theorem sourceStateName_initial_odd :
    sourceStateName .odd initial = "o:kLFT1.H" := by decide

#print axioms transitionOf_writtenBit
#print axioms transitionOf_next
#print axioms sourceStateName_initial_even
#print axioms sourceStateName_initial_odd

end Tile.Construction.Passes.Lift.Lft1Spelling
