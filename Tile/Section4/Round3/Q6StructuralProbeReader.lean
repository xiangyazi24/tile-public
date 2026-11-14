/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralProbeState
public import Tile.Section4.Round3.Q6StructuralReader

@[expose] public section


/-!
# Typed PROBE6 native reader roles

The source `c43_r1_r2_seam.private_native` applies `north.pitch17_path` to the
semantic PROBE6 driver, privatizes its north ports, and connects LO3 to the
guide. The eight reader roles and their positions are shared with Q6SER; their
state and transition labels are PROBE6-specific. Store, return, guide, fork,
and reset material belong to later pieces of the same source station.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralProbeReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralProbeState

abbrev Parity := Bool  -- true is source `o`, false is source `e`
abbrev ReaderRole := Tile.Section4.Round3.Q6StructuralReader.Role

structure Transition where
  parity : Parity
  current : State
  readBit : Bool
  writtenBit : Bool
  next : State
  deriving DecidableEq

def transition (p : Parity) (s : State) (b : Bool) : Transition :=
  ⟨p, s, b, (step s b).1, (step s b).2⟩

inductive StoreEdge where
  | saSa2 | saSb | sbSc
  deriving DecidableEq

inductive GuidePort where
  | entrance
  | edge (i : Fin 62)
  | fork
  deriving DecidableEq

inductive ResetKey where
  | continueKey | terminalKey
  | dormant (s : State)
  deriving DecidableEq

inductive NorthPort where
  | lo (p : Parity) (s : State) (level : Nat)
  | ln (p : Parity) (s : State) (edge : Fin 2)
  | bi (p : Parity) (s : State)
  | cp (p : Parity) (s : State)
  | branch (p : Parity) (s : State) (bit : Bool)
  | q (p : Parity) (s : State) (bit : Bool)
  | d (p : Parity) (s : State) (bit : Bool)
  | sa (p : Parity) (s : State) (bit : Bool)
  | store (tr : Transition) (edge : StoreEdge)
  | northPath (tr : Transition) (edge : Nat)
  | evenJog (tr : Transition) (edge : Fin 2)
  | evenDrop (tr : Transition) (edge : Fin 2)
  | oddRepair (tr : Transition) (edge : Nat)
  | returnPath (tr : Transition) (edge : Nat)
  | bridge (tr : Transition) (number : Fin 2) (outgoing : Bool)
  deriving DecidableEq

inductive Label where
  | north (port : NorthPort)
  | guide (p : Parity) (next : State) (port : GuidePort)
  | resetStart (p : Parity) (key : ResetKey)
  deriving DecidableEq

def readerPos (b : Bool) (role : ReaderRole) : Position 3 :=
  Tile.Section4.Round3.Q6StructuralReader.readerPos b role

def rawTile (p : Parity) (s : State) (b : Bool) : ReaderRole → PhysicalTile 3 Label
  | .lu => fun e =>
      if e = zm then some (.north (.lo p s 3))
      else if e = xp then some (.north (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (.north (.ln p s 0))
      else if e = xp then some (.north (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (.north (.ln p s 1))
      else if e = zm then some (.north (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (.north (.bi p s))
      else if e = xp then some (.north (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (.north (.cp p s))
      else if e = ym then some (.north (.branch p s false))
      else if e = yp then some (.north (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.north (.branch p s b))
      else if e = xm then some (.north (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (.north (.q p s b))
      else if e = (if b then yp else ym) then some (.north (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.north (.d p s b))
      else if e = xm then some (.north (.sa p s b)) else none

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List ReaderRole).map
    fun role => (readerPos b role, rawTile p s b role)

theorem reader_lu_ln (p : Parity) (s : State) (b : Bool) :
    rawTile p s b .lu xp = rawTile p s b .ln xm := by
  simp [rawTile, xp, xm, zm]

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
      "store[" ++ transitionSpell tr ++ "," ++
        (match edge with
         | .saSa2 => "sa-sa2" | .saSb => "sa-sb" | .sbSc => "sb-sc") ++ "]"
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
  | .continueKey => "continue"
  | .terminalKey => "terminal"
  | .dormant s => "dormant-" ++ sourceName s

def labelSpell : Label → String
  | .north port => northPortSpell port
  | .guide p s port => guidePortSpell p s port
  | .resetStart p key =>
      "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]"

def physicalSpell (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  fun e => (t e).map labelSpell

end Tile.Section4.Round3.Q6StructuralProbeReader

#check Tile.Section4.Round3.Q6StructuralProbeReader.reader_lu_ln
#print axioms Tile.Section4.Round3.Q6StructuralProbeReader.reader_lu_ln
