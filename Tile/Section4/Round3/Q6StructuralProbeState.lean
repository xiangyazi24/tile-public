/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralTransition

@[expose] public section


/-!
# Semantic PROBE6 countdown states

The source `probe6_runtime.symbol_step` reads the initial separator, then at
least one low-order digit, the closing separator, and the end symbol. `borrow`
is the pending decrement borrow; `seen` records whether a digit has been read.
The finite state type below uses legal strict symbol prefixes, rather than the
generated `Q6serGen.PState` constructor list. The physical station and reset
families are separate source-role constructions.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralProbeState

open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralTransition

def startWords : Finset Word := {separatorWord false}

inductive State where
  | head
  | bad
  | start (p : Prefix startWords)
  | digits0 (p : Prefix bitWords)
  | digits1 (borrow : Bool) (p : Prefix bitOrZeroSeparator)
  | ending (borrow : Bool) (p : Prefix endWords)
  | done (borrow : Bool)
  deriving DecidableEq, Fintype

/-- The semantic phase/borrow/seen prefix grammar has the source's 47 states. -/
theorem state_count : Fintype.card State = 47 := by decide +kernel

def emptyStart : Prefix startWords := ⟨[], by decide⟩

def boolCode (b : Bool) : String := if b then "1" else "0"

def sourceName : State → String
  | .head => "PROBE6.HEAD"
  | .bad => "PROBE6.BAD"
  | .start p => "PROBE6.S.b1.seen0.p" ++ bitsCode p.1
  | .digits0 p => "PROBE6.P.b1.seen0.p" ++ bitsCode p.1
  | .digits1 borrow p =>
      "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1
  | .ending borrow p =>
      "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1
  | .done borrow => "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p"

/-- The source decrements each digit while a borrow is pending. Its separator
and end symbols are copied. -/
def outputSymbol (borrow : Bool) (w : Word) : Word :=
  if isBit w then bitWord (w.getD 4 false != borrow) else w

def symbolStep (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (continueState : Prefix words → State) (finishState : Word → State) :
    Bool × State := Id.run do
  let seen := p.1 ++ [b]
  let candidates := options.filter fun w => seen <+: w
  match candidates.head? with
  | none => return (b, .bad)
  | some w =>
      let written := (output w).getD p.1.length b
      if h : seen ∈ prefixes words then
        return (written, continueState ⟨seen, h⟩)
      else
        return (written, finishState w)

/-- Source-symbol transition of the finite countdown driver. -/
def step : State → Bool → Bool × State
  | .head, true => (true, .start emptyStart)
  | .head, false => (false, .bad)
  | .bad, b => (b, .bad)
  | .done _, b => (b, .bad)
  | .start p, b =>
      symbolStep startWords [separatorWord false] p b id .start
        (fun _ => .digits0 emptyBit)
  | .digits0 p, b =>
      symbolStep bitWords bitOptions p b (outputSymbol true) .digits0
        (fun w => .digits1 (!w.getD 4 false) emptyProbe)
  | .digits1 borrow p, b =>
      symbolStep bitOrZeroSeparator bitOrZeroSeparatorOptions p b
        (outputSymbol borrow) (.digits1 borrow)
        (fun w => if isBit w then .digits1 (borrow && !w.getD 4 false) emptyProbe
          else .ending borrow emptyEnd)
  | .ending borrow p, b =>
      symbolStep endWords [endWord] p b id (.ending borrow) (fun _ => .done borrow)

/-- The source final key is terminal exactly when the decrement borrow remains. -/
def terminal : State → Bool
  | .done borrow => borrow
  | _ => false

end Tile.Section4.Round3.Q6StructuralProbeState

#check Tile.Section4.Round3.Q6StructuralProbeState.state_count
#print axioms Tile.Section4.Round3.Q6StructuralProbeState.state_count
