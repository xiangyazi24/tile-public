/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Tactic

@[expose] public section


/-!
# Semantic Q6SER bit-reader states

The source `pfx_semantics.bit_step` keeps a prefix of the current six-bit
symbol. `pfx_restore_stock.restore_driver` reaches exactly the prefixes of
the admissible symbols in each control phase. This index derives its finite
state space from those symbol grammars; it does not enumerate the generated
`Q6serGen.QState` constructors or use their row numbers.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralState

abbrev Word := List Bool

def bitWord (x : Bool) : Word := [false, false, false, false, x, false]
def separatorWord (x : Bool) : Word := [false, false, false, true, x, false]
def directionWord (x : Bool) : Word := [false, true, false, true, x, false]
def endWord : Word := [false, false, true, false, false, false]

inductive BodySymbol where
  | boundary (mark dagger : Bool)
  | segment (bit : Bool)
  | direction (bit : Bool)
  | flag (a b c d e : Bool)
  deriving DecidableEq, Fintype

def bodyWord : BodySymbol → Word
  | .boundary mark dagger => [false, false, true, true, mark, dagger]
  | .segment bit => [false, true, false, false, bit, false]
  | .direction bit => directionWord bit
  | .flag a b c d e => [true, a, b, c, d, e]

/-- Strict prefixes: a complete six-bit word is consumed before the next
control state is entered. -/
def prefixes (words : Finset Word) : Finset Word :=
  words.biUnion fun w => (Finset.range 6).image w.take

abbrev Prefix (words : Finset Word) := {p : Word // p ∈ prefixes words}

instance (words : Finset Word) : Fintype (Prefix words) :=
  Finset.fintypeCoeSort (prefixes words)

def bitWords : Finset Word := {bitWord false, bitWord true}
def separatorWords : Finset Word := {separatorWord false, separatorWord true}
def directionWords : Finset Word := {directionWord false, directionWord true}
def bodyWords : Finset Word :=
  insert (separatorWord false) (Finset.univ.image bodyWord)
def bitOrSeparator : Finset Word := bitWords ∪ separatorWords
def bitOrZeroSeparator : Finset Word := insert (separatorWord false) bitWords
def endWords : Finset Word := {endWord}

/-- At the fifteenth counter, an S with a one mark cannot start another
counter. This removes exactly the otherwise reachable `p00011` B state. -/
def counterWords (i : Fin 15) : Finset Word :=
  if i.val = 14 then bitOrZeroSeparator else bitOrSeparator

/-- A direct rendering of the source's phase, counter, saved bit, and legal
current-symbol prefix. The counter is zero-based only inside `Fin 15`; its
source state spelling below uses one-based counter numbers. -/
inductive State where
  | head
  | bad
  | done
  | d0 (p : Prefix directionWords)
  | d1 (p : Prefix directionWords)
  | mark (p : Prefix separatorWords)
  | a (i : Fin 15) (saved : Bool) (p : Prefix bitWords)
  | b (i : Fin 15) (p : Prefix (counterWords i))
  | body (p : Prefix bodyWords)
  | probe (p : Prefix bitOrZeroSeparator)
  | ending (p : Prefix endWords)
  deriving DecidableEq, Fintype

/-- The reachable source grammar has 447 states. The computation concerns
short symbol-prefix sets and a 15-counter product, not generated tile rows. -/
theorem state_count : Fintype.card State = 447 := by
  decide +kernel

def bitsCode : Word → String
  | [] => ""
  | false :: xs => "0" ++ bitsCode xs
  | true :: xs => "1" ++ bitsCode xs

def sourceName : State → String
  | .head => "Q6SER.HEAD"
  | .bad => "Q6SER.BAD"
  | .done => "Q6SER.DONE.15.0.p"
  | .d0 p => "Q6SER.D0.0.0.p" ++ bitsCode p.1
  | .d1 p => "Q6SER.D1.0.0.p" ++ bitsCode p.1
  | .mark p => "Q6SER.MARK.0.0.p" ++ bitsCode p.1
  | .a i saved p => "Q6SER.A." ++ toString (i.val + 1) ++ "." ++
      (if saved then "1" else "0") ++ ".p" ++ bitsCode p.1
  | .b i p => "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1
  | .body p => "Q6SER.BODY.15.0.p" ++ bitsCode p.1
  | .probe p => "Q6SER.P.15.0.p" ++ bitsCode p.1
  | .ending p => "Q6SER.E.15.0.p" ++ bitsCode p.1

end Tile.Section4.Round3.Q6StructuralState

#check Tile.Section4.Round3.Q6StructuralState.state_count
#print axioms Tile.Section4.Round3.Q6StructuralState.state_count
