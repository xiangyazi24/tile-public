/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.SourceSpell

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.BodyGrammar

inductive Digit where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9
  deriving DecidableEq, Repr

def Digit.text : Digit → String
  | .d0 => "0"
  | .d1 => "1"
  | .d2 => "2"
  | .d3 => "3"
  | .d4 => "4"
  | .d5 => "5"
  | .d6 => "6"
  | .d7 => "7"
  | .d8 => "8"
  | .d9 => "9"

def Digit.fromNat : Nat → Digit
  | 0 => .d0
  | 1 => .d1
  | 2 => .d2
  | 3 => .d3
  | 4 => .d4
  | 5 => .d5
  | 6 => .d6
  | 7 => .d7
  | 8 => .d8
  | _ => .d9

def digitsText : List Digit → String
  | [] => ""
  | d :: ds => d.text ++ digitsText ds

/-- Source order of decimal words followed by a closing bracket:
a second digit sorts before that bracket. Installed limits are at most 91. -/
def numeralsBelow (limit : Nat) : List (List Digit) :=
  (if limit = 0 then [] else [[.d0]]) ++
    (List.range 9).flatMap (fun a =>
      ((List.range 10).filter (fun b => decide ((a + 1) * 10 + b < limit))).map
        (fun b => [Digit.fromNat (a + 1), Digit.fromNat b]) ++
      (if a + 1 < limit then [[Digit.fromNat (a + 1)]] else []))

def numeralAt (limit rank : Nat) : List Digit :=
  ((numeralsBelow limit)[rank]?).getD [.d0]

inductive Port where
  | aEntry | ainCont | ainFork | ainStop
  | bEntry | binCont | binFork | binStop
  | dCont | dEntry | dGate | dStop | konn
  deriving DecidableEq, Repr

def Port.text : Port → String
  | .aEntry => "A,entry"
  | .ainCont => "Ain,cont"
  | .ainFork => "Ain,fork-in"
  | .ainStop => "Ain,stop"
  | .bEntry => "B,entry"
  | .binCont => "Bin,cont"
  | .binFork => "Bin,fork-in"
  | .binStop => "Bin,stop"
  | .dCont => "D,cont"
  | .dEntry => "D,entry"
  | .dGate => "D,gate"
  | .dStop => "D,stop"
  | .konn => "konn"

def portAt : Nat → Port
  | 0 => .aEntry
  | 1 => .ainCont
  | 2 => .ainFork
  | 3 => .ainStop
  | 4 => .bEntry
  | 5 => .binCont
  | 6 => .binFork
  | 7 => .binStop
  | 8 => .dCont
  | 9 => .dEntry
  | 10 => .dGate
  | 11 => .dStop
  | _ => .konn

inductive Body where
  | chain (family : Tile.Construction.Labels.SourceSpell.ChainFamily) (digits : List Digit)
  | port (name : Port)
  deriving DecidableEq, Repr

def Body.spell : Body → String
  | .chain family digits => family.tupleText ++ ("," ++ digitsText digits)
  | .port name => name.text

/-- Nine source chain ranges, followed by thirteen direct ports. -/
def bodyAt (i : Nat) : Body :=
  if i < 41 then .chain .acont (numeralAt 39 (i - 2))
  else if i < 49 then .chain .ain (numeralAt 8 (i - 41))
  else if i < 61 then .chain .astop (numeralAt 12 (i - 49))
  else if i < 93 then .chain .bcont (numeralAt 32 (i - 61))
  else if i < 111 then .chain .bin (numeralAt 18 (i - 93))
  else if i < 139 then .chain .bstop (numeralAt 28 (i - 111))
  else if i < 151 then .chain .c (numeralAt 12 (i - 139))
  else if i < 185 then .chain .dcont (numeralAt 34 (i - 151))
  else if i < 276 then .chain .start (numeralAt 91 (i - 185))
  else .port (portAt (i - 276))

end Tile.Construction.Return.BodyGrammar

#print axioms Tile.Construction.Return.BodyGrammar.Body.spell
#print axioms Tile.Construction.Return.BodyGrammar.bodyAt
