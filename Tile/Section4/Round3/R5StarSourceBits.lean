/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

@[expose] public section


/-! The fixed six-bit source alphabet, in left-to-right source order.
The two kind functions deliberately differ: `b2.py:28--37` rejects flags
with bit5 set, while `TRAVEL/trv.py:52--58` accepts every leading-one flag
and extends the leading-zero alphabet by BIT and S. No alphabet is sampled
or replaced by the productive carried-word abstraction. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSourceBits

abbrev Bit6 := Fin 6 → Bool

def bits (x : Bit6) : List Bool := [x 0,x 1,x 2,x 3,x 4,x 5]

def make (b0 b1 b2 b3 b4 b5 : Bool) : Bit6 := ![b0,b1,b2,b3,b4,b5]

inductive Kind where
  | bit | sep | terminal | record | segment | digit | flag | bad
  deriving DecidableEq

def endSymbol : Bit6 := make false false true false false false
def bit (value : Bool) : Bit6 := make false false false false value false
def separator (star : Bool) : Bit6 := make false false false true star false
def record (walker dagger : Bool) : Bit6 := make false false true true walker dagger
def segment (live : Bool) : Bit6 := make false true false false live false
def digit (value : Bool) : Bit6 := make false true false true value false

/-- Exact `b2.kind`, including all malformed six-bit patterns. -/
def bKind (x : Bit6) : Kind :=
  if x 0 then if x 5 then .bad else .flag
  else
    match x 1,x 2,x 3 with
    | false,true,false => if x 5 || x 4 then .bad else .terminal
    | false,true,true => .record
    | true,false,false => if x 5 then .bad else .segment
    | true,false,true => if x 5 then .bad else .digit
    | _,_,_ => .bad

/-- Exact `trv.kind`; this overrides the B classifier at leading-one
patterns and at the BIT/S prefixes, rather than changing `bKind`. -/
def travelKind (x : Bit6) : Kind :=
  if x 0 then .flag
  else if !x 1 && !x 2 && !x 3 then if x 5 then .bad else .bit
  else if !x 1 && !x 2 && x 3 then if x 5 then .bad else .sep
  else bKind x

end Tile.Section4.Round3.R5StarSourceBits

#check Tile.Section4.Round3.R5StarSourceBits.Bit6
#print axioms Tile.Section4.Round3.R5StarSourceBits.Bit6
#check Tile.Section4.Round3.R5StarSourceBits.bits
#print axioms Tile.Section4.Round3.R5StarSourceBits.bits
#check Tile.Section4.Round3.R5StarSourceBits.make
#print axioms Tile.Section4.Round3.R5StarSourceBits.make
#check Tile.Section4.Round3.R5StarSourceBits.Kind
#print axioms Tile.Section4.Round3.R5StarSourceBits.Kind
#check Tile.Section4.Round3.R5StarSourceBits.instDecidableEqKind
#print axioms Tile.Section4.Round3.R5StarSourceBits.instDecidableEqKind
#check Tile.Section4.Round3.R5StarSourceBits.endSymbol
#print axioms Tile.Section4.Round3.R5StarSourceBits.endSymbol
#check Tile.Section4.Round3.R5StarSourceBits.bit
#print axioms Tile.Section4.Round3.R5StarSourceBits.bit
#check Tile.Section4.Round3.R5StarSourceBits.separator
#print axioms Tile.Section4.Round3.R5StarSourceBits.separator
#check Tile.Section4.Round3.R5StarSourceBits.record
#print axioms Tile.Section4.Round3.R5StarSourceBits.record
#check Tile.Section4.Round3.R5StarSourceBits.segment
#print axioms Tile.Section4.Round3.R5StarSourceBits.segment
#check Tile.Section4.Round3.R5StarSourceBits.digit
#print axioms Tile.Section4.Round3.R5StarSourceBits.digit
#check Tile.Section4.Round3.R5StarSourceBits.bKind
#print axioms Tile.Section4.Round3.R5StarSourceBits.bKind
#check Tile.Section4.Round3.R5StarSourceBits.travelKind
#print axioms Tile.Section4.Round3.R5StarSourceBits.travelKind
