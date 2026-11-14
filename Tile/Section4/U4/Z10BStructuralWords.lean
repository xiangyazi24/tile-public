/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.CarriedWord

@[expose] public section


/-! Import-clean physical encoding of the existing CarriedWord grammar.
The ABI is the enc/encF definition above its generated-driver import boundary.
The old fixture is seedgen.word_of(1,0); privateContent is the semantic state
after the two source travel passes in q6ser_direct_drop_gate.delivered_word.
Neither source word is a generated literal or a stock enumeration. -/
set_option autoImplicit false
namespace Tile.Section4.U4.Z10BStructuralWords
open Tile.Section4.Round3.CarriedWord

/-- Physical ABI encoding of the existing semantic symbols, including the
paired counter symbol's two consecutive six-bit digits. -/
def sourceSymBits : Sym → List Bool
  | .D x => [false,true,false,true,x,false]
  | .cnt b a => [false,false,false,false,b,false,false,false,false,false,a,false]
  | .S star => [false,false,false,true,star,false]
  | .B star dag => [false,false,true,true,star,dag]
  | .SEG live => [false,true,false,false,live,false]
  | .flag m em t => [true,decide (m ≠ .n),decide (m = .f),em,t,false]
  | .P x => [false,false,false,false,x,false]
  | .E => [false,false,true,false,false,false]

/-- Old B0 source: one all-equal target tile, first live side, turn zero. -/
def oldWord : List Bool := true ::
  ([.D false,.D false,.B false false,.B false false,
    .SEG true,.flag .f false false,.SEG false,.flag .f false false,
    .SEG false,.flag .f false false,.SEG false,.flag .f false false,.E] : List Sym).flatMap sourceSymBits

/-- Post-two-pass private source content. Counter2 retains pristine value1;
all working digits vanish. The sole target tile has flags f,n,f,n. -/
def privateContent : Content where
  n := 1
  dig := (false,false)
  cb := (List.range 15).map fun i => [(i == 1,false),(false,false)]
  tab := fun _ side => [if side.val % 2 = 0 then .f else .n]
  probe := [false,false,true]

/-- The travel terminal pass clears the only star; LIVE stays on side0. -/
def privateMarks : Marks where
  sstar := none
  bstar := none
  bdag := none
  live := some (1,0)
  em := none
  t := none

/-- Complete private source ABI word, retaining the leading synchronization bit. -/
def privateWord : List Bool :=
  true :: (render privateContent privateMarks).flatMap sourceSymBits

private theorem oldWord_length : oldWord.length = 79 := by decide +kernel
private theorem privateWord_length : privateWord.length = 565 := by decide +kernel
#print axioms oldWord_length
#print axioms privateWord_length
end Tile.Section4.U4.Z10BStructuralWords
