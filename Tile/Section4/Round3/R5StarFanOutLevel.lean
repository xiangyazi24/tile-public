/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarFanLevel
public import Tile.Section4.Round3.R5StarCbpLevel
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! # The FAN row and the OUT row of another bay: the coupled level check

`docs/r5-m3-proof.md` §7.2 (P9, the OUT pass of bay `b'` against the delivery FAN toward `bay`).
The OUT row of bay `b'` lies one level above the FAN row (`bayFrame b' = fanFrame.shift
(0,17,bayZ b')`). The plain level check fails on same-column station cells, since the OUT
station depends on its read bit. The OUT read bit of column `a` is the FAN output toward `b'` of
column `a` (`couple`): the copied FAN bit, or the `D` digit of bay `b'` at the two phase-four
data states (`fanBay`). With that coupling the checked pair condition `pairOK` holds for every
parity, delivery bay and OUT bay (fixed literal geometry, `decide +kernel`).
-/
set_option autoImplicit false
-- Synchronous elaboration: with asynchronous proofs each `decide +kernel` declaration left about
-- 75 MB resident until the end of the file.
set_option Elab.async false
namespace Tile.Section4.Round3.R5StarFanOutLevel
open Tile.Section4.U4
open Tile.Section4.Round3.R5StarGridNodup
open Tile.Section4.Round3.R5StarFanLevel (fanLevel)
open Tile.Section4.Round3.R5StarCbpLevel (cbpLevel)

/-- The bit the FAN writes toward bay `b` in a column of read bit `bit` and state class `cls`. -/
def fanBay (b : Fin 3) (bit : Bool) (cls : Fin 3) : Bool :=
  if cls.val = 1 then FanStructuralWord.bayBit b (false, false, true)
  else if cls.val = 2 then FanStructuralWord.bayBit b (false, true, true) else bit

/-- The OUT read bit of a column is the FAN output toward bay `b`. -/
def couple (b : Fin 3) (d d' : Bits) : Bool := d'.1 == fanBay b d.1 d.2.2

/-! Each FAN/CBP pair check in parts (`pairOK_of_parts`), one declaration each: a whole pair
took 10.7 GB. -/

theorem fan_out_ok_false_0_0_same_0 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_same_1 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_same_2 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_same_3 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_same_4 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_same_5 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_rest :
    pairSameRest (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_right :
    pairRight (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0_left :
    pairLeft (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_0 :
    pairOK (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_0_0_rest
    fan_out_ok_false_0_0_right fan_out_ok_false_0_0_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_0_0_same_0, fan_out_ok_false_0_0_same_1, fan_out_ok_false_0_0_same_2,
    fan_out_ok_false_0_0_same_3, fan_out_ok_false_0_0_same_4, fan_out_ok_false_0_0_same_5]

theorem fan_out_ok_false_0_1_same_0 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_same_1 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_same_2 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_same_3 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_same_4 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_same_5 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_rest :
    pairSameRest (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_right :
    pairRight (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1_left :
    pairLeft (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_1 :
    pairOK (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_0_1_rest
    fan_out_ok_false_0_1_right fan_out_ok_false_0_1_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_0_1_same_0, fan_out_ok_false_0_1_same_1, fan_out_ok_false_0_1_same_2,
    fan_out_ok_false_0_1_same_3, fan_out_ok_false_0_1_same_4, fan_out_ok_false_0_1_same_5]

theorem fan_out_ok_false_0_2_same_0 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_same_1 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_same_2 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_same_3 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_same_4 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_same_5 :
    pairSameAt (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_rest :
    pairSameRest (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_right :
    pairRight (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2_left :
    pairLeft (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_0_2 :
    pairOK (fanLevel false 0) (cbpLevel (!false)) (FanStructuralCore.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_0_2_rest
    fan_out_ok_false_0_2_right fan_out_ok_false_0_2_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_0_2_same_0, fan_out_ok_false_0_2_same_1, fan_out_ok_false_0_2_same_2,
    fan_out_ok_false_0_2_same_3, fan_out_ok_false_0_2_same_4, fan_out_ok_false_0_2_same_5]

theorem fan_out_ok_false_1_0_same_0 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_same_1 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_same_2 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_same_3 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_same_4 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_same_5 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_rest :
    pairSameRest (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_right :
    pairRight (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0_left :
    pairLeft (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_0 :
    pairOK (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_1_0_rest
    fan_out_ok_false_1_0_right fan_out_ok_false_1_0_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_1_0_same_0, fan_out_ok_false_1_0_same_1, fan_out_ok_false_1_0_same_2,
    fan_out_ok_false_1_0_same_3, fan_out_ok_false_1_0_same_4, fan_out_ok_false_1_0_same_5]

theorem fan_out_ok_false_1_1_same_0 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_same_1 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_same_2 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_same_3 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_same_4 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_same_5 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_rest :
    pairSameRest (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_right :
    pairRight (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1_left :
    pairLeft (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_1 :
    pairOK (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_1_1_rest
    fan_out_ok_false_1_1_right fan_out_ok_false_1_1_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_1_1_same_0, fan_out_ok_false_1_1_same_1, fan_out_ok_false_1_1_same_2,
    fan_out_ok_false_1_1_same_3, fan_out_ok_false_1_1_same_4, fan_out_ok_false_1_1_same_5]

theorem fan_out_ok_false_1_2_same_0 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_same_1 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_same_2 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_same_3 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_same_4 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_same_5 :
    pairSameAt (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_rest :
    pairSameRest (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_right :
    pairRight (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2_left :
    pairLeft (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_1_2 :
    pairOK (fanLevel false 1) (cbpLevel (!false)) (FanStructuralCore.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_1_2_rest
    fan_out_ok_false_1_2_right fan_out_ok_false_1_2_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_1_2_same_0, fan_out_ok_false_1_2_same_1, fan_out_ok_false_1_2_same_2,
    fan_out_ok_false_1_2_same_3, fan_out_ok_false_1_2_same_4, fan_out_ok_false_1_2_same_5]

theorem fan_out_ok_false_2_0_same_0 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_same_1 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_same_2 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_same_3 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_same_4 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_same_5 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_rest :
    pairSameRest (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_right :
    pairRight (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0_left :
    pairLeft (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_0 :
    pairOK (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_2_0_rest
    fan_out_ok_false_2_0_right fan_out_ok_false_2_0_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_2_0_same_0, fan_out_ok_false_2_0_same_1, fan_out_ok_false_2_0_same_2,
    fan_out_ok_false_2_0_same_3, fan_out_ok_false_2_0_same_4, fan_out_ok_false_2_0_same_5]

theorem fan_out_ok_false_2_1_same_0 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_same_1 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_same_2 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_same_3 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_same_4 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_same_5 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_rest :
    pairSameRest (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_right :
    pairRight (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1_left :
    pairLeft (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_1 :
    pairOK (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_2_1_rest
    fan_out_ok_false_2_1_right fan_out_ok_false_2_1_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_2_1_same_0, fan_out_ok_false_2_1_same_1, fan_out_ok_false_2_1_same_2,
    fan_out_ok_false_2_1_same_3, fan_out_ok_false_2_1_same_4, fan_out_ok_false_2_1_same_5]

theorem fan_out_ok_false_2_2_same_0 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_same_1 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_same_2 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_same_3 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_same_4 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_same_5 :
    pairSameAt (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_rest :
    pairSameRest (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_right :
    pairRight (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2_left :
    pairLeft (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_false_2_2 :
    pairOK (fanLevel false 2) (cbpLevel (!false)) (FanStructuralCore.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_2_2_rest
    fan_out_ok_false_2_2_right fan_out_ok_false_2_2_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_2_2_same_0, fan_out_ok_false_2_2_same_1, fan_out_ok_false_2_2_same_2,
    fan_out_ok_false_2_2_same_3, fan_out_ok_false_2_2_same_4, fan_out_ok_false_2_2_same_5]

theorem fan_out_ok_true_0_0_same_0 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_same_1 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_same_2 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_same_3 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_same_4 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_same_5 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_rest :
    pairSameRest (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_right :
    pairRight (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0_left :
    pairLeft (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_0 : pairOK (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_0_0_rest
    fan_out_ok_true_0_0_right fan_out_ok_true_0_0_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_0_0_same_0, fan_out_ok_true_0_0_same_1, fan_out_ok_true_0_0_same_2,
    fan_out_ok_true_0_0_same_3, fan_out_ok_true_0_0_same_4, fan_out_ok_true_0_0_same_5]

theorem fan_out_ok_true_0_1_same_0 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_same_1 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_same_2 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_same_3 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_same_4 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_same_5 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_rest :
    pairSameRest (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_right :
    pairRight (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1_left :
    pairLeft (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_1 : pairOK (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_0_1_rest
    fan_out_ok_true_0_1_right fan_out_ok_true_0_1_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_0_1_same_0, fan_out_ok_true_0_1_same_1, fan_out_ok_true_0_1_same_2,
    fan_out_ok_true_0_1_same_3, fan_out_ok_true_0_1_same_4, fan_out_ok_true_0_1_same_5]

theorem fan_out_ok_true_0_2_same_0 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_same_1 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_same_2 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_same_3 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_same_4 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_same_5 :
    pairSameAt (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_rest :
    pairSameRest (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_right :
    pairRight (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2_left :
    pairLeft (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_0_2 : pairOK (fanLevel true 0) (cbpLevel (!true)) (FanStructuralCore.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_0_2_rest
    fan_out_ok_true_0_2_right fan_out_ok_true_0_2_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_0_2_same_0, fan_out_ok_true_0_2_same_1, fan_out_ok_true_0_2_same_2,
    fan_out_ok_true_0_2_same_3, fan_out_ok_true_0_2_same_4, fan_out_ok_true_0_2_same_5]

theorem fan_out_ok_true_1_0_same_0 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_same_1 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_same_2 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_same_3 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_same_4 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_same_5 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_rest :
    pairSameRest (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_right :
    pairRight (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0_left :
    pairLeft (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_0 : pairOK (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_1_0_rest
    fan_out_ok_true_1_0_right fan_out_ok_true_1_0_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_1_0_same_0, fan_out_ok_true_1_0_same_1, fan_out_ok_true_1_0_same_2,
    fan_out_ok_true_1_0_same_3, fan_out_ok_true_1_0_same_4, fan_out_ok_true_1_0_same_5]

theorem fan_out_ok_true_1_1_same_0 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_same_1 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_same_2 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_same_3 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_same_4 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_same_5 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_rest :
    pairSameRest (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_right :
    pairRight (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1_left :
    pairLeft (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_1 : pairOK (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_1_1_rest
    fan_out_ok_true_1_1_right fan_out_ok_true_1_1_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_1_1_same_0, fan_out_ok_true_1_1_same_1, fan_out_ok_true_1_1_same_2,
    fan_out_ok_true_1_1_same_3, fan_out_ok_true_1_1_same_4, fan_out_ok_true_1_1_same_5]

theorem fan_out_ok_true_1_2_same_0 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_same_1 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_same_2 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_same_3 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_same_4 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_same_5 :
    pairSameAt (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_rest :
    pairSameRest (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_right :
    pairRight (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2_left :
    pairLeft (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_1_2 : pairOK (fanLevel true 1) (cbpLevel (!true)) (FanStructuralCore.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_1_2_rest
    fan_out_ok_true_1_2_right fan_out_ok_true_1_2_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_1_2_same_0, fan_out_ok_true_1_2_same_1, fan_out_ok_true_1_2_same_2,
    fan_out_ok_true_1_2_same_3, fan_out_ok_true_1_2_same_4, fan_out_ok_true_1_2_same_5]

theorem fan_out_ok_true_2_0_same_0 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_same_1 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_same_2 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_same_3 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_same_4 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_same_5 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) (couple 0)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_rest :
    pairSameRest (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_right :
    pairRight (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0_left :
    pairLeft (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_0 : pairOK (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_2_0_rest
    fan_out_ok_true_2_0_right fan_out_ok_true_2_0_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_2_0_same_0, fan_out_ok_true_2_0_same_1, fan_out_ok_true_2_0_same_2,
    fan_out_ok_true_2_0_same_3, fan_out_ok_true_2_0_same_4, fan_out_ok_true_2_0_same_5]

theorem fan_out_ok_true_2_1_same_0 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_same_1 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_same_2 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_same_3 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_same_4 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_same_5 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) (couple 1)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_rest :
    pairSameRest (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_right :
    pairRight (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1_left :
    pairLeft (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_1 : pairOK (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_2_1_rest
    fan_out_ok_true_2_1_right fan_out_ok_true_2_1_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_2_1_same_0, fan_out_ok_true_2_1_same_1, fan_out_ok_true_2_1_same_2,
    fan_out_ok_true_2_1_same_3, fan_out_ok_true_2_1_same_4, fan_out_ok_true_2_1_same_5]

theorem fan_out_ok_true_2_2_same_0 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_same_1 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_same_2 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (false, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_same_3 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 0) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_same_4 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 1) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_same_5 :
    pairSameAt (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) (couple 2)
    (true, false, 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_rest :
    pairSameRest (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_right :
    pairRight (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2_left :
    pairLeft (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2) = true := by
  decide +kernel

theorem fan_out_ok_true_2_2 : pairOK (fanLevel true 2) (cbpLevel (!true)) (FanStructuralCore.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_2_2_rest
    fan_out_ok_true_2_2_right fan_out_ok_true_2_2_left
  simp only [fanLevel, R5StarFanLevel.fanDom, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_2_2_same_0, fan_out_ok_true_2_2_same_1, fan_out_ok_true_2_2_same_2,
    fan_out_ok_true_2_2_same_3, fan_out_ok_true_2_2_same_4, fan_out_ok_true_2_2_same_5]

/-- **The coupled FAN/OUT level check.** -/
theorem fan_out_ok (p : Bool) (bay b : Fin 3) :
    pairOK (fanLevel p bay) (cbpLevel (!p)) (FanStructuralCore.bayZ b) (couple b) = true := by
  cases p <;> fin_cases bay <;> fin_cases b
  · exact fan_out_ok_false_0_0
  · exact fan_out_ok_false_0_1
  · exact fan_out_ok_false_0_2
  · exact fan_out_ok_false_1_0
  · exact fan_out_ok_false_1_1
  · exact fan_out_ok_false_1_2
  · exact fan_out_ok_false_2_0
  · exact fan_out_ok_false_2_1
  · exact fan_out_ok_false_2_2
  · exact fan_out_ok_true_0_0
  · exact fan_out_ok_true_0_1
  · exact fan_out_ok_true_0_2
  · exact fan_out_ok_true_1_0
  · exact fan_out_ok_true_1_1
  · exact fan_out_ok_true_1_2
  · exact fan_out_ok_true_2_0
  · exact fan_out_ok_true_2_1
  · exact fan_out_ok_true_2_2

end Tile.Section4.Round3.R5StarFanOutLevel

#print axioms Tile.Section4.Round3.R5StarFanOutLevel.fan_out_ok
