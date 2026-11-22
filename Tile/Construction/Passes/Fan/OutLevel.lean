/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.Level
public import Tile.Construction.Passes.Cbp.Level
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! # The FAN row and the OUT row of another bay: the coupled level check

`docs/r5-m3-proof.md` §7.2 (P9, the OUT pass of bay `b'` against the delivery FAN toward `bay`).
The OUT row of bay `b'` lies one level above the FAN row (`bayFrame b' = fanFrame.shift
(0,17,bayZ b')`). The plain level check fails on same-column station cells, since the OUT
station depends on its read bit. The OUT read bit of column `a` is the FAN output toward `b'` of
column `a` (`couple`): the copied FAN bit, or the `D` digit of bay `b'` at the two phase-four
data states (`fanBay`). With that coupling the checked pair condition `pairOK` holds for every
parity, delivery bay and OUT bay. Each part is closed by `fan_out_close`: the FAN components by
their corner covers (`Tile.Construction.Passes.Fan.Level.Boxes`), the CBP components by their runs,
compared box by box.
-/
set_option autoImplicit false
-- Synchronous elaboration: with asynchronous proofs each kernel-checked part left about
-- 75 MB resident until the end of the file.
set_option Elab.async false
namespace Tile.Construction.Passes.Fan.OutLevel
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Fan.Level (fanLevel)
open Tile.Construction.Passes.Cbp.Level (cbpLevel cbpGeom)

/-- The bit the FAN writes toward bay `b` in a column of read bit `bit` and state class `cls`. -/
def fanBay (b : Fin 3) (bit : Bool) (cls : Fin 3) : Bool :=
  if cls.val = 1 then Tile.Construction.Passes.Fan.StructuralWord.bayBit b (false, false, true)
  else if cls.val = 2 then Tile.Construction.Passes.Fan.StructuralWord.bayBit b (false, true, true)
                              else bit

/-- The OUT read bit of a column is the FAN output toward bay `b`. -/
def couple (b : Fin 3) (d d' : Bits) : Bool := d'.1 == fanBay b d.1 d.2.2

open Tile.Construction.Passes.Fan.Level.Boxes renaming
  cover_S → fanCoverS, cover_Fst → fanCoverFst,
  cover_NL → fanCoverNL, cover_Lst → fanCoverLst in
open Tile.Construction.Passes.Cbp.Level.Boxes renaming
  cover_S → cbpCoverS, cover_Fst → cbpCoverFst,
  cover_NL → cbpCoverNL, cover_Lst → cbpCoverLst in
/-- One cover for a component. Reducible matching only, so a CBP component never unfolds against a
FAN cover lemma. Both families use their structural corner covers.
The lemmas are opened for the macro under short names: a dotted name in a macro body is
resolved again at every use, and this macro runs twice in every `disjB` conjunct. -/
macro "fan_out_cover" : tactic => `(tactic| first
  | with_reducible exact fanCoverS _ _ _
  | with_reducible exact fanCoverFst _ _
  | with_reducible exact fanCoverNL _ _
  | with_reducible exact fanCoverLst _ _
  | with_reducible exact cbpCoverS _ _
  | with_reducible exact cbpCoverFst _
  | with_reducible exact cbpCoverNL _
  | with_reducible exact cbpCoverLst _)

open Tile.Construction.Passes.Fan.Level (fanDom) in
open Tile.Construction.Passes.Fan.Level.Boxes renaming
  fanLevel_dom → fanLevelDom, disjB_of_covers → fanDisjB in
open Tile.Construction.Passes.Cbp.Level (cbpGeom_eq cbpLevel_dom cbpDom) in
/-- Close one part of a FAN/CBP pair check by box comparisons of covers. -/
macro "fan_out_close" : tactic => `(tactic| (
  simp only [pairSameAt, pairSameRest, pairRight, pairLeft, cbpGeom_eq,
    Bool.and_eq_true, List.all_cons,
    List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq,
    fanLevelDom, fanDom, cbpLevel_dom, cbpDom]
  repeat' apply And.intro
  all_goals first
    | exact fanDisjB (by fan_out_cover) (by fan_out_cover) (by decide +kernel)
    | (left; decide +kernel)
    | (right; exact fanDisjB (by fan_out_cover) (by fan_out_cover) (by decide +kernel))
    ))

/-! ## A `pairLeft` part in smaller declarations

The first `pairLeft` part of each FAN parity (bay `0`) pays the kernel work of every box comparison
of the left pair; the parts for bays `1` and `2` state the same comparisons (`pairLeft` reads no
`Fst` of the FAN level) and reuse them. In one declaration that work exceeded the default
heartbeats, so the bay-`0` parts are split by the conjuncts of `pairLeft`, one FAN or CBP column bit
per declaration, and reassembled by `pairLeft_of`. The parts of FAN levels `1` and `2` are split the
same way, both parities: unsplit they passed only on work left by earlier declarations (true level
`1` exceeded the heartbeats in check fup7m-c3; once it was split, true level `2` did in
fup7m-c4). -/

theorem pairLeft_of {D D' : LevelData} {dz : ℤ}
    (hA : (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V (-1) dz)) = true)
    (hB : (D.dom.all fun d => disjB (D.S d) D'.NL (V (-1) dz) && disjB (D.S d) D'.Fst (V (-1) dz)) =
        true)
    (hC : (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V (-1) dz) &&
        disjB D.NL (D'.S d') (V (-1) dz)) = true)
    (hX : (disjB D.Lst D'.NL (V (-1) dz) && disjB D.Lst D'.Fst (V (-1) dz) &&
        disjB D.NL D'.NL (V (-1) dz) &&
      disjB D.NL D'.Fst (V (-1) dz)) = true) :
    pairLeft D D' dz = true := by
  unfold pairLeft
  rw [hA, hB, hC]
  exact hX

theorem all_fanDom {P : Bits → Bool} (h0 : P (false, false, 0) = true)
    (h1 : P (false, false, 1) = true)
    (h2 : P (false, false, 2) = true) (h3 : P (true, false, 0) = true)
        (h4 : P (true, false, 1) = true)
    (h5 : P (true, false, 2) = true) : Tile.Construction.Passes.Fan.Level.fanDom.all P = true := by
  unfold Tile.Construction.Passes.Fan.Level.fanDom
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, Bool.and_true]

theorem all_cbpDom {P : Bits → Bool} (h0 : P (false, false, 0) = true)
    (h1 : P (false, true, 0) = true)
    (h2 : P (true, false, 0) = true) (h3 : P (true, true, 0) = true) :
        Tile.Construction.Passes.Cbp.Level.cbpDom.all P = true := by
  unfold Tile.Construction.Passes.Cbp.Level.cbpDom
  simp only [List.all_cons, List.all_nil, h0, h1, h2, h3, Bool.and_true]

/-! Each FAN/CBP pair check in parts (`pairOK_of_parts`), one declaration each: a whole pair
took 10.7 GB. -/

theorem fan_out_ok_false_0_0_same_0 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_same_1 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_same_2 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_same_3 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_same_4 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_same_5 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_rest :
    pairSameRest (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_false_0_0_right :
    pairRight (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftB_0 :
    (disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftB_1 :
    (disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftB_2 :
    (disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftB_3 :
    (disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftB_4 :
    (disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftB_5 :
    (disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftC_0 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftC_1 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftC_2 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftC_3 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_leftX :
    (disjB (fanLevel false 0).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
        disjB (fanLevel false 0).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 0).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel false 0).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_0_left :
    pairLeft (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true :=
  pairLeft_of (D := (fanLevel false 0)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 0)
    (all_fanDom fan_out_ok_false_0_0_leftA_0 fan_out_ok_false_0_0_leftA_1
      fan_out_ok_false_0_0_leftA_2 fan_out_ok_false_0_0_leftA_3 fan_out_ok_false_0_0_leftA_4
      fan_out_ok_false_0_0_leftA_5)
    (all_fanDom fan_out_ok_false_0_0_leftB_0 fan_out_ok_false_0_0_leftB_1
      fan_out_ok_false_0_0_leftB_2 fan_out_ok_false_0_0_leftB_3 fan_out_ok_false_0_0_leftB_4
      fan_out_ok_false_0_0_leftB_5)
    (all_cbpDom fan_out_ok_false_0_0_leftC_0 fan_out_ok_false_0_0_leftC_1
      fan_out_ok_false_0_0_leftC_2 fan_out_ok_false_0_0_leftC_3)
    fan_out_ok_false_0_0_leftX

theorem fan_out_ok_false_0_0 :
    pairOK (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_0_0_rest
    fan_out_ok_false_0_0_right fan_out_ok_false_0_0_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_0_0_same_0, fan_out_ok_false_0_0_same_1, fan_out_ok_false_0_0_same_2,
    fan_out_ok_false_0_0_same_3, fan_out_ok_false_0_0_same_4, fan_out_ok_false_0_0_same_5]

theorem fan_out_ok_false_0_1_same_0 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_same_1 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_same_2 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_same_3 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_same_4 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_same_5 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_rest :
    pairSameRest (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_false_0_1_right :
    pairRight (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftB_0 :
    (disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftB_1 :
    (disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftB_2 :
    (disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftB_3 :
    (disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftB_4 :
    (disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftB_5 :
    (disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftC_0 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftC_1 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftC_2 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftC_3 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_leftX :
    (disjB (fanLevel false 0).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
        disjB (fanLevel false 0).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 0).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel false 0).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_1_left :
    pairLeft (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true :=
  pairLeft_of (D := (fanLevel false 0)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 1)
    (all_fanDom fan_out_ok_false_0_1_leftA_0 fan_out_ok_false_0_1_leftA_1
      fan_out_ok_false_0_1_leftA_2 fan_out_ok_false_0_1_leftA_3 fan_out_ok_false_0_1_leftA_4
      fan_out_ok_false_0_1_leftA_5)
    (all_fanDom fan_out_ok_false_0_1_leftB_0 fan_out_ok_false_0_1_leftB_1
      fan_out_ok_false_0_1_leftB_2 fan_out_ok_false_0_1_leftB_3 fan_out_ok_false_0_1_leftB_4
      fan_out_ok_false_0_1_leftB_5)
    (all_cbpDom fan_out_ok_false_0_1_leftC_0 fan_out_ok_false_0_1_leftC_1
      fan_out_ok_false_0_1_leftC_2 fan_out_ok_false_0_1_leftC_3)
    fan_out_ok_false_0_1_leftX

theorem fan_out_ok_false_0_1 :
    pairOK (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_0_1_rest
    fan_out_ok_false_0_1_right fan_out_ok_false_0_1_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_0_1_same_0, fan_out_ok_false_0_1_same_1, fan_out_ok_false_0_1_same_2,
    fan_out_ok_false_0_1_same_3, fan_out_ok_false_0_1_same_4, fan_out_ok_false_0_1_same_5]

theorem fan_out_ok_false_0_2_same_0 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_same_1 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_same_2 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_same_3 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_same_4 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_same_5 :
    pairSameAt (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_rest :
    pairSameRest (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_false_0_2_right :
    pairRight (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 0).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftB_0 :
    (disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftB_1 :
    (disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftB_2 :
    (disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftB_3 :
    (disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftB_4 :
    (disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftB_5 :
    (disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 0).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftC_0 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftC_1 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftC_2 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftC_3 :
    (disjB (fanLevel false 0).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_leftX :
    (disjB (fanLevel false 0).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
        disjB (fanLevel false 0).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 0).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel false 0).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_0_2_left :
    pairLeft (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true :=
  pairLeft_of (D := (fanLevel false 0)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 2)
    (all_fanDom fan_out_ok_false_0_2_leftA_0 fan_out_ok_false_0_2_leftA_1
      fan_out_ok_false_0_2_leftA_2 fan_out_ok_false_0_2_leftA_3 fan_out_ok_false_0_2_leftA_4
      fan_out_ok_false_0_2_leftA_5)
    (all_fanDom fan_out_ok_false_0_2_leftB_0 fan_out_ok_false_0_2_leftB_1
      fan_out_ok_false_0_2_leftB_2 fan_out_ok_false_0_2_leftB_3 fan_out_ok_false_0_2_leftB_4
      fan_out_ok_false_0_2_leftB_5)
    (all_cbpDom fan_out_ok_false_0_2_leftC_0 fan_out_ok_false_0_2_leftC_1
      fan_out_ok_false_0_2_leftC_2 fan_out_ok_false_0_2_leftC_3)
    fan_out_ok_false_0_2_leftX

theorem fan_out_ok_false_0_2 :
    pairOK (fanLevel false 0) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_0_2_rest
    fan_out_ok_false_0_2_right fan_out_ok_false_0_2_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_0_2_same_0, fan_out_ok_false_0_2_same_1, fan_out_ok_false_0_2_same_2,
    fan_out_ok_false_0_2_same_3, fan_out_ok_false_0_2_same_4, fan_out_ok_false_0_2_same_5]

theorem fan_out_ok_false_1_0_same_0 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_same_1 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_same_2 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_same_3 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_same_4 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_same_5 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_rest :
    pairSameRest (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_false_1_0_right :
    pairRight (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftB_0 :
    (disjB ((fanLevel false 1).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 1).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftB_1 :
    (disjB ((fanLevel false 1).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 1).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftB_2 :
    (disjB ((fanLevel false 1).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 1).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftB_3 :
    (disjB ((fanLevel false 1).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 1).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftB_4 :
    (disjB ((fanLevel false 1).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 1).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftB_5 :
    (disjB ((fanLevel false 1).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 1).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftC_0 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftC_1 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftC_2 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftC_3 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_leftX :
    (disjB (fanLevel false 1).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
        disjB (fanLevel false 1).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 1).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel false 1).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_0_left :
    pairLeft (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true :=
  pairLeft_of (D := (fanLevel false 1)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 0)
    (all_fanDom fan_out_ok_false_1_0_leftA_0 fan_out_ok_false_1_0_leftA_1
      fan_out_ok_false_1_0_leftA_2 fan_out_ok_false_1_0_leftA_3 fan_out_ok_false_1_0_leftA_4
      fan_out_ok_false_1_0_leftA_5)
    (all_fanDom fan_out_ok_false_1_0_leftB_0 fan_out_ok_false_1_0_leftB_1
      fan_out_ok_false_1_0_leftB_2 fan_out_ok_false_1_0_leftB_3 fan_out_ok_false_1_0_leftB_4
      fan_out_ok_false_1_0_leftB_5)
    (all_cbpDom fan_out_ok_false_1_0_leftC_0 fan_out_ok_false_1_0_leftC_1
      fan_out_ok_false_1_0_leftC_2 fan_out_ok_false_1_0_leftC_3)
    fan_out_ok_false_1_0_leftX

theorem fan_out_ok_false_1_0 :
    pairOK (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_1_0_rest
    fan_out_ok_false_1_0_right fan_out_ok_false_1_0_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_1_0_same_0, fan_out_ok_false_1_0_same_1, fan_out_ok_false_1_0_same_2,
    fan_out_ok_false_1_0_same_3, fan_out_ok_false_1_0_same_4, fan_out_ok_false_1_0_same_5]

theorem fan_out_ok_false_1_1_same_0 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_same_1 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_same_2 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_same_3 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_same_4 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_same_5 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_rest :
    pairSameRest (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_false_1_1_right :
    pairRight (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftB_0 :
    (disjB ((fanLevel false 1).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 1).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftB_1 :
    (disjB ((fanLevel false 1).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 1).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftB_2 :
    (disjB ((fanLevel false 1).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 1).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftB_3 :
    (disjB ((fanLevel false 1).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 1).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftB_4 :
    (disjB ((fanLevel false 1).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 1).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftB_5 :
    (disjB ((fanLevel false 1).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 1).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftC_0 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftC_1 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftC_2 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftC_3 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_leftX :
    (disjB (fanLevel false 1).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
        disjB (fanLevel false 1).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 1).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel false 1).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_1_left :
    pairLeft (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true :=
  pairLeft_of (D := (fanLevel false 1)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 1)
    (all_fanDom fan_out_ok_false_1_1_leftA_0 fan_out_ok_false_1_1_leftA_1
      fan_out_ok_false_1_1_leftA_2 fan_out_ok_false_1_1_leftA_3 fan_out_ok_false_1_1_leftA_4
      fan_out_ok_false_1_1_leftA_5)
    (all_fanDom fan_out_ok_false_1_1_leftB_0 fan_out_ok_false_1_1_leftB_1
      fan_out_ok_false_1_1_leftB_2 fan_out_ok_false_1_1_leftB_3 fan_out_ok_false_1_1_leftB_4
      fan_out_ok_false_1_1_leftB_5)
    (all_cbpDom fan_out_ok_false_1_1_leftC_0 fan_out_ok_false_1_1_leftC_1
      fan_out_ok_false_1_1_leftC_2 fan_out_ok_false_1_1_leftC_3)
    fan_out_ok_false_1_1_leftX

theorem fan_out_ok_false_1_1 :
    pairOK (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_1_1_rest
    fan_out_ok_false_1_1_right fan_out_ok_false_1_1_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_1_1_same_0, fan_out_ok_false_1_1_same_1, fan_out_ok_false_1_1_same_2,
    fan_out_ok_false_1_1_same_3, fan_out_ok_false_1_1_same_4, fan_out_ok_false_1_1_same_5]

theorem fan_out_ok_false_1_2_same_0 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_same_1 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_same_2 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_same_3 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_same_4 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_same_5 :
    pairSameAt (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_rest :
    pairSameRest (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_false_1_2_right :
    pairRight (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 1).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftB_0 :
    (disjB ((fanLevel false 1).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 1).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftB_1 :
    (disjB ((fanLevel false 1).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 1).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftB_2 :
    (disjB ((fanLevel false 1).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 1).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftB_3 :
    (disjB ((fanLevel false 1).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 1).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftB_4 :
    (disjB ((fanLevel false 1).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 1).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftB_5 :
    (disjB ((fanLevel false 1).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 1).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftC_0 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftC_1 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftC_2 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftC_3 :
    (disjB (fanLevel false 1).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 1).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_leftX :
    (disjB (fanLevel false 1).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
        disjB (fanLevel false 1).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 1).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel false 1).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_1_2_left :
    pairLeft (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true :=
  pairLeft_of (D := (fanLevel false 1)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 2)
    (all_fanDom fan_out_ok_false_1_2_leftA_0 fan_out_ok_false_1_2_leftA_1
      fan_out_ok_false_1_2_leftA_2 fan_out_ok_false_1_2_leftA_3 fan_out_ok_false_1_2_leftA_4
      fan_out_ok_false_1_2_leftA_5)
    (all_fanDom fan_out_ok_false_1_2_leftB_0 fan_out_ok_false_1_2_leftB_1
      fan_out_ok_false_1_2_leftB_2 fan_out_ok_false_1_2_leftB_3 fan_out_ok_false_1_2_leftB_4
      fan_out_ok_false_1_2_leftB_5)
    (all_cbpDom fan_out_ok_false_1_2_leftC_0 fan_out_ok_false_1_2_leftC_1
      fan_out_ok_false_1_2_leftC_2 fan_out_ok_false_1_2_leftC_3)
    fan_out_ok_false_1_2_leftX

theorem fan_out_ok_false_1_2 :
    pairOK (fanLevel false 1) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_1_2_rest
    fan_out_ok_false_1_2_right fan_out_ok_false_1_2_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_1_2_same_0, fan_out_ok_false_1_2_same_1, fan_out_ok_false_1_2_same_2,
    fan_out_ok_false_1_2_same_3, fan_out_ok_false_1_2_same_4, fan_out_ok_false_1_2_same_5]

theorem fan_out_ok_false_2_0_same_0 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_same_1 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_same_2 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_same_3 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_same_4 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_same_5 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_rest :
    pairSameRest (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_false_2_0_right :
    pairRight (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftB_0 :
    (disjB ((fanLevel false 2).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 2).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftB_1 :
    (disjB ((fanLevel false 2).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 2).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftB_2 :
    (disjB ((fanLevel false 2).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 2).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftB_3 :
    (disjB ((fanLevel false 2).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 2).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftB_4 :
    (disjB ((fanLevel false 2).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 2).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftB_5 :
    (disjB ((fanLevel false 2).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel false 2).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftC_0 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftC_1 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftC_2 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftC_3 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_leftX :
    (disjB (fanLevel false 2).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
        disjB (fanLevel false 2).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel false 2).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel false 2).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_0_left :
    pairLeft (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true :=
  pairLeft_of (D := (fanLevel false 2)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 0)
    (all_fanDom fan_out_ok_false_2_0_leftA_0 fan_out_ok_false_2_0_leftA_1
      fan_out_ok_false_2_0_leftA_2 fan_out_ok_false_2_0_leftA_3 fan_out_ok_false_2_0_leftA_4
      fan_out_ok_false_2_0_leftA_5)
    (all_fanDom fan_out_ok_false_2_0_leftB_0 fan_out_ok_false_2_0_leftB_1
      fan_out_ok_false_2_0_leftB_2 fan_out_ok_false_2_0_leftB_3 fan_out_ok_false_2_0_leftB_4
      fan_out_ok_false_2_0_leftB_5)
    (all_cbpDom fan_out_ok_false_2_0_leftC_0 fan_out_ok_false_2_0_leftC_1
      fan_out_ok_false_2_0_leftC_2 fan_out_ok_false_2_0_leftC_3)
    fan_out_ok_false_2_0_leftX

theorem fan_out_ok_false_2_0 :
    pairOK (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_2_0_rest
    fan_out_ok_false_2_0_right fan_out_ok_false_2_0_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_2_0_same_0, fan_out_ok_false_2_0_same_1, fan_out_ok_false_2_0_same_2,
    fan_out_ok_false_2_0_same_3, fan_out_ok_false_2_0_same_4, fan_out_ok_false_2_0_same_5]

theorem fan_out_ok_false_2_1_same_0 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_same_1 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_same_2 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_same_3 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_same_4 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_same_5 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_rest :
    pairSameRest (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_false_2_1_right :
    pairRight (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftB_0 :
    (disjB ((fanLevel false 2).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 2).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftB_1 :
    (disjB ((fanLevel false 2).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 2).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftB_2 :
    (disjB ((fanLevel false 2).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 2).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftB_3 :
    (disjB ((fanLevel false 2).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 2).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftB_4 :
    (disjB ((fanLevel false 2).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 2).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftB_5 :
    (disjB ((fanLevel false 2).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel false 2).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftC_0 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftC_1 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftC_2 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftC_3 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_leftX :
    (disjB (fanLevel false 2).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
        disjB (fanLevel false 2).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel false 2).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel false 2).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_1_left :
    pairLeft (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true :=
  pairLeft_of (D := (fanLevel false 2)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 1)
    (all_fanDom fan_out_ok_false_2_1_leftA_0 fan_out_ok_false_2_1_leftA_1
      fan_out_ok_false_2_1_leftA_2 fan_out_ok_false_2_1_leftA_3 fan_out_ok_false_2_1_leftA_4
      fan_out_ok_false_2_1_leftA_5)
    (all_fanDom fan_out_ok_false_2_1_leftB_0 fan_out_ok_false_2_1_leftB_1
      fan_out_ok_false_2_1_leftB_2 fan_out_ok_false_2_1_leftB_3 fan_out_ok_false_2_1_leftB_4
      fan_out_ok_false_2_1_leftB_5)
    (all_cbpDom fan_out_ok_false_2_1_leftC_0 fan_out_ok_false_2_1_leftC_1
      fan_out_ok_false_2_1_leftC_2 fan_out_ok_false_2_1_leftC_3)
    fan_out_ok_false_2_1_leftX

theorem fan_out_ok_false_2_1 :
    pairOK (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_2_1_rest
    fan_out_ok_false_2_1_right fan_out_ok_false_2_1_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_2_1_same_0, fan_out_ok_false_2_1_same_1, fan_out_ok_false_2_1_same_2,
    fan_out_ok_false_2_1_same_3, fan_out_ok_false_2_1_same_4, fan_out_ok_false_2_1_same_5]

theorem fan_out_ok_false_2_2_same_0 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_same_1 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_same_2 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_same_3 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_same_4 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_same_5 :
    pairSameAt (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_rest :
    pairSameRest (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_false_2_2_right :
    pairRight (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftA_0 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftA_1 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftA_2 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (false, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftA_3 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 0))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftA_4 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 1))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftA_5 :
    ((cbpGeom (!false)).dom.all fun d' => disjB ((fanLevel false 2).S (true, false, 2))
        ((cbpGeom (!false)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftB_0 :
    (disjB ((fanLevel false 2).S (false, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 2).S (false, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftB_1 :
    (disjB ((fanLevel false 2).S (false, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 2).S (false, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftB_2 :
    (disjB ((fanLevel false 2).S (false, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 2).S (false, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftB_3 :
    (disjB ((fanLevel false 2).S (true, false, 0)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 2).S (true, false, 0)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftB_4 :
    (disjB ((fanLevel false 2).S (true, false, 1)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 2).S (true, false, 1)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftB_5 :
    (disjB ((fanLevel false 2).S (true, false, 2)) (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel false 2).S (true, false, 2)) (cbpGeom (!false)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftC_0 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftC_1 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftC_2 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftC_3 :
    (disjB (fanLevel false 2).Lst ((cbpGeom (!false)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 2).NL ((cbpGeom (!false)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_leftX :
    (disjB (fanLevel false 2).Lst (cbpGeom (!false)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
        disjB (fanLevel false 2).Lst (cbpGeom (!false)).Fst
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel false 2).NL (cbpGeom (!false)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel false 2).NL
          (cbpGeom (!false)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_false_2_2_left :
    pairLeft (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true :=
  pairLeft_of (D := (fanLevel false 2)) (D' := (cbpGeom (!false)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 2)
    (all_fanDom fan_out_ok_false_2_2_leftA_0 fan_out_ok_false_2_2_leftA_1
      fan_out_ok_false_2_2_leftA_2 fan_out_ok_false_2_2_leftA_3 fan_out_ok_false_2_2_leftA_4
      fan_out_ok_false_2_2_leftA_5)
    (all_fanDom fan_out_ok_false_2_2_leftB_0 fan_out_ok_false_2_2_leftB_1
      fan_out_ok_false_2_2_leftB_2 fan_out_ok_false_2_2_leftB_3 fan_out_ok_false_2_2_leftB_4
      fan_out_ok_false_2_2_leftB_5)
    (all_cbpDom fan_out_ok_false_2_2_leftC_0 fan_out_ok_false_2_2_leftC_1
      fan_out_ok_false_2_2_leftC_2 fan_out_ok_false_2_2_leftC_3)
    fan_out_ok_false_2_2_leftX

theorem fan_out_ok_false_2_2 :
    pairOK (fanLevel false 2) (cbpGeom (!false)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_false_2_2_rest
    fan_out_ok_false_2_2_right fan_out_ok_false_2_2_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_false_2_2_same_0, fan_out_ok_false_2_2_same_1, fan_out_ok_false_2_2_same_2,
    fan_out_ok_false_2_2_same_3, fan_out_ok_false_2_2_same_4, fan_out_ok_false_2_2_same_5]

theorem fan_out_ok_true_0_0_same_0 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_same_1 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_same_2 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_same_3 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_same_4 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_same_5 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_rest :
    pairSameRest (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_true_0_0_right :
    pairRight (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftB_0 :
    (disjB ((fanLevel true 0).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 0).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftB_1 :
    (disjB ((fanLevel true 0).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 0).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftB_2 :
    (disjB ((fanLevel true 0).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 0).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftB_3 :
    (disjB ((fanLevel true 0).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 0).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftB_4 :
    (disjB ((fanLevel true 0).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 0).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftB_5 :
    (disjB ((fanLevel true 0).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 0).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftC_0 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftC_1 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftC_2 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftC_3 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_leftX :
    (disjB (fanLevel true 0).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel true 0).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 0).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel true 0).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_0_left :
    pairLeft (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true :=
  pairLeft_of (D := (fanLevel true 0)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 0)
    (all_fanDom fan_out_ok_true_0_0_leftA_0 fan_out_ok_true_0_0_leftA_1 fan_out_ok_true_0_0_leftA_2
      fan_out_ok_true_0_0_leftA_3 fan_out_ok_true_0_0_leftA_4 fan_out_ok_true_0_0_leftA_5)
    (all_fanDom fan_out_ok_true_0_0_leftB_0 fan_out_ok_true_0_0_leftB_1 fan_out_ok_true_0_0_leftB_2
      fan_out_ok_true_0_0_leftB_3 fan_out_ok_true_0_0_leftB_4 fan_out_ok_true_0_0_leftB_5)
    (all_cbpDom fan_out_ok_true_0_0_leftC_0 fan_out_ok_true_0_0_leftC_1 fan_out_ok_true_0_0_leftC_2
      fan_out_ok_true_0_0_leftC_3)
    fan_out_ok_true_0_0_leftX

theorem fan_out_ok_true_0_0 : pairOK (fanLevel true 0) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_0_0_rest
    fan_out_ok_true_0_0_right fan_out_ok_true_0_0_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_0_0_same_0, fan_out_ok_true_0_0_same_1, fan_out_ok_true_0_0_same_2,
    fan_out_ok_true_0_0_same_3, fan_out_ok_true_0_0_same_4, fan_out_ok_true_0_0_same_5]

theorem fan_out_ok_true_0_1_same_0 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_same_1 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_same_2 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_same_3 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_same_4 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_same_5 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_rest :
    pairSameRest (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_true_0_1_right :
    pairRight (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftB_0 :
    (disjB ((fanLevel true 0).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 0).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftB_1 :
    (disjB ((fanLevel true 0).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 0).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftB_2 :
    (disjB ((fanLevel true 0).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 0).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftB_3 :
    (disjB ((fanLevel true 0).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 0).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftB_4 :
    (disjB ((fanLevel true 0).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 0).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftB_5 :
    (disjB ((fanLevel true 0).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 0).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftC_0 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftC_1 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftC_2 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftC_3 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_leftX :
    (disjB (fanLevel true 0).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel true 0).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 0).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel true 0).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_1_left :
    pairLeft (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true :=
  pairLeft_of (D := (fanLevel true 0)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 1)
    (all_fanDom fan_out_ok_true_0_1_leftA_0 fan_out_ok_true_0_1_leftA_1 fan_out_ok_true_0_1_leftA_2
      fan_out_ok_true_0_1_leftA_3 fan_out_ok_true_0_1_leftA_4 fan_out_ok_true_0_1_leftA_5)
    (all_fanDom fan_out_ok_true_0_1_leftB_0 fan_out_ok_true_0_1_leftB_1 fan_out_ok_true_0_1_leftB_2
      fan_out_ok_true_0_1_leftB_3 fan_out_ok_true_0_1_leftB_4 fan_out_ok_true_0_1_leftB_5)
    (all_cbpDom fan_out_ok_true_0_1_leftC_0 fan_out_ok_true_0_1_leftC_1 fan_out_ok_true_0_1_leftC_2
      fan_out_ok_true_0_1_leftC_3)
    fan_out_ok_true_0_1_leftX

theorem fan_out_ok_true_0_1 : pairOK (fanLevel true 0) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_0_1_rest
    fan_out_ok_true_0_1_right fan_out_ok_true_0_1_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_0_1_same_0, fan_out_ok_true_0_1_same_1, fan_out_ok_true_0_1_same_2,
    fan_out_ok_true_0_1_same_3, fan_out_ok_true_0_1_same_4, fan_out_ok_true_0_1_same_5]

theorem fan_out_ok_true_0_2_same_0 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_same_1 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_same_2 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_same_3 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_same_4 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_same_5 :
    pairSameAt (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_rest :
    pairSameRest (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_true_0_2_right :
    pairRight (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 0).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftB_0 :
    (disjB ((fanLevel true 0).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 0).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftB_1 :
    (disjB ((fanLevel true 0).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 0).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftB_2 :
    (disjB ((fanLevel true 0).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 0).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftB_3 :
    (disjB ((fanLevel true 0).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 0).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftB_4 :
    (disjB ((fanLevel true 0).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 0).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftB_5 :
    (disjB ((fanLevel true 0).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 0).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftC_0 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftC_1 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftC_2 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftC_3 :
    (disjB (fanLevel true 0).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 0).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_leftX :
    (disjB (fanLevel true 0).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel true 0).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 0).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel true 0).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_0_2_left :
    pairLeft (fanLevel true 0) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true :=
  pairLeft_of (D := (fanLevel true 0)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 2)
    (all_fanDom fan_out_ok_true_0_2_leftA_0 fan_out_ok_true_0_2_leftA_1 fan_out_ok_true_0_2_leftA_2
      fan_out_ok_true_0_2_leftA_3 fan_out_ok_true_0_2_leftA_4 fan_out_ok_true_0_2_leftA_5)
    (all_fanDom fan_out_ok_true_0_2_leftB_0 fan_out_ok_true_0_2_leftB_1 fan_out_ok_true_0_2_leftB_2
      fan_out_ok_true_0_2_leftB_3 fan_out_ok_true_0_2_leftB_4 fan_out_ok_true_0_2_leftB_5)
    (all_cbpDom fan_out_ok_true_0_2_leftC_0 fan_out_ok_true_0_2_leftC_1 fan_out_ok_true_0_2_leftC_2
      fan_out_ok_true_0_2_leftC_3)
    fan_out_ok_true_0_2_leftX

theorem fan_out_ok_true_0_2 : pairOK (fanLevel true 0) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_0_2_rest
    fan_out_ok_true_0_2_right fan_out_ok_true_0_2_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_0_2_same_0, fan_out_ok_true_0_2_same_1, fan_out_ok_true_0_2_same_2,
    fan_out_ok_true_0_2_same_3, fan_out_ok_true_0_2_same_4, fan_out_ok_true_0_2_same_5]

theorem fan_out_ok_true_1_0_same_0 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_same_1 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_same_2 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_same_3 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_same_4 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_same_5 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_rest :
    pairSameRest (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_true_1_0_right :
    pairRight (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftB_0 :
    (disjB ((fanLevel true 1).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 1).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftB_1 :
    (disjB ((fanLevel true 1).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 1).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftB_2 :
    (disjB ((fanLevel true 1).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 1).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftB_3 :
    (disjB ((fanLevel true 1).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 1).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftB_4 :
    (disjB ((fanLevel true 1).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 1).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftB_5 :
    (disjB ((fanLevel true 1).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 1).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftC_0 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftC_1 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftC_2 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftC_3 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_leftX :
    (disjB (fanLevel true 1).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel true 1).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 1).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel true 1).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_0_left :
    pairLeft (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true :=
  pairLeft_of (D := (fanLevel true 1)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 0)
    (all_fanDom fan_out_ok_true_1_0_leftA_0 fan_out_ok_true_1_0_leftA_1 fan_out_ok_true_1_0_leftA_2
      fan_out_ok_true_1_0_leftA_3 fan_out_ok_true_1_0_leftA_4 fan_out_ok_true_1_0_leftA_5)
    (all_fanDom fan_out_ok_true_1_0_leftB_0 fan_out_ok_true_1_0_leftB_1 fan_out_ok_true_1_0_leftB_2
      fan_out_ok_true_1_0_leftB_3 fan_out_ok_true_1_0_leftB_4 fan_out_ok_true_1_0_leftB_5)
    (all_cbpDom fan_out_ok_true_1_0_leftC_0 fan_out_ok_true_1_0_leftC_1 fan_out_ok_true_1_0_leftC_2
      fan_out_ok_true_1_0_leftC_3)
    fan_out_ok_true_1_0_leftX

theorem fan_out_ok_true_1_0 : pairOK (fanLevel true 1) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_1_0_rest
    fan_out_ok_true_1_0_right fan_out_ok_true_1_0_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_1_0_same_0, fan_out_ok_true_1_0_same_1, fan_out_ok_true_1_0_same_2,
    fan_out_ok_true_1_0_same_3, fan_out_ok_true_1_0_same_4, fan_out_ok_true_1_0_same_5]

theorem fan_out_ok_true_1_1_same_0 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_same_1 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_same_2 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_same_3 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_same_4 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_same_5 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_rest :
    pairSameRest (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_true_1_1_right :
    pairRight (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftB_0 :
    (disjB ((fanLevel true 1).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 1).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftB_1 :
    (disjB ((fanLevel true 1).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 1).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftB_2 :
    (disjB ((fanLevel true 1).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 1).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftB_3 :
    (disjB ((fanLevel true 1).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 1).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftB_4 :
    (disjB ((fanLevel true 1).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 1).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftB_5 :
    (disjB ((fanLevel true 1).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 1).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftC_0 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftC_1 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftC_2 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftC_3 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_leftX :
    (disjB (fanLevel true 1).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel true 1).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 1).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel true 1).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_1_left :
    pairLeft (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true :=
  pairLeft_of (D := (fanLevel true 1)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 1)
    (all_fanDom fan_out_ok_true_1_1_leftA_0 fan_out_ok_true_1_1_leftA_1 fan_out_ok_true_1_1_leftA_2
      fan_out_ok_true_1_1_leftA_3 fan_out_ok_true_1_1_leftA_4 fan_out_ok_true_1_1_leftA_5)
    (all_fanDom fan_out_ok_true_1_1_leftB_0 fan_out_ok_true_1_1_leftB_1 fan_out_ok_true_1_1_leftB_2
      fan_out_ok_true_1_1_leftB_3 fan_out_ok_true_1_1_leftB_4 fan_out_ok_true_1_1_leftB_5)
    (all_cbpDom fan_out_ok_true_1_1_leftC_0 fan_out_ok_true_1_1_leftC_1 fan_out_ok_true_1_1_leftC_2
      fan_out_ok_true_1_1_leftC_3)
    fan_out_ok_true_1_1_leftX

theorem fan_out_ok_true_1_1 : pairOK (fanLevel true 1) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_1_1_rest
    fan_out_ok_true_1_1_right fan_out_ok_true_1_1_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_1_1_same_0, fan_out_ok_true_1_1_same_1, fan_out_ok_true_1_1_same_2,
    fan_out_ok_true_1_1_same_3, fan_out_ok_true_1_1_same_4, fan_out_ok_true_1_1_same_5]

theorem fan_out_ok_true_1_2_same_0 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_same_1 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_same_2 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_same_3 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_same_4 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_same_5 :
    pairSameAt (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_rest :
    pairSameRest (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_true_1_2_right :
    pairRight (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 1).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftB_0 :
    (disjB ((fanLevel true 1).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 1).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftB_1 :
    (disjB ((fanLevel true 1).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 1).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftB_2 :
    (disjB ((fanLevel true 1).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 1).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftB_3 :
    (disjB ((fanLevel true 1).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 1).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftB_4 :
    (disjB ((fanLevel true 1).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 1).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftB_5 :
    (disjB ((fanLevel true 1).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 1).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftC_0 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftC_1 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftC_2 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftC_3 :
    (disjB (fanLevel true 1).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 1).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_leftX :
    (disjB (fanLevel true 1).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel true 1).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 1).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel true 1).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_1_2_left :
    pairLeft (fanLevel true 1) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true :=
  pairLeft_of (D := (fanLevel true 1)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 2)
    (all_fanDom fan_out_ok_true_1_2_leftA_0 fan_out_ok_true_1_2_leftA_1 fan_out_ok_true_1_2_leftA_2
      fan_out_ok_true_1_2_leftA_3 fan_out_ok_true_1_2_leftA_4 fan_out_ok_true_1_2_leftA_5)
    (all_fanDom fan_out_ok_true_1_2_leftB_0 fan_out_ok_true_1_2_leftB_1 fan_out_ok_true_1_2_leftB_2
      fan_out_ok_true_1_2_leftB_3 fan_out_ok_true_1_2_leftB_4 fan_out_ok_true_1_2_leftB_5)
    (all_cbpDom fan_out_ok_true_1_2_leftC_0 fan_out_ok_true_1_2_leftC_1 fan_out_ok_true_1_2_leftC_2
      fan_out_ok_true_1_2_leftC_3)
    fan_out_ok_true_1_2_leftX

theorem fan_out_ok_true_1_2 : pairOK (fanLevel true 1) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_1_2_rest
    fan_out_ok_true_1_2_right fan_out_ok_true_1_2_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_1_2_same_0, fan_out_ok_true_1_2_same_1, fan_out_ok_true_1_2_same_2,
    fan_out_ok_true_1_2_same_3, fan_out_ok_true_1_2_same_4, fan_out_ok_true_1_2_same_5]

theorem fan_out_ok_true_2_0_same_0 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_same_1 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_same_2 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_same_3 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_same_4 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_same_5 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0)
        (couple 0)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_rest :
    pairSameRest (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_true_2_0_right :
    pairRight (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftB_0 :
    (disjB ((fanLevel true 2).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 2).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftB_1 :
    (disjB ((fanLevel true 2).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 2).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftB_2 :
    (disjB ((fanLevel true 2).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 2).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftB_3 :
    (disjB ((fanLevel true 2).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 2).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftB_4 :
    (disjB ((fanLevel true 2).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 2).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftB_5 :
    (disjB ((fanLevel true 2).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB ((fanLevel true 2).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftC_0 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftC_1 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftC_2 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftC_3 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_leftX :
    (disjB (fanLevel true 2).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel true 2).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0)) &&
      disjB (fanLevel true 2).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 0)) && disjB (fanLevel true 2).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 0))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_0_left :
    pairLeft (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 0) =
        true :=
  pairLeft_of (D := (fanLevel true 2)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 0)
    (all_fanDom fan_out_ok_true_2_0_leftA_0 fan_out_ok_true_2_0_leftA_1 fan_out_ok_true_2_0_leftA_2
      fan_out_ok_true_2_0_leftA_3 fan_out_ok_true_2_0_leftA_4 fan_out_ok_true_2_0_leftA_5)
    (all_fanDom fan_out_ok_true_2_0_leftB_0 fan_out_ok_true_2_0_leftB_1 fan_out_ok_true_2_0_leftB_2
      fan_out_ok_true_2_0_leftB_3 fan_out_ok_true_2_0_leftB_4 fan_out_ok_true_2_0_leftB_5)
    (all_cbpDom fan_out_ok_true_2_0_leftC_0 fan_out_ok_true_2_0_leftC_1 fan_out_ok_true_2_0_leftC_2
      fan_out_ok_true_2_0_leftC_3)
    fan_out_ok_true_2_0_leftX

theorem fan_out_ok_true_2_0 : pairOK (fanLevel true 2) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 0)
    (couple 0) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_2_0_rest
    fan_out_ok_true_2_0_right fan_out_ok_true_2_0_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_2_0_same_0, fan_out_ok_true_2_0_same_1, fan_out_ok_true_2_0_same_2,
    fan_out_ok_true_2_0_same_3, fan_out_ok_true_2_0_same_4, fan_out_ok_true_2_0_same_5]

theorem fan_out_ok_true_2_1_same_0 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_same_1 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_same_2 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_same_3 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_same_4 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_same_5 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1)
        (couple 1)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_rest :
    pairSameRest (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_true_2_1_right :
    pairRight (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftB_0 :
    (disjB ((fanLevel true 2).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 2).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftB_1 :
    (disjB ((fanLevel true 2).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 2).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftB_2 :
    (disjB ((fanLevel true 2).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 2).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftB_3 :
    (disjB ((fanLevel true 2).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 2).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftB_4 :
    (disjB ((fanLevel true 2).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 2).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftB_5 :
    (disjB ((fanLevel true 2).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB ((fanLevel true 2).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftC_0 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftC_1 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftC_2 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftC_3 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_leftX :
    (disjB (fanLevel true 2).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel true 2).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1)) &&
      disjB (fanLevel true 2).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 1)) && disjB (fanLevel true 2).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 1))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_1_left :
    pairLeft (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 1) =
        true :=
  pairLeft_of (D := (fanLevel true 2)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 1)
    (all_fanDom fan_out_ok_true_2_1_leftA_0 fan_out_ok_true_2_1_leftA_1 fan_out_ok_true_2_1_leftA_2
      fan_out_ok_true_2_1_leftA_3 fan_out_ok_true_2_1_leftA_4 fan_out_ok_true_2_1_leftA_5)
    (all_fanDom fan_out_ok_true_2_1_leftB_0 fan_out_ok_true_2_1_leftB_1 fan_out_ok_true_2_1_leftB_2
      fan_out_ok_true_2_1_leftB_3 fan_out_ok_true_2_1_leftB_4 fan_out_ok_true_2_1_leftB_5)
    (all_cbpDom fan_out_ok_true_2_1_leftC_0 fan_out_ok_true_2_1_leftC_1 fan_out_ok_true_2_1_leftC_2
      fan_out_ok_true_2_1_leftC_3)
    fan_out_ok_true_2_1_leftX

theorem fan_out_ok_true_2_1 : pairOK (fanLevel true 2) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 1)
    (couple 1) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_2_1_rest
    fan_out_ok_true_2_1_right fan_out_ok_true_2_1_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_2_1_same_0, fan_out_ok_true_2_1_same_1, fan_out_ok_true_2_1_same_2,
    fan_out_ok_true_2_1_same_3, fan_out_ok_true_2_1_same_4, fan_out_ok_true_2_1_same_5]

theorem fan_out_ok_true_2_2_same_0 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_same_1 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_same_2 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (false, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_same_3 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 0) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_same_4 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 1) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_same_5 :
    pairSameAt (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2)
        (couple 2)
    (true, false, 2) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_rest :
    pairSameRest (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_true_2_2_right :
    pairRight (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftA_0 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftA_1 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftA_2 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (false, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftA_3 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 0))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftA_4 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 1))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftA_5 :
    ((cbpGeom (!true)).dom.all fun d' => disjB ((fanLevel true 2).S (true, false, 2))
        ((cbpGeom (!true)).S d')
      (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftB_0 :
    (disjB ((fanLevel true 2).S (false, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 2).S (false, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftB_1 :
    (disjB ((fanLevel true 2).S (false, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 2).S (false, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftB_2 :
    (disjB ((fanLevel true 2).S (false, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 2).S (false, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftB_3 :
    (disjB ((fanLevel true 2).S (true, false, 0)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 2).S (true, false, 0)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftB_4 :
    (disjB ((fanLevel true 2).S (true, false, 1)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 2).S (true, false, 1)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftB_5 :
    (disjB ((fanLevel true 2).S (true, false, 2)) (cbpGeom (!true)).NL
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB ((fanLevel true 2).S (true, false, 2)) (cbpGeom (!true)).Fst
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftC_0 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (false, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (false, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftC_1 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (false, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (false, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftC_2 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (true, false, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (true, false, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftC_3 :
    (disjB (fanLevel true 2).Lst ((cbpGeom (!true)).S (true, true, 0))
        (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 2).NL ((cbpGeom (!true)).S (true, true, 0))
          (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_leftX :
    (disjB (fanLevel true 2).Lst (cbpGeom (!true)).NL (V (-1)
        (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel true 2).Lst
        (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2)) &&
      disjB (fanLevel true 2).NL (cbpGeom (!true)).NL (V (-1)
          (Tile.Construction.Passes.Fan.Core.bayZ 2)) && disjB (fanLevel true 2).NL
          (cbpGeom (!true)).Fst (V (-1) (Tile.Construction.Passes.Fan.Core.bayZ 2))) = true := by
  fan_out_close

theorem fan_out_ok_true_2_2_left :
    pairLeft (fanLevel true 2) (cbpGeom (!true)) (Tile.Construction.Passes.Fan.Core.bayZ 2) =
        true :=
  pairLeft_of (D := (fanLevel true 2)) (D' := (cbpGeom (!true)))
      (dz := Tile.Construction.Passes.Fan.Core.bayZ 2)
    (all_fanDom fan_out_ok_true_2_2_leftA_0 fan_out_ok_true_2_2_leftA_1 fan_out_ok_true_2_2_leftA_2
      fan_out_ok_true_2_2_leftA_3 fan_out_ok_true_2_2_leftA_4 fan_out_ok_true_2_2_leftA_5)
    (all_fanDom fan_out_ok_true_2_2_leftB_0 fan_out_ok_true_2_2_leftB_1 fan_out_ok_true_2_2_leftB_2
      fan_out_ok_true_2_2_leftB_3 fan_out_ok_true_2_2_leftB_4 fan_out_ok_true_2_2_leftB_5)
    (all_cbpDom fan_out_ok_true_2_2_leftC_0 fan_out_ok_true_2_2_leftC_1 fan_out_ok_true_2_2_leftC_2
      fan_out_ok_true_2_2_leftC_3)
    fan_out_ok_true_2_2_leftX

theorem fan_out_ok_true_2_2 : pairOK (fanLevel true 2) (cbpGeom (!true))
    (Tile.Construction.Passes.Fan.Core.bayZ 2)
    (couple 2) = true := by
  refine pairOK_of_parts (fun d hd => ?_) fan_out_ok_true_2_2_rest
    fan_out_ok_true_2_2_right fan_out_ok_true_2_2_left
  simp only [fanLevel, Tile.Construction.Passes.Fan.Level.fanDom, List.mem_cons, List.mem_singleton,
      List.not_mem_nil,
    or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fan_out_ok_true_2_2_same_0, fan_out_ok_true_2_2_same_1, fan_out_ok_true_2_2_same_2,
    fan_out_ok_true_2_2_same_3, fan_out_ok_true_2_2_same_4, fan_out_ok_true_2_2_same_5]

/-- **The coupled FAN/OUT level check.** -/
theorem fan_out_ok (p : Bool) (bay b : Fin 3) :
    pairOK (fanLevel p bay) (cbpLevel (!p)) (Tile.Construction.Passes.Fan.Core.bayZ b) (couple b) =
        true := by
  rw [← Tile.Construction.Passes.Cbp.Level.cbpGeom_eq]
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

end Tile.Construction.Passes.Fan.OutLevel

#print axioms Tile.Construction.Passes.Fan.OutLevel.fan_out_ok
