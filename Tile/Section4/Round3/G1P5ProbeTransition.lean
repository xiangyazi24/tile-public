/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeState
public import Tile.Section4.Round3.G1P5ProbeControl
public import Tile.Section4.Round3.G1P5ProbeStartPhase
public import Tile.Section4.Round3.G1P5ProbeEnd
public import Tile.Section4.Round3.G1P5ProbeDigits0
public import Tile.Section4.Round3.G1P5ProbeDigits1

@[expose] public section


/-!
# Original PROBE6 transition correspondence: D assembly

`PhaseView` indexes the existing numeric constructor families. It is only
constructor-coverage data: it defines neither a transition nor new state
semantics. In particular, `sourceState`, `pdelta`, and the typed source
`step` are imported unchanged.

The only case split on `PState` proves reconstruction of a constructor
from its phase index. Transition correspondence is then assembled solely
from the imported control, START, END, DIGITS0, and DIGITS1 theorems.

This module establishes D only. Numeric tile-role correspondence R and
full scheduled P5 stock are separate obligations.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G1P5ProbeTransition

open Tile.Section4.Round3.Q6serGen
  (PState pdelta pInitial pDone)
open Tile.Section4.Round3.ProbeState (sourceState)

/-- A phase and the index expected by its existing correspondence theorem.
No phase transition or replacement interpretation is attached to this type. -/
inductive PhaseView where
  | head
  | bad
  | done (borrow : Bool)
  | start (i : Fin 6)
  | ending (borrow : Bool) (i : Fin 6)
  | digits0 (j : ProbeDigits0.Index)
  | digits1 (borrow : Bool) (j : ProbeDigits1.Index)

/-- Reconstruct an original constructor through the supplied phase APIs. -/
def numericOfPhase : PhaseView → PState
  | .head => pInitial
  | .bad => .p_BAD
  | .done borrow => pDone borrow
  | .start i => ProbeStart.numericStart i
  | .ending borrow i => G1P5ProbeEnd.numericEnd borrow i
  | .digits0 j => ProbeDigits0.numeric j
  | .digits1 borrow j => ProbeDigits1.numeric borrow j

/-- Transparent classification of every literal original constructor.
The DIGITS0 sum index and DIGITS1 trie index are the imported indices;
nonempty prefixes are not collapsed to phase-entry states. -/
def phaseOfState : PState → PhaseView
  | .p_BAD => .bad
  | .p_DONE_b0_seen1_p => .done false
  | .p_DONE_b1_seen1_p => .done true
  | .p_E_b0_seen1_p => .ending false 0
  | .p_E_b0_seen1_p0 => .ending false 1
  | .p_E_b0_seen1_p00 => .ending false 2
  | .p_E_b0_seen1_p001 => .ending false 3
  | .p_E_b0_seen1_p0010 => .ending false 4
  | .p_E_b0_seen1_p00100 => .ending false 5
  | .p_E_b1_seen1_p => .ending true 0
  | .p_E_b1_seen1_p0 => .ending true 1
  | .p_E_b1_seen1_p00 => .ending true 2
  | .p_E_b1_seen1_p001 => .ending true 3
  | .p_E_b1_seen1_p0010 => .ending true 4
  | .p_E_b1_seen1_p00100 => .ending true 5
  | .p_HEAD => .head
  | .p_P_b0_seen1_p => .digits1 false (.stem 0)
  | .p_P_b0_seen1_p0 => .digits1 false (.stem 1)
  | .p_P_b0_seen1_p00 => .digits1 false (.stem 2)
  | .p_P_b0_seen1_p000 => .digits1 false (.stem 3)
  | .p_P_b0_seen1_p0000 => .digits1 false (.branch false)
  | .p_P_b0_seen1_p00000 => .digits1 false (.bitLast false)
  | .p_P_b0_seen1_p00001 => .digits1 false (.bitLast true)
  | .p_P_b0_seen1_p0001 => .digits1 false (.branch true)
  | .p_P_b0_seen1_p00010 => .digits1 false .separatorLast
  | .p_P_b1_seen0_p => .digits0 (Sum.inl 0)
  | .p_P_b1_seen0_p0 => .digits0 (Sum.inl 1)
  | .p_P_b1_seen0_p00 => .digits0 (Sum.inl 2)
  | .p_P_b1_seen0_p000 => .digits0 (Sum.inl 3)
  | .p_P_b1_seen0_p0000 => .digits0 (Sum.inl 4)
  | .p_P_b1_seen0_p00000 => .digits0 (Sum.inr false)
  | .p_P_b1_seen0_p00001 => .digits0 (Sum.inr true)
  | .p_P_b1_seen1_p => .digits1 true (.stem 0)
  | .p_P_b1_seen1_p0 => .digits1 true (.stem 1)
  | .p_P_b1_seen1_p00 => .digits1 true (.stem 2)
  | .p_P_b1_seen1_p000 => .digits1 true (.stem 3)
  | .p_P_b1_seen1_p0000 => .digits1 true (.branch false)
  | .p_P_b1_seen1_p00000 => .digits1 true (.bitLast false)
  | .p_P_b1_seen1_p00001 => .digits1 true (.bitLast true)
  | .p_P_b1_seen1_p0001 => .digits1 true (.branch true)
  | .p_P_b1_seen1_p00010 => .digits1 true .separatorLast
  | .p_S_b1_seen0_p => .start 0
  | .p_S_b1_seen0_p0 => .start 1
  | .p_S_b1_seen0_p00 => .start 2
  | .p_S_b1_seen0_p000 => .start 3
  | .p_S_b1_seen0_p0001 => .start 4
  | .p_S_b1_seen0_p00010 => .start 5

/-- Constructor coverage by exact reconstruction. Neither driver transition
nor `sourceState` occurs in this proof obligation. -/
theorem numericOfPhase_phaseOfState (s : PState) :
    numericOfPhase (phaseOfState s) = s := by
  cases s <;> rfl

/-- Every original constructor has a phase-index witness, with no search. -/
theorem phase_coverage (s : PState) :
    ∃ v : PhaseView, numericOfPhase v = s :=
  ⟨phaseOfState s, numericOfPhase_phaseOfState s⟩

/-- Correspondence at an arbitrary phase index, using only existing phase
results. The input bit stays symbolic; no transition definition is unfolded. -/
theorem phase_commutes (v : PhaseView) (b : Bool) :
    ((pdelta (numericOfPhase v) b).1,
      sourceState ((pdelta (numericOfPhase v) b).2)) =
    Q6StructuralProbeState.step (sourceState (numericOfPhase v)) b := by
  cases v with
  | head =>
      exact G1P5ProbeControl.initial_step b
  | bad =>
      exact G1P5ProbeControl.bad_step b
  | done borrow =>
      exact G1P5ProbeControl.done_step borrow b
  | start i =>
      exact ProbeStart.start_commutes i b
  | ending borrow i =>
      exact G1P5ProbeEnd.end_commutes borrow i b
  | digits0 j =>
      exact ProbeDigits0.digits0_commutes j b
  | digits1 borrow j =>
      exact ProbeDigits1.digits1_commutes borrow j b

/-- Global D for the original numeric PROBE6 driver and unchanged sourceState.
There is no commuting hypothesis and no stock or role hypothesis. -/
theorem pdelta_commutes (s : PState) (b : Bool) :
    ((pdelta s b).1, sourceState ((pdelta s b).2)) =
    Q6StructuralProbeState.step (sourceState s) b := by
  simpa only [numericOfPhase_phaseOfState] using
    phase_commutes (phaseOfState s) b

/-- Emitted-Bool projection of global D. -/
theorem pdelta_written (s : PState) (b : Bool) :
    (pdelta s b).1 =
      (Q6StructuralProbeState.step (sourceState s) b).1 :=
  congrArg Prod.fst (pdelta_commutes s b)

/-- Translated-successor projection of global D. -/
theorem pdelta_next (s : PState) (b : Bool) :
    sourceState ((pdelta s b).2) =
      (Q6StructuralProbeState.step (sourceState s) b).2 :=
  congrArg Prod.snd (pdelta_commutes s b)

#check phaseOfState
#check numericOfPhase_phaseOfState
#check phase_coverage
#check phase_commutes
#check pdelta_commutes
#check pdelta_written
#check pdelta_next

#print axioms numericOfPhase_phaseOfState
#print axioms phase_coverage
#print axioms phase_commutes
#print axioms pdelta_commutes
#print axioms pdelta_written
#print axioms pdelta_next

end Tile.Section4.Round3.G1P5ProbeTransition
