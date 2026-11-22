/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.SourceStateMap
public import Tile.Construction.Prefix.Transition

@[expose] public section


/-! The generated driver tables at a typed source state: the station class `qcls` and the written
bit `(qdelta q b).1` are the source `stationClass` and `(step (sourceState q) b).1`. These are facts
about the two driver tables, checked entry by entry; they sit below
`Tile.Construction.Prefix.ReaderTemplates` so that the template facts proved at a variable station
(`Tile.Construction.Prefix.ReaderStationSides`) can use them. -/
set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.Transition

theorem sourceState_stationClass (q : QState) (b : Bool) :
    stationClass (sourceState q) b = qcls q b := by
  cases q <;> cases b <;> rfl

private theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

private theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

def writtenFrom (options : List Word) (pfx : Word) (b : Bool)
    (output : Word → Word) : Bool :=
  match (options.filter fun w => pfx ++ [b] <+: w).head? with
  | none => b
  | some w => (output w).getD pfx.length b

/-- Source output can be computed without evaluating the dependent prefix
membership used to construct the successor control state. -/
def sourceWritten : State → Bool → Bool
  | .head, b | .bad, b | .done, b => b
  | .d0 p, b | .d1 p, b => writtenFrom directionOptions p.1 b id
  | .mark p, b => writtenFrom separatorOptions p.1 b (fun _ => separatorWord false)
  | .a _ saved p, b => writtenFrom bitOptions p.1 b (fun _ => bitWord saved)
  | .b i p, b => writtenFrom (counterOptions i) p.1 b
      (fun w => if isBit w then w else separatorWord false)
  | .body p, b => writtenFrom bodyOptions p.1 b bodyOutput
  | .probe p, b => writtenFrom bitOrZeroSeparatorOptions p.1 b id
  | .ending p, b => writtenFrom [endWord] p.1 b id

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

end Tile.Construction.Prefix.StationTemplateAgreement

#print axioms Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass
#print axioms Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit
