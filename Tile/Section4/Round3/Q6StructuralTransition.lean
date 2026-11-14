/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralState

@[expose] public section


/-!
# Causal Q6SER bit transition

`pfx_semantics.bit_step` chooses a legal six-bit completion of the current
prefix and emits the determined bit at the current position. At the sixth bit
the semantic control phase advances. An impossible prefix goes to BAD and
copies its input bit, as in `pfx_restore_stock.restore_driver`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralTransition

open Tile.Section4.Round3.Q6StructuralState

theorem nil_mem_prefixes_of_mem (words : Finset Word) (w : Word)
    (hw : w ∈ words) : [] ∈ prefixes words := by
  unfold prefixes
  apply Finset.mem_biUnion.mpr
  refine ⟨w, hw, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨0, by simp, by simp⟩

def emptyDirection : Prefix directionWords := ⟨[], by decide⟩
def emptySeparator : Prefix separatorWords := ⟨[], by decide⟩
def emptyBit : Prefix bitWords := ⟨[], by decide⟩
def emptyBody : Prefix bodyWords :=
  ⟨[], nil_mem_prefixes_of_mem bodyWords (separatorWord false)
    (by simp [bodyWords])⟩
def emptyProbe : Prefix bitOrZeroSeparator := ⟨[], by decide⟩
def emptyEnd : Prefix endWords := ⟨[], by decide⟩

def emptyCounter (i : Fin 15) : Prefix (counterWords i) := by
  refine ⟨[], ?_⟩
  apply nil_mem_prefixes_of_mem _ (bitWord false)
  by_cases h : i.val = 14
  · simp [counterWords, h, bitOrZeroSeparator, bitWords]
  · simp [counterWords, h, bitOrSeparator, bitWords]

def bools : List Bool := [false, true]
def bitOptions : List Word := bools.map bitWord
def separatorOptions : List Word := bools.map separatorWord
def directionOptions : List Word := bools.map directionWord
def bitOrSeparatorOptions : List Word := bitOptions ++ separatorOptions
def bitOrZeroSeparatorOptions : List Word := bitOptions ++ [separatorWord false]
def counterOptions (i : Fin 15) : List Word :=
  if i.val = 14 then bitOrZeroSeparatorOptions else bitOrSeparatorOptions
def bodyOptions : List Word :=
  [separatorWord false] ++
    (bools.flatMap fun m => bools.map fun d => bodyWord (.boundary m d)) ++
    (bools.map fun x => bodyWord (.segment x)) ++
    (bools.map fun x => bodyWord (.direction x)) ++
    (bools.flatMap fun a => bools.flatMap fun b =>
      bools.flatMap fun c => bools.flatMap fun d =>
        bools.map fun e => bodyWord (.flag a b c d e))

/-- One source symbol's BODY transformation: clear a boundary's selection
fields or a flag's selection fields; copy direction and segment symbols. -/
def bodyOutput : Word → Word
  | [false, false, true, true, _, _] =>
      [false, false, true, true, false, false]
  | [true, a, b, _, _, e] =>
      [true, a, b, false, false, e]
  | w => w

/-- A generic causal step for one phase's short symbol grammar. The output
comes from a legal completion; source causality ensures all completions
agree at the current position. The corresponding equality is a separate
semantic obligation, not folded into this definition. -/
def symbolStep (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool)
    (output : Word → Word) (continueState : Prefix words → State)
    (finishState : Word → State) : Bool × State := Id.run do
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

def isBit (w : Word) : Bool :=
  w == bitWord false || w == bitWord true

def step : State → Bool → Bool × State
  | .head, true => (true, .d0 emptyDirection)
  | .head, false => (false, .bad)
  | .bad, b => (b, .bad)
  | .done, b => (b, .bad)
  | .d0 p, b =>
      symbolStep directionWords directionOptions p b id .d0 (fun _ => .d1 emptyDirection)
  | .d1 p, b =>
      symbolStep directionWords directionOptions p b id .d1 (fun _ => .mark emptySeparator)
  | .mark p, b =>
      symbolStep separatorWords separatorOptions p b (fun _ => separatorWord false) .mark
        (fun _ => .b ⟨0, by decide⟩ (emptyCounter ⟨0, by decide⟩))
  | .a i saved p, b =>
      symbolStep bitWords bitOptions p b (fun _ => bitWord saved) (.a i saved)
        (fun _ => .b i (emptyCounter i))
  | .b i p, b =>
      symbolStep (counterWords i) (counterOptions i) p b
        (fun w => if isBit w then w else separatorWord false) (.b i)
        (fun w => if isBit w then .a i (w.getD 4 false) emptyBit
          else if h : i.val = 14 then .body emptyBody
          else .b ⟨i.val + 1, by omega⟩ (emptyCounter ⟨i.val + 1, by omega⟩))
  | .body p, b =>
      symbolStep bodyWords bodyOptions p b bodyOutput .body
        (fun w => if w == separatorWord false then .probe emptyProbe
          else .body emptyBody)
  | .probe p, b =>
      symbolStep bitOrZeroSeparator bitOrZeroSeparatorOptions p b id .probe
        (fun w => if isBit w then .probe emptyProbe else .ending emptyEnd)
  | .ending p, b =>
      symbolStep endWords [endWord] p b id .ending (fun _ => .done)

/-- The source `classify` test for the double-store and marker route. A BODY
prefix enters that route only once its first three bits are zero. -/
def hasTail : State → Bool
  | .probe _ | .ending _ | .done => true
  | .body p => decide ([false, false, false] <+: p.1)
  | _ => false

/-- The unique source backwrite trigger is the BODY prefix `00` receiving a
zero bit. It precedes the tail classification at that station. -/
def isTrigger : State → Bool → Bool
  | .body p, b => p.1 == [false, false] && !b
  | _, _ => false

def stationClass (s : State) (b : Bool) : Nat :=
  if isTrigger s b then 2 else if hasTail s then 1 else 0

theorem trigger_iff (s : State) (b : Bool) :
    isTrigger s b = true ↔
      ∃ p : Prefix bodyWords, s = .body p ∧ p.1 = [false, false] ∧ b = false := by
  cases s <;> simp [isTrigger]

theorem head_true : step .head true = (true, .d0 emptyDirection) := rfl
theorem head_false : step .head false = (false, .bad) := rfl
theorem bad_absorbs (b : Bool) : step .bad b = (b, .bad) := rfl

end Tile.Section4.Round3.Q6StructuralTransition

#print axioms Tile.Section4.Round3.Q6StructuralTransition.head_true
#print axioms Tile.Section4.Round3.Q6StructuralTransition.head_false
#print axioms Tile.Section4.Round3.Q6StructuralTransition.bad_absorbs
#check Tile.Section4.Round3.Q6StructuralTransition.trigger_iff
#print axioms Tile.Section4.Round3.Q6StructuralTransition.trigger_iff
