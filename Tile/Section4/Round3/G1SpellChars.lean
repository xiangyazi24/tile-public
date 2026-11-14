/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Lean
public import Tile.Section4.Round3.Q6StructuralProbeReader
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# Character-level form of the PROBE source spelling

`labelChars` is the source spelling grammar `Q6StructuralProbeReader.labelSpell` written over
`List Char`: the same constructors, the same punctuation, list append in place of string
append. `labelSpell_eq` proves, symbolically for every typed label, that

  `labelSpell l = String.ofList (labelChars l)`.

Purpose. In Lean 4.33 a `String` is a UTF-8 byte array, so evaluating `++` or `=` on strings
makes the kernel encode every character. A string literal is, however, definitionally
`String.ofList` of its characters, and two `String.ofList` applications are compared through
their character lists. Stating a dictionary comparison against `String.ofList (labelChars l)`
therefore costs one list comparison per label and no byte arithmetic. The grammar itself is
not evaluated here; this module is purely symbolic.

`kernel_rfl` closes an equality by `Eq.refl` and leaves the definitional check to the kernel
alone (no elaborator unfolding). It adds no axiom: the declaration is still type-checked.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.G1SpellChars

open Tile.Section4.Round3.Q6StructuralState (bitsCode)
open Tile.Section4.Round3.Q6StructuralProbeState
open Tile.Section4.Round3.Q6StructuralProbeReader

open Lean Elab Tactic Meta in
/-- Close `a = b` by `Eq.refl a`; the kernel alone checks `a ≡ b`. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← whnfR (← g.getType)
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equality"
  g.assign (← mkEqRefl a)

open Lean Elab Term in
/-- The explicit character list of a string literal. -/
elab "chars% " s:str : term => do
  return toExpr s.getString.toList

/-- Normalize a spelling goal: distribute `String.ofList` over list append, replace every
sub-spelling by its character form, and let the kernel compare the literals. `rewrite` is
used (not `rw`/`simp`) so that the elaborator never unfolds a string literal. -/
syntax "spell_norm" : tactic

/-! ## Leaves -/

def boolChars (b : Bool) : List Char := if b then chars% "1" else chars% "0"

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> kernel_rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> kernel_rfl

def parityChars (p : Parity) : List Char := if p then chars% "o" else chars% "e"

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> kernel_rfl

/-- Decimal digits of a natural number; `toString n` is by definition their string. -/
def natChars (n : Nat) : List Char := Nat.toDigits 10 n

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

def bitsChars : List Bool → List Char
  | [] => []
  | false :: xs => chars% "0" ++ bitsChars xs
  | true :: xs => chars% "1" ++ bitsChars xs

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by kernel_rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      kernel_rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      kernel_rfl

/-! ## Source state names -/

def nameChars : State → List Char
  | .head => chars% "PROBE6.HEAD"
  | .bad => chars% "PROBE6.BAD"
  | .start p => chars% "PROBE6.S.b1.seen0.p" ++ bitsChars p.1
  | .digits0 p => chars% "PROBE6.P.b1.seen0.p" ++ bitsChars p.1
  | .digits1 borrow p =>
      chars% "PROBE6.P.b" ++ boolChars borrow ++ chars% ".seen1.p" ++ bitsChars p.1
  | .ending borrow p =>
      chars% "PROBE6.E.b" ++ boolChars borrow ++ chars% ".seen1.p" ++ bitsChars p.1
  | .done borrow => chars% "PROBE6.DONE.b" ++ boolChars borrow ++ chars% ".seen1.p"

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => kernel_rfl
  | bad => kernel_rfl
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList (chars% "PROBE6.S.b1.seen0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      kernel_rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList (chars% "PROBE6.P.b1.seen0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      kernel_rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 = String.ofList (chars% "PROBE6.P.b" ++ boolChars borrow ++ chars% ".seen1.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      kernel_rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 = String.ofList (chars% "PROBE6.E.b" ++ boolChars borrow ++ chars% ".seen1.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      kernel_rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" = String.ofList (chars% "PROBE6.DONE.b" ++ boolChars borrow ++ chars% ".seen1.p")
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      kernel_rfl

/-! ## Composite keys -/

def stateChars (p : Parity) (s : State) : List Char :=
  parityChars p ++ chars% ":k" ++ nameChars s

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  kernel_rfl

def transitionChars (tr : Transition) : List Char :=
  parityChars tr.parity ++ chars% "," ++ stateChars tr.parity tr.current ++ chars% "," ++
    boolChars tr.readBit ++ chars% "," ++ boolChars tr.writtenBit ++ chars% "," ++
    stateChars tr.parity tr.next

macro_rules
  | `(tactic| spell_norm) => `(tactic|
      ((repeat rewrite [String.ofList_append]);
       (repeat rewrite [paritySpell_eq]);
       (repeat rewrite [bitSpell_eq]);
       (repeat rewrite [stateSpell_eq]);
       (repeat rewrite [sourceName_eq]);
       (repeat rewrite [toString_eq]);
       kernel_rfl))

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  spell_norm

def northBaseChars (raw : List Char) : List Char :=
  chars% "c43-r1-north[north17[base," ++ raw ++ chars% "]]"

def storeEdgeChars : StoreEdge → List Char
  | .saSa2 => chars% "sa-sa2"
  | .saSb => chars% "sa-sb"
  | .sbSc => chars% "sb-sc"

/-! ## Ports and labels -/

def northPortChars : NorthPort → List Char
  | .lo p s n => northBaseChars <|
      chars% "lo[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "," ++
        natChars n ++ chars% "]"
  | .ln p s n => northBaseChars <|
      chars% "ln[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "," ++
        natChars n.val ++ chars% "]"
  | .bi p s => northBaseChars <|
      chars% "bi[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "]"
  | .cp p s => northBaseChars <|
      chars% "cp[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "]"
  | .branch p s b => northBaseChars <|
      chars% "branch[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "," ++
        boolChars b ++ chars% "]"
  | .q p s b => northBaseChars <|
      chars% "q[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "," ++
        boolChars b ++ chars% "]"
  | .d p s b => northBaseChars <|
      chars% "d[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "," ++
        boolChars b ++ chars% "]"
  | .sa p s b => northBaseChars <|
      chars% "sa[" ++ parityChars p ++ chars% "," ++ stateChars p s ++ chars% "," ++
        boolChars b ++ chars% "]"
  | .store tr edge => northBaseChars <|
      chars% "store[" ++ transitionChars tr ++ chars% "," ++ storeEdgeChars edge ++ chars% "]"
  | .northPath tr edge => northBaseChars <|
      chars% "np[" ++ transitionChars tr ++ chars% "," ++ natChars edge ++ chars% "]"
  | .evenJog tr edge => northBaseChars <|
      chars% "even-jog[" ++ transitionChars tr ++ chars% "," ++ natChars edge.val ++ chars% "]"
  | .evenDrop tr edge => northBaseChars <|
      chars% "even-drop[" ++ transitionChars tr ++ chars% "," ++ natChars edge.val ++ chars% "]"
  | .oddRepair tr edge => northBaseChars <|
      chars% "odd-repair[" ++ transitionChars tr ++ chars% "," ++ natChars edge ++ chars% "]"
  | .returnPath tr edge => northBaseChars <|
      chars% "return[" ++ transitionChars tr ++ chars% "," ++ natChars edge ++ chars% "]"
  | .bridge tr number outgoing =>
      chars% "c43-r1-north[north17[bridge," ++ transitionChars tr ++ chars% "," ++
        natChars number.val ++ chars% "," ++
        (if outgoing then chars% "out" else chars% "in") ++ chars% "]]"

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         kernel_rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         kernel_rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      spell_norm
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      kernel_rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      kernel_rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      kernel_rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      kernel_rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      kernel_rfl

def guidePortChars (p : Parity) (s : State) : GuidePort → List Char
  | .entrance => chars% "c43-r1-guide-in[" ++ parityChars p ++ chars% "," ++
      nameChars s ++ chars% "]"
  | .edge i => chars% "c43-r1-edge[guide," ++ parityChars p ++ chars% "," ++
      nameChars s ++ chars% "," ++ natChars i.val ++ chars% "]"
  | .fork => chars% "c43-r1-guide-fork[" ++ parityChars p ++ chars% "," ++
      nameChars s ++ chars% "]"

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      spell_norm
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      spell_norm
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      spell_norm

def resetKeyChars : ResetKey → List Char
  | .continueKey => chars% "continue"
  | .terminalKey => chars% "terminal"
  | .dormant s => chars% "dormant-" ++ nameChars s

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | continueKey => kernel_rfl
  | terminalKey => kernel_rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      kernel_rfl

/-- The source spelling of a typed label, as a character list. -/
def labelChars : Label → List Char
  | .north port => northPortChars port
  | .guide p s port => guidePortChars p s port
  | .resetStart p key =>
      chars% "c43-r1-reset-start[" ++ parityChars p ++ chars% "," ++
        resetKeyChars key ++ chars% "]"

/-- **The source spelling is `String.ofList` of its character form**, for every typed
label. Symbolic: no label, state or index is enumerated beyond constructor cases. -/
theorem labelSpell_eq (l : Label) : labelSpell l = String.ofList (labelChars l) := by
  cases l with
  | north port => exact northPortSpell_eq port
  | guide p s port => exact guidePortSpell_eq p s port
  | resetStart p key =>
      dsimp only [labelSpell, labelChars]
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, String.ofList_append, paritySpell_eq, resetKeySpell_eq]
      kernel_rfl

/-- Function form, for rewriting under `Option.map`. -/
theorem labelSpell_fun : (fun l : Label => String.ofList (labelChars l)) = labelSpell :=
  funext fun l => (labelSpell_eq l).symm

#print axioms labelSpell_eq

end Tile.Section4.Round3.G1SpellChars
