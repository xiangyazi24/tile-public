/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Lean
public import Tile.Construction.Prefix.Spelling
public import Tile.Construction.Passes.Lift.SpellChars
import all Init.Data.Repr
import all Init.Prelude
import all Init.Core
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
# Character-level form of the Q6SER station spelling

`labelChars` is the source spelling grammar `Tile.Construction.Prefix.Spelling.labelSpell` written
over `List Char`: the same constructors, the same punctuation, list append in place of string
append. `labelSpell_eq` proves, symbolically for every typed label, that

  `labelSpell l = String.ofList (labelChars l)`.

Purpose. In Lean 4.33 a `String` is a UTF-8 byte array, so nothing can be proved about a
spelling by projecting it. After this module every statement about `labelSpell` (injectivity,
absence of a character) is a statement about the list grammar `labelChars`.

The sister module `Tile.Construction.Passes.Lift.SpellChars` does the same for the PROBE label type;
the tactic `kernel_rfl` and the term elaborator `chars%` are taken from there.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

/-! ## Leaves -/

def parityChars (p : Parity) : List Char := if p then chars% "o" else chars% "e"

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> kernel_rfl

def boolChars (b : Bool) : List Char := if b then chars% "1" else chars% "0"

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> kernel_rfl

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
  | .head => chars% "Q6SER.HEAD"
  | .bad => chars% "Q6SER.BAD"
  | .done => chars% "Q6SER.DONE.15.0.p"
  | .d0 p => chars% "Q6SER.D0.0.0.p" ++ bitsChars p.1
  | .d1 p => chars% "Q6SER.D1.0.0.p" ++ bitsChars p.1
  | .mark p => chars% "Q6SER.MARK.0.0.p" ++ bitsChars p.1
  | .a i saved p =>
      chars% "Q6SER.A." ++ natChars (i.val + 1) ++ chars% "." ++ boolChars saved ++
        chars% ".p" ++ bitsChars p.1
  | .b i p => chars% "Q6SER.B." ++ natChars (i.val + 1) ++ chars% ".0.p" ++ bitsChars p.1
  | .body p => chars% "Q6SER.BODY.15.0.p" ++ bitsChars p.1
  | .probe p => chars% "Q6SER.P.15.0.p" ++ bitsChars p.1
  | .ending p => chars% "Q6SER.E.15.0.p" ++ bitsChars p.1

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => kernel_rfl
  | bad => kernel_rfl
  | done => kernel_rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (chars% "Q6SER.D0.0.0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      kernel_rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (chars% "Q6SER.D1.0.0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      kernel_rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (chars% "Q6SER.MARK.0.0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      kernel_rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (chars% "Q6SER.A." ++ natChars (i.val + 1) ++ chars% "." ++
          boolChars saved ++ chars% ".p" ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      kernel_rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (chars% "Q6SER.B." ++ natChars (i.val + 1) ++ chars% ".0.p" ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      kernel_rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (chars% "Q6SER.BODY.15.0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      kernel_rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (chars% "Q6SER.P.15.0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      kernel_rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (chars% "Q6SER.E.15.0.p" ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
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

/-- Normalize a spelling goal: distribute `String.ofList` over list append, replace every
sub-spelling by its character form, and let the kernel compare the literals. -/
syntax "q6_spell_norm" : tactic

macro_rules
  | `(tactic| q6_spell_norm) => `(tactic|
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
  q6_spell_norm

def northBaseChars (raw : List Char) : List Char :=
  chars% "c43-r1-north[north17[base," ++ raw ++ chars% "]]"

def storeEdgeChars : StoreEdge → List Char
  | .saSa2 => chars% "sa-sa2"
  | .saSb => chars% "sa-sb"
  | .sbSc => chars% "sb-sc"

/-- The direction word of a bridge port. -/
def dirChars (outgoing : Bool) : List Char := if outgoing then chars% "out" else chars% "in"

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
        natChars number.val ++ chars% "," ++ dirChars outgoing ++ chars% "]]"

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
      q6_spell_norm
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      q6_spell_norm
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      q6_spell_norm
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      q6_spell_norm
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      q6_spell_norm
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      q6_spell_norm
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      q6_spell_norm
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      q6_spell_norm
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
      q6_spell_norm
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      q6_spell_norm
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      q6_spell_norm

def resetKeyChars : ResetKey → List Char
  | .complete => chars% "Q6SER-complete"
  | .dormant s => chars% "dormant-" ++ nameChars s

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => kernel_rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      kernel_rfl

/-- The source spelling of a typed station label, as a character list. -/
def labelChars : Label → List Char
  | .north g => northPortChars g
  | .downDown g => chars% "z9-down[z9-down[" ++ labelChars g ++ chars% "]]"
  | .entryRoute => chars% "c43-r1-Q6SER[entry-route]"
  | .guide p s port => guidePortChars p s port
  | .resetStart p key =>
      chars% "c43-r1-reset-start[" ++ parityChars p ++ chars% "," ++
        resetKeyChars key ++ chars% "]"
  | .doubleIn p s b =>
      chars% "c43-r1-Q6SER-double-in[" ++ parityChars p ++ chars% "," ++
        nameChars s ++ chars% "," ++ boolChars b ++ chars% "]"
  | .doubleOut p s b =>
      chars% "c43-r1-Q6SER-double-out[" ++ parityChars p ++ chars% "," ++
        nameChars s ++ chars% "," ++ boolChars b ++ chars% "]"
  | .doubleEdge p s b i =>
      chars% "c43-r1-edge[Q6SER,double-store," ++ parityChars p ++
        chars% "," ++ nameChars s ++ chars% "," ++ boolChars b ++ chars% "," ++
        natChars i.val ++ chars% "]"
  | .markIn p s =>
      chars% "c43-r1-Q6SEAL-mark[" ++ guidePortChars p s GuidePort.entrance ++ chars% "]"
  | .markEdge p s i =>
      chars% "c43-r1-edge[Q6SEAL,mark," ++
        guidePortChars p s GuidePort.entrance ++ chars% "," ++ natChars i ++ chars% "]"
  | .backwriteIn => chars% "c43-r1-Q6SER[backwrite,o,in]"
  | .backwriteEdge i =>
      chars% "c43-r1-edge[Q6SER,backwrite,o," ++ natChars i.val ++ chars% "]"
  | .backwriteResume => chars% "c43-r1-Q6SER[backwrite,o,resume]"

/-- `q6_spell_norm` with the guide and reset-key sub-spellings. -/
syntax "q6_label_norm" : tactic

macro_rules
  | `(tactic| q6_label_norm) => `(tactic|
      ((repeat rewrite [String.ofList_append]);
       (repeat rewrite [guidePortSpell_eq]);
       (repeat rewrite [resetKeySpell_eq]);
       (repeat rewrite [paritySpell_eq]);
       (repeat rewrite [bitSpell_eq]);
       (repeat rewrite [sourceName_eq]);
       (repeat rewrite [toString_eq]);
       kernel_rfl))

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (chars% "z9-down[z9-down[" ++ labelChars g ++ chars% "]]")
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      kernel_rfl
  | .entryRoute => by kernel_rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (chars% "c43-r1-reset-start[" ++ parityChars p ++ chars% "," ++
          resetKeyChars key ++ chars% "]")
      q6_label_norm
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (chars% "c43-r1-Q6SER-double-in[" ++ parityChars p ++ chars% "," ++
          nameChars s ++ chars% "," ++ boolChars b ++ chars% "]")
      q6_label_norm
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (chars% "c43-r1-Q6SER-double-out[" ++ parityChars p ++ chars% "," ++
          nameChars s ++ chars% "," ++ boolChars b ++ chars% "]")
      q6_label_norm
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (chars% "c43-r1-edge[Q6SER,double-store," ++ parityChars p ++
          chars% "," ++ nameChars s ++ chars% "," ++ boolChars b ++ chars% "," ++
          natChars i.val ++ chars% "]")
      q6_label_norm
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (chars% "c43-r1-Q6SEAL-mark[" ++
          guidePortChars p s GuidePort.entrance ++ chars% "]")
      q6_label_norm
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (chars% "c43-r1-edge[Q6SEAL,mark," ++
          guidePortChars p s GuidePort.entrance ++ chars% "," ++ natChars i ++ chars% "]")
      q6_label_norm
  | .backwriteIn => by kernel_rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (chars% "c43-r1-edge[Q6SER,backwrite,o," ++ natChars i.val ++
          chars% "]")
      q6_label_norm
  | .backwriteResume => by kernel_rfl

end Tile.Construction.Family.OwnedSpellInjChars

#print axioms Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq
